import FormalConjectures.OpenQuantumProblems.«35»
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Fintype.BigOperators

-- Reduction OpenQuantumProblem35.ame_8_4_open.R1 of Open Quantum Problem 35: AME(8, 4)
-- Credit: @tongenspace

/-!
# Reduction of AME(8, 4) to the Heisenberg–Weyl QECC Moment Criterion

Following A. J. Scott, *Multipartite entanglement, quantum-error-correcting codes, and entangling
power of quantum evolutions*, Phys. Rev. A 69, 052330 (2004), Proposition 2, and F. Huber and
M. Grassl, *Quantum Codes of Maximal Distance and Highly Entangled Subspaces*, Quantum 4, 284
(2020), Theorem 1:

* `H1` is the **pure `((8, 1, 5))_4` quantum MDS code / Weyl-moment formulation** of `AME(8, 4)`:
  there exists a normalized 8-ququart state `ψ` whose expectation value `⟨ψ | X^a Z^b | ψ⟩`
  vanishes for every nontrivial 8-ququart Heisenberg–Weyl operator `X^a Z^b` of Hamming weight at
  most 4. This is mathematically equivalent to `ExistsAME 8 4`, replacing the `8! = 40,320` party
  permutations and `256 × 256` reduced density matrices with permutation-free Weyl moment equations.
* `H2` is the **general qudit Heisenberg–Weyl operator Fourier inversion theorem**: for all
  `n, d, m` with `2 ≤ d` and `m ≤ n`, if a normalized `n`-qudit state has vanishing expectation
  value for every nontrivial Heisenberg–Weyl operator supported on the first `m` parties, then its
  reduced density matrix on those `m` parties is maximally mixed.
* `main` proves permutation equivariance of Heisenberg–Weyl expectations and weight invariance
  under `Equiv.Perm (Fin 8)`, showing that `H1` and `H2` imply `ExistsAME 8 4`.
-/

namespace OMA.R_OpenQuantumProblem35_ame_8_4_open_R1

open scoped BigOperators
open OpenQuantumProblem35

/-- Pure quantum MDS code `((8, 1, 5))_4` / Weyl-moment formulation of `AME(8, 4)`:
there exists a normalized 8-ququart state whose expectation value vanishes for every nontrivial
8-ququart Heisenberg–Weyl operator `X^a Z^b` of Hamming weight at most 4. -/
def H1 : Prop :=
  ∃ ψ : StateVector 8 4,
    IsNormalized ψ ∧
    ∀ (a b : Config 8 4),
      let wt := (Finset.univ.filter fun j : Fin 8 => (a j).1 ≠ 0 ∨ (b j).1 ≠ 0).card
      1 ≤ wt → wt ≤ 4 →
      ∑ x : Config 8 4,
        star (ψ x) *
          (∏ j : Fin 8,
            Complex.exp (2 * Real.pi * Complex.I *
              (((b j).1 * (x j).1 : ℕ) : ℂ) / (4 : ℂ))) *
          ψ (fun j => ⟨((x j).1 + (a j).1) % 4, Nat.mod_lt _ (by decide)⟩) = 0

/-- General qudit Heisenberg–Weyl character criterion (Scott 2004, Prop. 2; Huber–Grassl 2020,
Theorem 1): for any `n, d, m` with `2 ≤ d` and `m ≤ n`, if a normalized `n`-qudit state has
vanishing expectation value for every nontrivial Heisenberg–Weyl operator `X^a Z^b` supported on
the first `m` parties, then its reduced density matrix on the first `m` parties is maximally
mixed. -/
def H2 : Prop :=
  ∀ (n d m : ℕ) (hd : 2 ≤ d) (hm : m ≤ n) (ψ : StateVector n d),
    IsNormalized ψ →
    (∀ (a b : Config m d),
      (∃ i : Fin m, (a i).1 ≠ 0 ∨ (b i).1 ≠ 0) →
      ∑ x : Config n d,
        star (ψ x) *
          (∏ i : Fin m,
            Complex.exp (2 * Real.pi * Complex.I *
              (((b i).1 * (x (leftIndex hm i)).1 : ℕ) : ℂ) / (d : ℂ))) *
          ψ (fun j =>
            if hj : j.1 < m then
              ⟨((x j).1 + (a ⟨j.1, hj⟩).1) % d, Nat.mod_lt _ (by omega)⟩
            else x j) = 0) →
    HasMaximallyMixedFirstReduction (n := n) (d := d) m hm ψ

lemma permuteConfig_bijective {n d : ℕ} (π : Equiv.Perm (Fin n)) :
    Function.Bijective (permuteConfig (n := n) (d := d) π) := by
  refine ⟨?_, ?_⟩
  · intro x y h
    funext i
    have hi := congrFun h (π.symm i)
    simpa [permuteConfig] using hi
  · intro y
    refine ⟨permuteConfig π.symm y, ?_⟩
    funext i
    simp [permuteConfig]

lemma isNormalized_permuteState {n d : ℕ} (π : Equiv.Perm (Fin n))
    {ψ : StateVector n d} (hψ : IsNormalized ψ) :
    IsNormalized (permuteState π ψ) := by
  rw [isNormalized_iff_norm_sq_eq_one] at hψ ⊢
  rw [EuclideanSpace.norm_sq_eq] at hψ ⊢
  have hsum :
      ∑ x : Config n d, ‖permuteState π ψ x‖ ^ 2 =
        ∑ x : Config n d, ‖ψ x‖ ^ 2 := by
    refine Fintype.sum_bijective (permuteConfig π) (permuteConfig_bijective π) _ _ ?_
    intro x
    simp [permuteState_apply]
  rw [hsum, hψ]

lemma prod_first_eq_prod_all {n d m : ℕ} (hm : m ≤ n)
    (b : Config m d) (x : Config n d) (hd : 0 < d) :
    (∏ i : Fin m,
      Complex.exp (2 * Real.pi * Complex.I *
        (((b i).1 * (x (leftIndex hm i)).1 : ℕ) : ℂ) / (d : ℂ))) =
    (∏ j : Fin n,
      Complex.exp (2 * Real.pi * Complex.I *
        ((((if hj : j.1 < m then b ⟨j.1, hj⟩ else ⟨0, hd⟩) : Fin d).1 * (x j).1 : ℕ) : ℂ) /
          (d : ℂ))) := by
  have hsplit :
      (∏ j : Fin n,
        Complex.exp (2 * Real.pi * Complex.I *
          ((((if hj : j.1 < m then b ⟨j.1, hj⟩ else ⟨0, hd⟩) : Fin d).1 * (x j).1 : ℕ) : ℂ) /
            (d : ℂ))) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < m),
        Complex.exp (2 * Real.pi * Complex.I *
          ((((if hj : j.1 < m then b ⟨j.1, hj⟩ else ⟨0, hd⟩) : Fin d).1 * (x j).1 : ℕ) : ℂ) /
            (d : ℂ)) := by
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) ?_
    intro j _ hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [hj]
  rw [hsplit]
  refine Finset.prod_bij (fun (i : Fin m) _ => leftIndex hm i) ?_ ?_ ?_ ?_
  · intro i _
    simp [leftIndex, i.2]
  · intro i₁ _ i₂ _ h
    exact Fin.ext (by simpa [leftIndex] using congrArg Fin.val h)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro i _
    simp [leftIndex, i.2]

lemma weyl_expectation_permute {n d m : ℕ} (hd : 0 < d) (hm : m ≤ n)
    (π : Equiv.Perm (Fin n)) (ψ : StateVector n d) (a b : Config m d) :
    let a₀ : Config n d := fun j => if hj : j.1 < m then a ⟨j.1, hj⟩ else ⟨0, hd⟩
    let b₀ : Config n d := fun j => if hj : j.1 < m then b ⟨j.1, hj⟩ else ⟨0, hd⟩
    ∑ x : Config n d,
      star (permuteState π ψ x) *
        (∏ i : Fin m,
          Complex.exp (2 * Real.pi * Complex.I *
            (((b i).1 * (x (leftIndex hm i)).1 : ℕ) : ℂ) / (d : ℂ))) *
        permuteState π ψ (fun j =>
          if hj : j.1 < m then
            ⟨((x j).1 + (a ⟨j.1, hj⟩).1) % d, Nat.mod_lt _ hd⟩
          else x j) =
    ∑ y : Config n d,
      star (ψ y) *
        (∏ k : Fin n,
          Complex.exp (2 * Real.pi * Complex.I *
            (((permuteConfig π b₀ k).1 * (y k).1 : ℕ) : ℂ) / (d : ℂ))) *
        ψ (fun k => ⟨((y k).1 + (permuteConfig π a₀ k).1) % d, Nat.mod_lt _ hd⟩) := by
  intro a₀ b₀
  refine Fintype.sum_bijective (permuteConfig π) (permuteConfig_bijective π) _ _ ?_
  intro x
  have hprod :
      (∏ i : Fin m,
        Complex.exp (2 * Real.pi * Complex.I *
          (((b i).1 * (x (leftIndex hm i)).1 : ℕ) : ℂ) / (d : ℂ))) =
      ∏ k : Fin n,
        Complex.exp (2 * Real.pi * Complex.I *
          (((permuteConfig π b₀ k).1 * (permuteConfig π x k).1 : ℕ) : ℂ) / (d : ℂ)) := by
    rw [prod_first_eq_prod_all hm b x hd]
    symm
    refine Fintype.prod_equiv π _ _ ?_
    intro k
    rfl
  have hshift :
      permuteConfig π (fun j =>
        if hj : j.1 < m then
          ⟨((x j).1 + (a ⟨j.1, hj⟩).1) % d, Nat.mod_lt _ hd⟩
        else x j) =
      fun k => ⟨((permuteConfig π x k).1 + (permuteConfig π a₀ k).1) % d, Nat.mod_lt _ hd⟩ := by
    funext k
    simp only [permuteConfig, a₀]
    by_cases hk : (π k).1 < m
    · simp [hk]
    · simp only [hk, dite_false, add_zero]
      exact Fin.ext (Nat.mod_eq_of_lt (x (π k)).2).symm
  rw [permuteState_apply, permuteState_apply, hprod, hshift]

lemma filter_card_permute {n d : ℕ} (π : Equiv.Perm (Fin n)) (a b : Config n d) :
    (Finset.univ.filter fun k : Fin n =>
      (permuteConfig π a k).1 ≠ 0 ∨ (permuteConfig π b k).1 ≠ 0).card =
    (Finset.univ.filter fun j : Fin n => (a j).1 ≠ 0 ∨ (b j).1 ≠ 0).card := by
  refine Finset.card_bij (fun k _ => π k) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, hk.2⟩
  · intro k₁ _ k₂ _ h
    exact π.injective h
  · intro j hj
    rw [Finset.mem_filter] at hj
    refine ⟨π.symm j, ?_, π.apply_symm_apply j⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [permuteConfig] using hj.2

lemma filter_card_ext_le {n d m : ℕ} (hd : 0 < d) (hm : m ≤ n) (a b : Config m d) :
    let a₀ : Config n d := fun j => if hj : j.1 < m then a ⟨j.1, hj⟩ else ⟨0, hd⟩
    let b₀ : Config n d := fun j => if hj : j.1 < m then b ⟨j.1, hj⟩ else ⟨0, hd⟩
    (Finset.univ.filter fun j : Fin n => (a₀ j).1 ≠ 0 ∨ (b₀ j).1 ≠ 0).card ≤ m := by
  intro a₀ b₀
  have hsub :
      (Finset.univ.filter fun j : Fin n => (a₀ j).1 ≠ 0 ∨ (b₀ j).1 ≠ 0) ⊆
        Finset.univ.filter (fun j : Fin n => j.1 < m) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra hnot
    simp [a₀, b₀, hnot] at hj
  have hcard : (Finset.univ.filter (fun j : Fin n => j.1 < m)).card = m := by
    have hbij :
        (Finset.univ.filter (fun j : Fin n => j.1 < m)).card = (Finset.univ : Finset (Fin m)).card := by
      symm
      refine Finset.card_bij (fun (i : Fin m) _ => leftIndex hm i) ?_ ?_ ?_
      · intro i _; simp [leftIndex, i.2]
      · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa [leftIndex] using congrArg Fin.val h)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
    simpa using hbij
  exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard)

lemma filter_card_ext_pos {n d m : ℕ} (hd : 0 < d) (hm : m ≤ n)
    (a b : Config m d) (hne : ∃ i : Fin m, (a i).1 ≠ 0 ∨ (b i).1 ≠ 0) :
    let a₀ : Config n d := fun j => if hj : j.1 < m then a ⟨j.1, hj⟩ else ⟨0, hd⟩
    let b₀ : Config n d := fun j => if hj : j.1 < m then b ⟨j.1, hj⟩ else ⟨0, hd⟩
    1 ≤ (Finset.univ.filter fun j : Fin n => (a₀ j).1 ≠ 0 ∨ (b₀ j).1 ≠ 0).card := by
  intro a₀ b₀
  obtain ⟨i, hi⟩ := hne
  refine Finset.one_le_card.2 ⟨leftIndex hm i, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, a₀, b₀, leftIndex, i.2, dite_true]
  exact hi

theorem main : H1 → H2 → type_of% @OpenQuantumProblem35.ame_8_4_open := by
  intro h1 h2
  obtain ⟨ψ, hnorm, hweyl⟩ := h1
  refine ⟨ψ, hnorm, ?_⟩
  intro π
  have hnorm_π : IsNormalized (permuteState π ψ) := isNormalized_permuteState π hnorm
  refine h2 8 4 (8 / 2) (by decide) (Nat.div_le_self 8 2) (permuteState π ψ) hnorm_π ?_
  intro a b hne
  have heq := weyl_expectation_permute (n := 8) (d := 4) (m := 8 / 2)
    (by decide) (Nat.div_le_self 8 2) π ψ a b
  rw [heq]
  let a₀ : Config 8 4 := fun j => if hj : j.1 < 8 / 2 then a ⟨j.1, hj⟩ else ⟨0, by decide⟩
  let b₀ : Config 8 4 := fun j => if hj : j.1 < 8 / 2 then b ⟨j.1, hj⟩ else ⟨0, by decide⟩
  have hwt_eq :
      (Finset.univ.filter fun k : Fin 8 =>
        (permuteConfig π a₀ k).1 ≠ 0 ∨ (permuteConfig π b₀ k).1 ≠ 0).card =
      (Finset.univ.filter fun j : Fin 8 => (a₀ j).1 ≠ 0 ∨ (b₀ j).1 ≠ 0).card :=
    filter_card_permute π a₀ b₀
  have hwt1 : 1 ≤ (Finset.univ.filter fun k : Fin 8 =>
      (permuteConfig π a₀ k).1 ≠ 0 ∨ (permuteConfig π b₀ k).1 ≠ 0).card := by
    rw [hwt_eq]
    exact filter_card_ext_pos (by decide) (Nat.div_le_self 8 2) a b hne
  have hwt4 : (Finset.univ.filter fun k : Fin 8 =>
      (permuteConfig π a₀ k).1 ≠ 0 ∨ (permuteConfig π b₀ k).1 ≠ 0).card ≤ 4 := by
    rw [hwt_eq]
    exact filter_card_ext_le (n := 8) (d := 4) (m := 8 / 2)
      (by decide) (Nat.div_le_self 8 2) a b
  exact hweyl (permuteConfig π a₀) (permuteConfig π b₀) hwt1 hwt4

end OMA.R_OpenQuantumProblem35_ame_8_4_open_R1
