import FormalConjectures.OpenQuantumProblems.«35»
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators

-- Reduction OpenQuantumProblem35.ame_11_3_open.R1 of Open Quantum Problem 35: AME(11, 3)
-- Credit: @tongenspace

/-!
# Reduction of AME(11, 3) to Scott's Single-Scalar Average-Purity Criterion

Following A. J. Scott, *Multipartite entanglement, quantum-error-correcting codes, and entangling
power of quantum evolutions*, Phys. Rev. A 69, 052330 (2004), Section II, and F. Huber, O. Gühne,
and J. Siewert, *Absolutely maximally entangled states of seven qubits do not exist*, Phys. Rev.
Lett. 118, 200502 (2017):

* `H1` is the **Scott average-purity variational formulation** of `AME(11, 3)`: there exists a
  normalized 11-qutrit state `ψ` whose total 5-party purity across all `Nat.choose 11 5 = 462`
  five-qutrit subsets `S ⊆ Fin 11` attains the exact Scott lower bound `462 / 243`. This collapses
  the `11! = 39,916,800` permutations and `243 × 243` reduced density matrix entries in `IsAME` to
  a single real scalar equation, while remaining mathematically equivalent to `ExistsAME 11 3`.
* `H2` is the **general Scott purity lower bound and equality characterization**: for all `n, d, m`
  with `1 ≤ d`, `m ≤ n`, and every normalized `n`-qudit state `ψ`, the purity
  `∑ x y, ‖reducedDensityFirst m hm ψ x y‖^2` is at least `(d ^ m)⁻¹`, with equality implying
  `HasMaximallyMixedFirstReduction m hm ψ`.
* `main` constructs the canonical party permutation `π_S` placing any 5-subset `S ⊆ Fin 11` first,
  proves that equality in the sum over all 462 subsets forces equality on every subset individually,
  and proves within-block permutation invariance to deduce `IsAME (n := 11) (d := 3) ψ` across all
  `11!` permutations.
-/

namespace OMA.R_OpenQuantumProblem35_ame_11_3_open_R1

open scoped BigOperators
open OpenQuantumProblem35

/-- Scott average-purity single-scalar formulation of `AME(11, 3)` (Scott 2004): there exists a
normalized 11-qutrit state whose total 5-party purity summed over all `Nat.choose 11 5 = 462`
five-qutrit subsets equals `462 / 243`. -/
def H1 : Prop :=
  ∃ ψ : StateVector 11 3,
    IsNormalized ψ ∧
    ∑ S : {S : Finset (Fin 11) // S.card = 5},
      ∑ x : Config 5 3, ∑ y : Config 5 3,
        ‖∑ z : Config 6 3,
          ψ (fun t =>
            if ht : t ∈ S.1 then
              x ((S.1.orderIsoOfFin S.2).symm ⟨t, ht⟩)
            else
              z ((S.1ᶜ.orderIsoOfFin (by simp [Finset.card_compl, S.2])).symm
                ⟨t, by simpa using ht⟩)) *
          star (ψ (fun t =>
            if ht : t ∈ S.1 then
              y ((S.1.orderIsoOfFin S.2).symm ⟨t, ht⟩)
            else
              z ((S.1ᶜ.orderIsoOfFin (by simp [Finset.card_compl, S.2])).symm
                ⟨t, by simpa using ht⟩)))‖ ^ 2 =
      ((Nat.choose 11 5 : ℝ) / (3 ^ 5 : ℝ))

/-- General Scott purity bound and equality characterization (Scott 2004, Eq. (8)): for every
`n, d, m` with `1 ≤ d`, `m ≤ n`, and every normalized `n`-qudit state `ψ`, the Hilbert–Schmidt
purity of the `m`-party reduced density matrix is at least `(d ^ m)⁻¹`, and attaining `(d ^ m)⁻¹`
implies that the reduced density matrix is maximally mixed. -/
def H2 : Prop :=
  ∀ (n d m : ℕ), 1 ≤ d → ∀ (hm : m ≤ n) (ψ : StateVector n d),
    IsNormalized ψ →
    ((d ^ m : ℝ)⁻¹ ≤
      ∑ x : Config m d, ∑ y : Config m d,
        ‖reducedDensityFirst (n := n) (d := d) m hm ψ x y‖ ^ 2) ∧
    ((∑ x : Config m d, ∑ y : Config m d,
        ‖reducedDensityFirst (n := n) (d := d) m hm ψ x y‖ ^ 2 ≤ (d ^ m : ℝ)⁻¹) →
      HasMaximallyMixedFirstReduction (n := n) (d := d) m hm ψ)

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

lemma exists_canonical_perm {n m : ℕ} (hm : m ≤ n) (S : Finset (Fin n)) (hS : S.card = m) :
    ∃ π : Equiv.Perm (Fin n),
      ∀ (t : Fin n),
        π t =
          if ht : t ∈ S then
            leftIndex hm ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
          else
            rightIndex hm ((Sᶜ.orderIsoOfFin (by
              have hc := Finset.card_compl S
              simp only [Fintype.card_fin] at hc
              omega)).symm ⟨t, by simpa using ht⟩) := by
  have hSc : Sᶜ.card = n - m := by
    have hc := Finset.card_compl S
    simp only [Fintype.card_fin] at hc
    omega
  let toF : Fin n → Fin n := fun t =>
    if ht : t ∈ S then
      leftIndex hm ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
    else
      rightIndex hm ((Sᶜ.orderIsoOfFin hSc).symm ⟨t, by simpa using ht⟩)
  let invF : Fin n → Fin n := fun j =>
    if hj : j.1 < m then
      (S.orderIsoOfFin hS ⟨j.1, hj⟩).1
    else
      (Sᶜ.orderIsoOfFin hSc ⟨j.1 - m, by omega⟩).1
  refine ⟨
    { toFun := toF
      invFun := invF
      left_inv := fun t => by
        dsimp only [toF, invF]
        by_cases ht : t ∈ S
        · simp only [ht, dite_true, leftIndex, Fin.is_lt, Fin.eta]
          have h := (S.orderIsoOfFin hS).apply_symm_apply ⟨t, ht⟩
          exact congrArg Subtype.val h
        · have hnot : ¬ (rightIndex hm ((Sᶜ.orderIsoOfFin hSc).symm ⟨t, by simpa using ht⟩)).1 < m := by
            simp only [rightIndex]
            omega
          simp only [ht, dite_false, hnot]
          have hsub : (⟨(rightIndex hm ((Sᶜ.orderIsoOfFin hSc).symm
              ⟨t, by simpa using ht⟩)).1 - m, by omega⟩ : Fin (n - m)) =
              (Sᶜ.orderIsoOfFin hSc).symm ⟨t, by simpa using ht⟩ := by
            apply Fin.ext
            change (m + ((Sᶜ.orderIsoOfFin hSc).symm ⟨t, by simpa using ht⟩).1) - m = _
            omega
          have h := (Sᶜ.orderIsoOfFin hSc).apply_symm_apply ⟨t, by simpa using ht⟩
          rw [hsub]
          exact congrArg Subtype.val h
      right_inv := fun j => by
        dsimp only [toF, invF]
        by_cases hj : j.1 < m
        · have hmem : (S.orderIsoOfFin hS ⟨j.1, hj⟩).1 ∈ S := (S.orderIsoOfFin hS ⟨j.1, hj⟩).2
          simp only [hj, dite_true, hmem]
          have hsym : (S.orderIsoOfFin hS).symm ⟨(S.orderIsoOfFin hS ⟨j.1, hj⟩).1, hmem⟩ =
              ⟨j.1, hj⟩ := (S.orderIsoOfFin hS).symm_apply_apply ⟨j.1, hj⟩
          rw [hsym]
          exact Fin.ext rfl
        · have hmemc : (Sᶜ.orderIsoOfFin hSc ⟨j.1 - m, by omega⟩).1 ∈ Sᶜ :=
            (Sᶜ.orderIsoOfFin hSc ⟨j.1 - m, by omega⟩).2
          have hnot : (Sᶜ.orderIsoOfFin hSc ⟨j.1 - m, by omega⟩).1 ∉ S :=
            Finset.mem_compl.mp hmemc
          simp only [hj, dite_false, hnot]
          have hsym : (Sᶜ.orderIsoOfFin hSc).symm
              ⟨(Sᶜ.orderIsoOfFin hSc ⟨j.1 - m, by omega⟩).1, hmemc⟩ =
              ⟨j.1 - m, by omega⟩ := (Sᶜ.orderIsoOfFin hSc).symm_apply_apply ⟨j.1 - m, by omega⟩
          rw [hsym]
          apply Fin.ext
          change m + (j.1 - m) = j.1
          omega },
    fun t => rfl⟩

lemma hasMaximallyMixed_of_same_cut {n d m : ℕ} (hm : m ≤ n)
    (ψ : StateVector n d) (π₁ π₂ : Equiv.Perm (Fin n))
    (hsame : ∀ t : Fin n, (π₁ t).1 < m ↔ (π₂ t).1 < m)
    (h1 : HasMaximallyMixedFirstReduction (n := n) (d := d) m hm (permuteState π₁ ψ)) :
    HasMaximallyMixedFirstReduction (n := n) (d := d) m hm (permuteState π₂ ψ) := by
  let σL : Equiv.Perm (Fin m) :=
    { toFun := fun i => ⟨(π₂ (π₁.symm (leftIndex hm i))).1,
        (hsame (π₁.symm (leftIndex hm i))).mp (by simp [leftIndex, i.2])⟩
      invFun := fun i => ⟨(π₁ (π₂.symm (leftIndex hm i))).1,
        (hsame (π₂.symm (leftIndex hm i))).mpr (by simp [leftIndex, i.2])⟩
      left_inv := fun i => by
        apply Fin.ext
        dsimp only
        have h' : leftIndex hm ⟨(π₂ (π₁.symm (leftIndex hm i))).1,
            (hsame (π₁.symm (leftIndex hm i))).mp (by simp [leftIndex, i.2])⟩ =
            π₂ (π₁.symm (leftIndex hm i)) := Fin.ext rfl
        rw [h', π₂.symm_apply_apply, π₁.apply_symm_apply]
        rfl
      right_inv := fun i => by
        apply Fin.ext
        dsimp only
        have h' : leftIndex hm ⟨(π₁ (π₂.symm (leftIndex hm i))).1,
            (hsame (π₂.symm (leftIndex hm i))).mpr (by simp [leftIndex, i.2])⟩ =
            π₁ (π₂.symm (leftIndex hm i)) := Fin.ext rfl
        rw [h', π₁.symm_apply_apply, π₂.apply_symm_apply]
        rfl }
  have hge_to : ∀ j : Fin (n - m), m ≤ (π₂ (π₁.symm (rightIndex hm j))).1 := by
    intro j
    by_contra hlt
    push Not at hlt
    have hlt1 := (hsame (π₁.symm (rightIndex hm j))).mpr hlt
    simp only [π₁.apply_symm_apply, rightIndex] at hlt1
    omega
  have hge_inv : ∀ j : Fin (n - m), m ≤ (π₁ (π₂.symm (rightIndex hm j))).1 := by
    intro j
    by_contra hlt
    push Not at hlt
    have hlt2 := (hsame (π₂.symm (rightIndex hm j))).mp hlt
    simp only [π₂.apply_symm_apply, rightIndex] at hlt2
    omega
  let σR : Equiv.Perm (Fin (n - m)) :=
    { toFun := fun j => ⟨(π₂ (π₁.symm (rightIndex hm j))).1 - m,
        by
          have hlt := (π₂ (π₁.symm (rightIndex hm j))).2
          have hge := hge_to j
          omega⟩
      invFun := fun j => ⟨(π₁ (π₂.symm (rightIndex hm j))).1 - m,
        by
          have hlt := (π₁ (π₂.symm (rightIndex hm j))).2
          have hge := hge_inv j
          omega⟩
      left_inv := fun j => by
        apply Fin.ext
        dsimp only
        have hge := hge_to j
        have h' : rightIndex hm ⟨(π₂ (π₁.symm (rightIndex hm j))).1 - m,
            by have := (π₂ (π₁.symm (rightIndex hm j))).2; omega⟩ =
            π₂ (π₁.symm (rightIndex hm j)) := by
          apply Fin.ext
          change m + ((π₂ (π₁.symm (rightIndex hm j))).1 - m) = _
          omega
        rw [h', π₂.symm_apply_apply, π₁.apply_symm_apply]
        change (m + j.1) - m = j.1
        omega
      right_inv := fun j => by
        apply Fin.ext
        dsimp only
        have hge := hge_inv j
        have h' : rightIndex hm ⟨(π₁ (π₂.symm (rightIndex hm j))).1 - m,
            by have := (π₁ (π₂.symm (rightIndex hm j))).2; omega⟩ =
            π₁ (π₂.symm (rightIndex hm j)) := by
          apply Fin.ext
          change m + ((π₁ (π₂.symm (rightIndex hm j))).1 - m) = _
          omega
        rw [h', π₁.symm_apply_apply, π₂.apply_symm_apply]
        change (m + j.1) - m = j.1
        omega }
  have hcfg : ∀ (x : Config m d) (z : Config (n - m) d),
      permuteConfig π₂ (combineFirst (n := n) (d := d) m hm x z) =
      permuteConfig π₁ (combineFirst (n := n) (d := d) m hm (permuteConfig σL x) (permuteConfig σR z)) := by
    intro x z
    funext t
    simp only [permuteConfig, combineFirst]
    by_cases ht1 : (π₁ t).1 < m
    · have ht2 : (π₂ t).1 < m := (hsame t).mp ht1
      simp only [ht1, ht2, dite_true]
      congr 1
      apply Fin.ext
      have hl : leftIndex hm ⟨(π₁ t).1, ht1⟩ = π₁ t := Fin.ext rfl
      simp only [σL, Equiv.coe_fn_mk, hl, π₁.symm_apply_apply]
    · have ht2 : ¬ (π₂ t).1 < m := fun h => ht1 ((hsame t).mpr h)
      simp only [ht1, ht2, dite_false]
      congr 1
      apply Fin.ext
      have hr : rightIndex hm ⟨(π₁ t).1 - m, by omega⟩ = π₁ t := by
        apply Fin.ext
        simp only [rightIndex]
        omega
      simp only [σR, Equiv.coe_fn_mk, hr, π₁.symm_apply_apply]
  rw [HasMaximallyMixedFirstReduction] at h1 ⊢
  ext x y
  have hred_eq :
      reducedDensityFirst (n := n) (d := d) m hm (permuteState π₂ ψ) x y =
      reducedDensityFirst (n := n) (d := d) m hm (permuteState π₁ ψ)
        (permuteConfig σL x) (permuteConfig σL y) := by
    simp only [reducedDensityFirst, permuteState_apply, hcfg]
    exact Fintype.sum_bijective (permuteConfig σR) (permuteConfig_bijective σR) _ _ (fun _ => rfl)
  rw [hred_eq, h1, maximallyMixed_apply, maximallyMixed_apply]
  have hiff : permuteConfig σL x = permuteConfig σL y ↔ x = y :=
    (permuteConfig_bijective σL).1.eq_iff
  simp [hiff]

lemma card_sub_card_eq (n m : ℕ) :
    Fintype.card {S : Finset (Fin n) // S.card = m} = Nat.choose n m := by
  have heq :
      Fintype.card {S : Finset (Fin n) // S.card = m} =
        ((Finset.univ : Finset (Fin n)).powersetCard m).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
        invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem main : H1 → H2 → type_of% @OpenQuantumProblem35.ame_11_3_open := by
  intro h1 h2
  obtain ⟨ψ, hnorm, hpurity⟩ := h1
  have hbound : ∀ S : {S : Finset (Fin 11) // S.card = 5},
      ((3 ^ 5 : ℝ)⁻¹) ≤
        ∑ x : Config 5 3, ∑ y : Config 5 3,
          ‖∑ z : Config 6 3,
            ψ (fun t =>
              if ht : t ∈ S.1 then
                x ((S.1.orderIsoOfFin S.2).symm ⟨t, ht⟩)
              else
                z ((S.1ᶜ.orderIsoOfFin (by simp [Finset.card_compl, S.2])).symm
                  ⟨t, by simpa using ht⟩)) *
            star (ψ (fun t =>
              if ht : t ∈ S.1 then
                y ((S.1.orderIsoOfFin S.2).symm ⟨t, ht⟩)
              else
                z ((S.1ᶜ.orderIsoOfFin (by simp [Finset.card_compl, S.2])).symm
                  ⟨t, by simpa using ht⟩)))‖ ^ 2 := by
    intro S
    obtain ⟨πS, hπS⟩ := exists_canonical_perm (n := 11) (m := 5) (by decide) S.1 S.2
    have hnormS := isNormalized_permuteState πS hnorm
    have hlb := (h2 11 3 5 (by decide) (by decide) (permuteState πS ψ) hnormS).1
    have heq_red : ∀ x y : Config 5 3,
        reducedDensityFirst (n := 11) (d := 3) 5 (by decide) (permuteState πS ψ) x y =
        ∑ z : Config 6 3,
          ψ (fun t =>
            if ht : t ∈ S.1 then
              x ((S.1.orderIsoOfFin S.2).symm ⟨t, ht⟩)
            else
              z ((S.1ᶜ.orderIsoOfFin (by simp [Finset.card_compl, S.2])).symm
                ⟨t, by simpa using ht⟩)) *
          star (ψ (fun t =>
            if ht : t ∈ S.1 then
              y ((S.1.orderIsoOfFin S.2).symm ⟨t, ht⟩)
            else
              z ((S.1ᶜ.orderIsoOfFin (by simp [Finset.card_compl, S.2])).symm
                ⟨t, by simpa using ht⟩))) := by
      intro x y
      simp only [reducedDensityFirst, permuteState_apply]
      refine Finset.sum_congr rfl fun z _ => ?_
      have harg : ∀ w : Config 5 3,
          permuteConfig πS (combineFirst (n := 11) (d := 3) 5 (by decide) w z) =
          fun t =>
            if ht : t ∈ S.1 then
              w ((S.1.orderIsoOfFin S.2).symm ⟨t, ht⟩)
            else
              z ((S.1ᶜ.orderIsoOfFin (by simp [Finset.card_compl, S.2])).symm
                ⟨t, by simpa using ht⟩) := by
        intro w
        funext t
        simp only [permuteConfig, hπS t]
        by_cases ht : t ∈ S.1
        · simp [ht]
        · simp [ht]
      rw [harg x, harg y]
    have hlb' : ((3 ^ 5 : ℝ)⁻¹) ≤
        ∑ x : Config 5 3, ∑ y : Config 5 3,
          ‖reducedDensityFirst (n := 11) (d := 3) 5 (by decide) (permuteState πS ψ) x y‖ ^ 2 := by
      simpa using hlb
    simpa only [heq_red] using hlb'
  have hsum_const :
      ∑ _S : {S : Finset (Fin 11) // S.card = 5}, ((3 ^ 5 : ℝ)⁻¹) =
        ((Nat.choose 11 5 : ℝ) / (3 ^ 5 : ℝ)) := by
    rw [Finset.sum_const, Finset.card_univ, card_sub_card_eq, nsmul_eq_mul, div_eq_mul_inv]
  have hall_eq : ∀ S : {S : Finset (Fin 11) // S.card = 5},
      ∑ x : Config 5 3, ∑ y : Config 5 3,
        ‖∑ z : Config 6 3,
          ψ (fun t =>
            if ht : t ∈ S.1 then
              x ((S.1.orderIsoOfFin S.2).symm ⟨t, ht⟩)
            else
              z ((S.1ᶜ.orderIsoOfFin (by simp [Finset.card_compl, S.2])).symm
                ⟨t, by simpa using ht⟩)) *
          star (ψ (fun t =>
            if ht : t ∈ S.1 then
              y ((S.1.orderIsoOfFin S.2).symm ⟨t, ht⟩)
            else
              z ((S.1ᶜ.orderIsoOfFin (by simp [Finset.card_compl, S.2])).symm
                ⟨t, by simpa using ht⟩)))‖ ^ 2 = ((3 ^ 5 : ℝ)⁻¹) := by
    have hiff := Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset {S : Finset (Fin 11) // S.card = 5}))
      (fun S _ => hbound S)
    intro S
    exact (hiff.mp (hsum_const.trans hpurity.symm) S (Finset.mem_univ S)).symm
  refine ⟨ψ, hnorm, ?_⟩
  intro π
  let Sset : Finset (Fin 11) := Finset.univ.filter (fun t : Fin 11 => (π t).1 < 5)
  have hScard : Sset.card = 5 := by
    have hbij : Sset.card = (Finset.univ : Finset (Fin 5)).card := by
      refine Finset.card_bij (fun t ht => ⟨(π t).1, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro t₁ _ t₂ _ h
        exact π.injective (Fin.ext (by simpa using congrArg Fin.val h))
      · intro i _
        refine ⟨π.symm (leftIndex (m := 5) (n := 11) (by decide) i), ?_, ?_⟩
        · simp [Sset, leftIndex, i.2]
        · exact Fin.ext (by simp [leftIndex])
    simpa using hbij
  let S : {S : Finset (Fin 11) // S.card = 5} := ⟨Sset, hScard⟩
  obtain ⟨πS, hπS⟩ := exists_canonical_perm (n := 11) (m := 5) (by decide) S.1 S.2
  have hnormS := isNormalized_permuteState πS hnorm
  have hredS_eq : ∀ x y : Config 5 3,
      reducedDensityFirst (n := 11) (d := 3) 5 (by decide) (permuteState πS ψ) x y =
      ∑ z : Config 6 3,
        ψ (fun t =>
          if ht : t ∈ S.1 then
            x ((S.1.orderIsoOfFin S.2).symm ⟨t, ht⟩)
          else
            z ((S.1ᶜ.orderIsoOfFin (by simp [Finset.card_compl, S.2])).symm
              ⟨t, by simpa using ht⟩)) *
        star (ψ (fun t =>
          if ht : t ∈ S.1 then
            y ((S.1.orderIsoOfFin S.2).symm ⟨t, ht⟩)
          else
            z ((S.1ᶜ.orderIsoOfFin (by simp [Finset.card_compl, S.2])).symm
              ⟨t, by simpa using ht⟩))) := by
    intro x y
    simp only [reducedDensityFirst, permuteState_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    have harg : ∀ w : Config 5 3,
        permuteConfig πS (combineFirst (n := 11) (d := 3) 5 (by decide) w z) =
        fun t =>
          if ht : t ∈ S.1 then
            w ((S.1.orderIsoOfFin S.2).symm ⟨t, ht⟩)
          else
            z ((S.1ᶜ.orderIsoOfFin (by simp [Finset.card_compl, S.2])).symm
              ⟨t, by simpa using ht⟩) := by
      intro w
      funext t
      simp only [permuteConfig, hπS t]
      by_cases ht : t ∈ S.1
      · simp [ht]
      · simp [ht]
    rw [harg x, harg y]
  have hmaxS : HasMaximallyMixedFirstReduction (n := 11) (d := 3) 5 (by decide) (permuteState πS ψ) := by
    refine (h2 11 3 5 (by decide) (by decide) (permuteState πS ψ) hnormS).2 ?_
    simp only [hredS_eq]
    exact le_of_eq (by simpa using hall_eq S)
  have hsame : ∀ t : Fin 11, (πS t).1 < 5 ↔ (π t).1 < 5 := by
    intro t
    rw [hπS t]
    by_cases ht : t ∈ S.1
    · have hlt : (π t).1 < 5 := (Finset.mem_filter.mp ht).2
      simp [ht, leftIndex, hlt]
    · have hge : ¬ (π t).1 < 5 := fun h => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hgeR : ¬ (rightIndex (m := 5) (n := 11) (by decide)
          ((S.1ᶜ.orderIsoOfFin (by simp [Finset.card_compl, S.2])).symm
            ⟨t, by simpa using ht⟩)).1 < 5 := by
        simp only [rightIndex]
        omega
      simp [ht, hge, hgeR]
  exact hasMaximallyMixed_of_same_cut (n := 11) (d := 3) (m := 5) (by decide) ψ πS π hsame hmaxS

end OMA.R_OpenQuantumProblem35_ame_11_3_open_R1
