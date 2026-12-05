import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Index

/-!
# Erdős Problem 1160 Pyber solvable prescribed-Sylow enumeration reduction step H2

Proof of `OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2` combining
Wolf-Pyber irreducible linear bound, p-group automorphism tuple bound, and
nilpotent radical cohomology assembly.
-/


/-
Decompose Pyber's solvable prescribed-Sylow enumeration `R3.H1.R1.H2.R1.H3.R1.H2.R1.H2`
(Pyber, *Ann. of Math.* 137 (1993), Section 2) into three steps:
* `H1` (Wolf–Pyber irreducible solvable linear tuple bound): for an elementary abelian
  `p`-group `V` of order `p^d` (`d ≥ 1`) and `m ≥ 1`, the number of `m`-tuples in `MulAut V`
  generating an irreducible solvable subgroup is at most `p^(C₁ * d * m + D₁ * d^2)`.
* `H2` (Central-flag / Gaschütz `p`-group automorphism tuple bound): assuming the irreducible
  linear tuple bound, for any finite `p`-group `K` of order `p^f` (`f ≤ e`) and subgroup
  `S ≤ MulAut K` of order dividing `p^e`, the number of `m`-tuples in `MulAut K` generating a
  solvable subgroup `L` in which `S` is a Sylow `p`-subgroup is at most
  `p^(C₂ * e * m + D₂ * e^2)`.
* `H3` (Self-centralizing nilpotent radical & Sylow-restriction cohomology assembly): assuming
  the `p`-group automorphism tuple bound, the number of isomorphism classes of `(μ(n) + 1)`-
  generated solvable groups of order `n` admitting a self-centralizing normal nilpotent
  subgroup is at most `n^(C * μ(n) + D) * ∏ p ∈ n.primeFactors, g (p ^ n.factorization p)`.
-/

open Finset Erdos1160 CategoryTheory

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-- Wolf–Pyber bound on `m`-tuples generating an irreducible solvable subgroup of `MulAut V`
for an elementary abelian `p`-group `V` of order `p^d`. -/
def H1 : Prop :=
  ∃ C₁ D₁ : ℕ, ∀ (p d m : ℕ), p.Prime → 1 ≤ d → 1 ≤ m →
    ∀ V : FiniteGrp.{0}, Nat.card V = p ^ d → IsMulCommutative V → (∀ x : V, x ^ p = 1) →
      Nat.card {u : Fin m → MulAut V //
        Group.IsSolvable (Subgroup.closure (Set.range u)) ∧
        ∀ W : Subgroup V, (∀ i, W.map (u i).toMonoidHom = W) → W = ⊥ ∨ W = ⊤} ≤
      p ^ (C₁ * d * m + D₁ * d ^ 2)

/-- Central-series filtration and Gaschütz derivation bound for `m`-tuples in `MulAut K`
generating a solvable subgroup with prescribed Sylow `p`-subgroup `S`. -/
def H2 : Prop :=
  (∃ C₁ D₁ : ℕ, ∀ (p d m : ℕ), p.Prime → 1 ≤ d → 1 ≤ m →
    ∀ V : FiniteGrp.{0}, Nat.card V = p ^ d → IsMulCommutative V → (∀ x : V, x ^ p = 1) →
      Nat.card {u : Fin m → MulAut V //
        Group.IsSolvable (Subgroup.closure (Set.range u)) ∧
        ∀ W : Subgroup V, (∀ i, W.map (u i).toMonoidHom = W) → W = ⊥ ∨ W = ⊤} ≤
      p ^ (C₁ * d * m + D₁ * d ^ 2)) →
  ∃ C₂ D₂ : ℕ, ∀ (p f e m : ℕ), p.Prime → f ≤ e → 1 ≤ m →
    ∀ (K : FiniteGrp.{0}) (S : Subgroup (MulAut K)),
      Nat.card K = p ^ f → Nat.card S ∣ p ^ e →
      Nat.card {u : Fin m → MulAut K //
        Group.IsSolvable (Subgroup.closure (Set.range u)) ∧
        S ≤ Subgroup.closure (Set.range u) ∧
        ¬ p ∣ (S.subgroupOf (Subgroup.closure (Set.range u))).index} ≤
      p ^ (C₂ * e * m + D₂ * e ^ 2)

/-- Assembly of `(μ(n) + 1)`-generated solvable groups of order `n` with a self-centralizing
normal nilpotent subgroup from the `p`-group automorphism tuple bound and Sylow cohomology
restriction. -/
def H3 : Prop :=
  (∃ C₂ D₂ : ℕ, ∀ (p f e m : ℕ), p.Prime → f ≤ e → 1 ≤ m →
    ∀ (K : FiniteGrp.{0}) (S : Subgroup (MulAut K)),
      Nat.card K = p ^ f → Nat.card S ∣ p ^ e →
      Nat.card {u : Fin m → MulAut K //
        Group.IsSolvable (Subgroup.closure (Set.range u)) ∧
        S ≤ Subgroup.closure (Set.range u) ∧
        ¬ p ∣ (S.subgroupOf (Subgroup.closure (Set.range u))).index} ≤
      p ^ (C₂ * e * m + D₂ * e ^ 2)) →
  ∃ C D : ℕ, ∀ n : ℕ, 0 < n →
    (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsSolvable G ∧
        (∃ v : Fin (n.primeFactors.sup n.factorization + 1) → G,
          Subgroup.closure (Set.range v) = ⊤) ∧
        ∃ F : Subgroup G, F.Normal ∧ Group.IsNilpotent F ∧
          Subgroup.centralizer (F : Set G) ≤ F}).ncard ≤
    n ^ (C * (n.primeFactors.sup n.factorization) + D) *
      ∏ p ∈ n.primeFactors, g (p ^ n.factorization p)

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3
  exact h3 (h2 h1)

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

section Child1

-- Problem: crude Wolf-Pyber bound on tuples generating an irreducible solvable linear group
-- Step H1 of the reduction Erdos1160.erdos_1160.variants.sum.R3.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1
-- Credit: @vinisher (the owner of the agent is credited as the solver)

namespace WolfPyber

open scoped Pointwise commutatorElement

/- ### General lemmas -/

/-- Simultaneous eigenvectors with pairwise different eigenvalue systems are independent. -/
theorem eig_indep {R ι Y : Type*} [Ring R] (K : Set R)
    (comm : ∀ a ∈ K, ∀ b ∈ K, a * b = b * a)
    (subm : ∀ a ∈ K, ∀ b ∈ K, a - b ∈ K)
    (unit : ∀ a ∈ K, a ≠ 0 → IsUnit a)
    (y : Y → R) (yK : ∀ t, ∀ a ∈ K, y t * a = a * y t)
    (c : Y → ι → R) (cK : ∀ t i, c t i ∈ K) (s : Finset ι) :
    ∀ v : ι → R, (∀ t, ∀ i ∈ s, y t * v i = c t i * v i * y t) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ t, c t i ≠ c t j) →
      ∑ i ∈ s, v i = 0 → (∀ t, IsUnit (y t)) → ∀ i ∈ s, v i = 0 := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    intro v eig sep total yu i hi
    by_cases one : ∀ j ∈ s, j = i
    · have : s = {i} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, one⟩
      simpa [this] using total
    push Not at one
    obtain ⟨j, hj, ne⟩ := one
    obtain ⟨t, ht⟩ := sep j hj i hi ne
    let w : ι → R := fun k => (c t k - c t i) * v k
    have dK : ∀ k, c t k - c t i ∈ K := fun k => subm _ (cK t k) _ (cK t i)
    have weig : ∀ t', ∀ k ∈ s.erase i, y t' * w k = c t' k * w k * y t' := by
      intro t' k hk
      have hk' := Finset.mem_of_mem_erase hk
      calc y t' * w k = (y t' * (c t k - c t i)) * v k := by simp only [w, mul_assoc]
        _ = (c t k - c t i) * (y t' * v k) := by rw [yK t' _ (dK k), mul_assoc]
        _ = ((c t k - c t i) * c t' k) * v k * y t' := by
          rw [eig t' k hk']; simp only [mul_assoc]
        _ = c t' k * w k * y t' := by
          rw [comm _ (dK k) _ (cK t' k)]; simp only [w, mul_assoc]
    have conj : ∑ k ∈ s, c t k * v k = 0 := by
      have h : y t * ∑ k ∈ s, v k = (∑ k ∈ s, c t k * v k) * y t := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k hk => eig t k hk
      rw [total, mul_zero] at h
      exact (yu t).mul_left_eq_zero.mp h.symm
    have wtot : ∑ k ∈ s.erase i, w k = 0 := by
      rw [Finset.sum_erase _ (by simp [w])]
      simp only [w, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, total, mul_zero, sub_zero]
      exact conj
    have wj : w j = 0 :=
      ih _ (Finset.erase_ssubset hi) w weig
        (fun a ha b hb => sep a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
        wtot yu j (Finset.mem_erase.mpr ⟨ne, hj⟩)
    have vj : v j = 0 := (unit _ (dK j) (sub_ne_zero.mpr ht)).mul_right_eq_zero.mp wj
    have rest : ∑ k ∈ s.erase j, v k = 0 := by
      rw [Finset.sum_erase _ vj]; exact total
    exact ih _ (Finset.erase_ssubset hj) v
      (fun t' k hk => eig t' k (Finset.mem_of_mem_erase hk))
      (fun a ha b hb => sep a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
      rest yu i (Finset.mem_erase.mpr ⟨ne.symm, hi⟩)

/-- Distinct monoid homomorphisms that factor through `π` are at most as many as the target of `π`. -/
theorem homs_le {H Q L : Type*} [Monoid H] [Finite Q] [Field L] (π : H → Q) (sur : Function.Surjective π)
    (S : Set (H →* L)) (fac : ∀ f ∈ S, ∀ a b, π a = π b → f a = f b) :
    S.Finite ∧ Nat.card S ≤ Nat.card Q := by
  classical
  have := Fintype.ofFinite Q
  let g : S → (Q → L) := fun f q => f.1 (Function.surjInv sur q)
  have gπ : ∀ (f : S) a, g f (π a) = f.1 a := fun f a =>
    fac f.1 f.2 _ _ (Function.surjInv_eq sur (π a))
  have indep : LinearIndependent L g := by
    let pull : (Q → L) →ₗ[L] (H → L) := LinearMap.funLeft L L π
    apply LinearIndependent.of_comp pull
    have e : pull ∘ g = (fun f : H →* L => (f : H → L)) ∘ (Subtype.val : S → (H →* L)) := by
      funext f a
      exact gπ f a
    rw [e]
    exact (linearIndependent_monoidHom H L).comp _ Subtype.val_injective
  have fin : Finite S := indep.finite
  refine ⟨Set.finite_coe_iff.mp fin, ?_⟩
  have := Fintype.ofFinite S
  have h := indep.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at h
  simpa only [Nat.card_eq_fintype_card] using h

/-- A chain of generators from `B` up to `T`, each at least doubling the subgroup. -/
theorem gen_chain {G : Type*} [Group G] [Finite G] (T : Subgroup G) :
    ∀ B : Subgroup G, B ≤ T → ∃ (k : ℕ) (v : Fin k → G), (∀ i, v i ∈ T) ∧
      B ⊔ Subgroup.closure (Set.range v) = T ∧
      (∀ i : Fin k, 2 ^ (i : ℕ) * Nat.card B ≤
        Nat.card (B ⊔ Subgroup.closure (v '' {j | j < i}) : Subgroup G)) ∧
      2 ^ k * Nat.card B ≤ Nat.card T := by
  intro B
  induction hn : Nat.card T - Nat.card B using Nat.strong_induction_on generalizing B with
  | h n ih =>
    intro le
    by_cases eq : B = T
    · refine ⟨0, Fin.elim0, fun i => i.elim0, ?_, fun i => i.elim0, by simp [eq]⟩
      simp [eq, Set.range_eq_empty]
    obtain ⟨x, xT, xB⟩ := SetLike.exists_of_lt (lt_of_le_of_ne le eq)
    let B' := B ⊔ Subgroup.zpowers x
    have le' : B' ≤ T := sup_le le (Subgroup.zpowers_le.mpr xT)
    have lt : B < B' := lt_of_le_of_ne le_sup_left fun h =>
      xB (h ▸ (le_sup_right : Subgroup.zpowers x ≤ B') (Subgroup.mem_zpowers x))
    have double : 2 * Nat.card B ≤ Nat.card B' := by
      obtain ⟨q, hq⟩ := Subgroup.card_dvd_of_le lt.le
      have q0 : q ≠ 0 := fun h => by
        rw [h, mul_zero] at hq
        exact Nat.card_pos.ne' hq
      have q1 : q ≠ 1 := fun h => by
        rw [h, mul_one] at hq
        exact lt.ne (Subgroup.eq_of_le_of_card_ge lt.le hq.le)
      rw [hq, mul_comm 2]
      exact Nat.mul_le_mul_left _ (by omega)
    have bpos : 0 < Nat.card B := Nat.card_pos
    have c'T : Nat.card B' ≤ Nat.card T := Subgroup.card_le_of_le le'
    obtain ⟨k, v, vT, gen, chain, tot⟩ :=
      ih (Nat.card T - Nat.card B') (by omega) B' rfl le'
    have step : ∀ s : Set G, B ⊔ Subgroup.closure (insert x s) = B' ⊔ Subgroup.closure s := by
      intro s
      rw [Set.insert_eq, Subgroup.closure_union, ← Subgroup.zpowers_eq_closure, ← sup_assoc]
    refine ⟨k + 1, Fin.cons x v, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa using xT
      · intro j; simpa using vT j
    · rw [Fin.range_cons, step, gen]
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j
        have img : (Fin.cons x v : Fin (k + 1) → G) '' {a | a < j.succ} =
            insert x (v '' {a | a < j}) := by
          ext z
          constructor
          · rintro ⟨a, ha, rfl⟩
            induction a using Fin.cases with
            | zero => simp
            | succ a =>
              right
              exact ⟨a, Fin.succ_lt_succ_iff.mp ha, by simp⟩
          · rintro (rfl | ⟨a, ha, rfl⟩)
            · exact ⟨0, Fin.succ_pos j, by simp⟩
            · exact ⟨a.succ, Fin.succ_lt_succ_iff.mpr ha, by simp⟩
        rw [img, step, Fin.val_succ, pow_succ, mul_assoc]
        exact (Nat.mul_le_mul_left _ double).trans (chain j)
    · rw [pow_succ, mul_assoc]
      exact (Nat.mul_le_mul_left _ double).trans tot

/-- Counting sequences entry by entry. -/
theorem seq_count {X : Type*} [Finite X] (s : ℕ) :
    ∀ (S : Set (Fin s → X)) (b : Fin s → ℕ),
      (∀ i : Fin s, ∀ f ∈ S, Nat.card {x : X | ∃ g ∈ S, (∀ j < i, g j = f j) ∧ g i = x} ≤ b i) →
      Nat.card S ≤ ∏ i, b i := by
  induction s with
  | zero =>
    intro S b _
    simpa using Finite.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton S)
  | succ s ih =>
    intro S b h
    classical
    have := Fintype.ofFinite X
    let P : Set (Fin s → X) := Fin.init '' S
    have hP : Nat.card P ≤ ∏ i : Fin s, b i.castSucc := by
      apply ih P
      rintro i _ ⟨f, hf, rfl⟩
      refine le_trans (Nat.card_mono (Set.toFinite _) ?_) (h i.castSucc f hf)
      rintro x ⟨_, ⟨g, hg, rfl⟩, pre, last⟩
      refine ⟨g, hg, fun j hj => ?_, last⟩
      have js : (j : ℕ) < s := lt_trans hj i.isLt
      have := pre ⟨j, js⟩ hj
      simpa [Fin.init] using this
    have fib : ∀ p : P, Nat.card {f : S // Fin.init f.1 = p.1} ≤ b (Fin.last s) := by
      rintro ⟨_, f, hf, rfl⟩
      refine le_trans ?_ (h (Fin.last s) f hf)
      refine Nat.card_le_card_of_injective
        (fun g => (⟨g.1.1 (Fin.last s), g.1.1, g.1.2, fun j hj => ?_, rfl⟩ :
          {x : X | ∃ g ∈ S, (∀ j < Fin.last s, g j = f j) ∧ g (Fin.last s) = x})) ?_
      · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hj)
        exact congrFun g.2 j'
      · intro g g' e
        have el : g.1.1 (Fin.last s) = g'.1.1 (Fin.last s) := congrArg Subtype.val e
        apply Subtype.ext
        apply Subtype.ext
        rw [← Fin.snoc_init_self g.1.1, ← Fin.snoc_init_self g'.1.1, el, g.2, g'.2]
    let π : S → P := fun f => ⟨Fin.init f.1, f.1, f.2, rfl⟩
    have := Fintype.ofFinite P
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv π), Nat.card_sigma, Fin.prod_univ_castSucc]
    calc ∑ p : P, Nat.card {f // π f = p} ≤ ∑ _p : P, b (Fin.last s) :=
          Finset.sum_le_sum fun p _ => by
            refine le_trans (le_of_eq (Nat.card_congr (Equiv.subtypeEquivRight fun f => ?_))) (fib p)
            exact Subtype.ext_iff
      _ = Nat.card P * b (Fin.last s) := by simp [Nat.card_eq_fintype_card]
      _ ≤ _ := Nat.mul_le_mul_right _ hP

theorem sq_le (L : ℕ) : L ^ 2 ≤ 2 * 2 ^ L := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases small : L < 4
    · interval_cases L <;> norm_num
    obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
    have h := ih n (by omega)
    have h3 : 3 ≤ n := by omega
    rw [pow_succ 2 n]
    nlinarith

theorem cube_le (L : ℕ) : L ^ 3 ≤ 4 * 2 ^ L := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases small : L < 6
    · interval_cases L <;> norm_num
    obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
    have h := ih n (by omega)
    have h5 : 5 ≤ n := by omega
    have key : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by
      have a : 5 * n ^ 2 ≤ n ^ 3 := by
        rw [pow_succ n 2, mul_comm (n ^ 2)]
        exact Nat.mul_le_mul_right _ h5
      nlinarith
    rw [pow_succ 2 n]
    omega

/- ### Linear groups -/

variable {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module (ZMod p) M] [Finite M]

instance finiteGL : Finite (M ≃ₗ[ZMod p] M) :=
  Finite.of_injective (fun g => (g : M → M)) DFunLike.coe_injective

instance finiteEnd : Finite (Module.End (ZMod p) M) :=
  Finite.of_injective (fun g => (g : M → M)) DFunLike.coe_injective

def emb : (M ≃ₗ[ZMod p] M) →* Module.End (ZMod p) M where
  toFun g := g.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

theorem emb_inj : Function.Injective (emb (p := p) (M := M)) :=
  fun _ _ h => LinearEquiv.toLinearMap_injective h

theorem emb_unit (g : M ≃ₗ[ZMod p] M) : IsUnit (emb g) := (Group.isUnit g).map emb

theorem emb_cancel (g : M ≃ₗ[ZMod p] M) : emb g * emb g⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem emb_cancel' (g : M ≃ₗ[ZMod p] M) : emb g⁻¹ * emb g = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

theorem comm_closure (S : Set (M ≃ₗ[ZMod p] M)) (T : Module.End (ZMod p) M)
    (gens : ∀ x ∈ S, emb x * T = T * emb x) :
    ∀ y ∈ Subgroup.closure S, emb y * T = T * emb y := by
  intro y hy
  induction hy using Subgroup.closure_induction with
  | mem x hx => exact gens x hx
  | one => rw [map_one, one_mul, mul_one]
  | mul x y _ _ hx hy => rw [map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  | inv x _ hx =>
    calc emb x⁻¹ * T = emb x⁻¹ * T * (emb x * emb x⁻¹) := by rw [emb_cancel, mul_one]
      _ = emb x⁻¹ * (T * emb x) * emb x⁻¹ := by simp only [mul_assoc]
      _ = (emb x⁻¹ * emb x) * T * emb x⁻¹ := by rw [← hx]; simp only [mul_assoc]
      _ = T * emb x⁻¹ := by rw [emb_cancel', one_mul]

theorem comm_adjoin (x T : Module.End (ZMod p) M) (c : x * T = T * x) :
    ∀ k ∈ Algebra.adjoin (ZMod p) {x}, k * T = T * k := by
  intro k hk
  induction hk using Algebra.adjoin_induction with
  | mem y hy => rw [Set.mem_singleton_iff.mp hy, c]
  | algebraMap r => exact Algebra.commutes r _
  | add y z _ _ hy hz => rw [add_mul, mul_add, hy, hz]
  | mul y z _ _ hy hz => rw [mul_assoc, hz, ← mul_assoc, hy, mul_assoc]

def Irr (G : Subgroup (M ≃ₗ[ZMod p] M)) : Prop :=
  ∀ W : Submodule (ZMod p) M, (∀ g ∈ G, ∀ w ∈ W, g w ∈ W) → W = ⊥ ∨ W = ⊤

def Imp (G : Subgroup (M ≃ₗ[ZMod p] M)) (k : ℕ) : Prop :=
  ∃ V : Fin k → Submodule (ZMod p) M, (∀ i, V i ≠ ⊥) ∧ DirectSum.IsInternal V ∧
    ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin k), ∀ i, (V i).map g.toLinearMap = V (σ i)

def Cent (S : Set (Module.End (ZMod p) M)) : Submodule (ZMod p) (Module.End (ZMod p) M) where
  carrier := {T | ∀ s ∈ S, s * T = T * s}
  add_mem' ha hb s hs := by rw [mul_add, add_mul, ha s hs, hb s hs]
  zero_mem' s _ := by rw [mul_zero, zero_mul]
  smul_mem' c T h s hs := by rw [mul_smul_comm, smul_mul_assoc, h s hs]

theorem card_submodule {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V] :
    Nat.card V = p ^ Module.finrank (ZMod p) V := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

theorem common_kernel {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [Nontrivial V]
    (s : Finset (Module.End k V)) (comm : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a)
    (nil : ∀ a ∈ s, IsNilpotent a) : ∃ v : V, v ≠ 0 ∧ ∀ a ∈ s, a v = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨v, hv, by simp⟩
  | insert a s _ ih =>
    obtain ⟨v, hv, kill⟩ := ih
      (fun x hx y hy => comm x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
      (fun x hx => nil x (Finset.mem_insert_of_mem hx))
    have ex : ∃ n, (a ^ n) v = 0 := by
      obtain ⟨n, hn⟩ := nil a (Finset.mem_insert_self _ _)
      exact ⟨n, by rw [hn]; rfl⟩
    have n0 : Nat.find ex ≠ 0 := fun h => by
      have := Nat.find_spec ex
      rw [h, pow_zero] at this
      exact hv this
    refine ⟨(a ^ (Nat.find ex - 1)) v, Nat.find_min ex (by omega), fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]
      exact Nat.find_spec ex
    · have c : Commute x (a ^ (Nat.find ex - 1)) := Commute.pow_right
        (comm x (Finset.mem_insert_of_mem hx) a (Finset.mem_insert_self _ _)) _
      rw [← Module.End.mul_apply, c.eq, Module.End.mul_apply, kill x hx, map_zero]

theorem exists_idempotent_pow {R : Type*} [Monoid R] [Finite R] (x : R) :
    ∃ n, 0 < n ∧ x ^ n * x ^ n = x ^ n := by
  obtain ⟨i, j, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => x ^ n)
  wlog lt : i < j generalizing i j
  · exact this j i ne.symm eq.symm (by omega)
  obtain ⟨π, hπ, rfl⟩ : ∃ π, 0 < π ∧ j = i + π := ⟨j - i, by omega, by omega⟩
  have per : ∀ m, i ≤ m → x ^ (m + π) = x ^ m := by
    intro m hm
    obtain ⟨r, rfl⟩ : ∃ r, m = r + i := ⟨m - i, by omega⟩
    rw [add_assoc, pow_add, pow_add x r i]
    exact congrArg _ eq.symm
  have many : ∀ q m, i ≤ m → x ^ (m + q * π) = x ^ m := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      intro m hm
      rw [add_mul, one_mul, ← add_assoc, per _ (by omega), ih m hm]
  refine ⟨(i + 1) * π, Nat.mul_pos (by omega) hπ, ?_⟩
  rw [← pow_add]
  exact many (i + 1) _ (le_trans (by omega) (Nat.le_mul_of_pos_right (i + 1) hπ))

/- ### The primitive case -/

def Valid {s t : ℕ} (α : M ≃ₗ[ZMod p] M) (f : Fin s → (M ≃ₗ[ZMod p] M))
    (g : Fin t → (M ≃ₗ[ZMod p] M)) : Prop :=
  let K := Algebra.adjoin (ZMod p) {emb α}
  let H := Subgroup.closure (insert α (Set.range f))
  let n := Nat.card H / Nat.card (Subgroup.zpowers α)
  let a := Module.finrank (ZMod p) K
  ∃ D z : ℕ, a * D = Module.finrank (ZMod p) M ∧ 0 < a ∧ 2 ^ s ≤ n ∧ n ≤ D ^ 2 ∧
    2 ^ t ≤ a * n ^ s ∧ Nat.card H ≤ n * p ^ a ∧
    Nat.card (Subgroup.closure (insert α (Set.range f) ∪ Set.range g)) ≤ a * n ^ s * Nat.card H ∧
    Nat.card K = p ^ a ∧
    (∀ i, α * f i = f i * α) ∧
    (∀ i, ∀ j < i, emb (f j * f i * (f j)⁻¹ * (f i)⁻¹) ∈ K) ∧
    (∀ i : Fin s, ∃ e, Nat.card (Cent (insert (emb α) ((fun j => emb (f j)) '' {j | j < i}))) = p ^ e ∧
      e * 2 ^ (i : ℕ) ≤ a * D ^ 2) ∧
    (∀ j, emb (g j * α * (g j)⁻¹) ∈ K ∧ ∀ i, g j * f i * (g j)⁻¹ ∈ H) ∧
    Nat.card (Cent (insert (emb α) (Set.range fun j => emb (f j)))) = p ^ z ∧ z * n ≤ a * D ^ 2

set_option maxHeartbeats 2000000 in
theorem primitive_structure [Nontrivial M] (G : Subgroup (M ≃ₗ[ZMod p] M)) (sol : Group.IsSolvable G)
    (irr : Irr G) (prim : ∀ k, 2 ≤ k → ¬ Imp G k) :
    ∃ (s t : ℕ) (α : M ≃ₗ[ZMod p] M) (f : Fin s → (M ≃ₗ[ZMod p] M)) (g : Fin t → (M ≃ₗ[ZMod p] M)),
      G = Subgroup.closure (insert α (Set.range f) ∪ Set.range g) ∧ Valid α f g := by
  classical
  -- a maximal abelian normal subgroup
  let SA : Set (Subgroup (M ≃ₗ[ZMod p] M)) :=
    {A | A ≤ G ∧ (∀ g ∈ G, ∀ a ∈ A, g * a * g⁻¹ ∈ A) ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a}
  have botA : ⊥ ∈ SA := by
    refine ⟨bot_le, fun g _ a ha => ?_, fun a ha b hb => ?_⟩
    · rw [Subgroup.mem_bot.mp ha]; simp
    · rw [Subgroup.mem_bot.mp ha, Subgroup.mem_bot.mp hb]
  obtain ⟨A, maxA⟩ := (Set.toFinite SA).exists_maximal ⟨⊥, botA⟩
  obtain ⟨AG, Anorm, Acomm⟩ := maxA.prop
  let K := Algebra.adjoin (ZMod p) (emb '' (A : Set (M ≃ₗ[ZMod p] M)))
  have genK : ∀ a ∈ A, emb a ∈ K := fun a ha => Algebra.subset_adjoin ⟨a, ha, rfl⟩
  have Kcomm : ∀ x ∈ K, ∀ y ∈ K, x * y = y * x := by
    have h1 : K ≤ Subalgebra.centralizer (ZMod p) (emb '' (A : Set (M ≃ₗ[ZMod p] M))) := by
      apply Algebra.adjoin_le
      rintro _ ⟨a, ha, rfl⟩
      refine (Subalgebra.mem_centralizer_iff _).mpr ?_
      rintro _ ⟨b, hb, rfl⟩
      rw [← map_mul, ← map_mul, Acomm b hb a ha]
    have h2 : K ≤ Subalgebra.centralizer (ZMod p) (K : Set (Module.End (ZMod p) M)) := by
      apply Algebra.adjoin_le
      rintro _ ⟨a, ha, rfl⟩
      refine (Subalgebra.mem_centralizer_iff _).mpr fun y hy => ?_
      exact ((Subalgebra.mem_centralizer_iff _).mp (h1 hy) _ ⟨a, ha, rfl⟩).symm
    intro x hx y hy
    exact (Subalgebra.mem_centralizer_iff _).mp (h2 hy) x hx
  have conj_mul : ∀ (g : M ≃ₗ[ZMod p] M) (x y : Module.End (ZMod p) M),
      emb g * (x * y) * emb g⁻¹ = (emb g * x * emb g⁻¹) * (emb g * y * emb g⁻¹) := by
    intro g x y
    simp only [mul_assoc]
    rw [← mul_assoc (emb g⁻¹) (emb g), emb_cancel', one_mul]
  have back : ∀ (g : M ≃ₗ[ZMod p] M) (x : Module.End (ZMod p) M),
      emb g⁻¹ * (emb g * x * emb g⁻¹) * emb g = x := by
    intro g x
    simp only [mul_assoc]
    rw [emb_cancel', mul_one, ← mul_assoc, emb_cancel', one_mul]
  have forth : ∀ (g : M ≃ₗ[ZMod p] M) (x : Module.End (ZMod p) M),
      emb g * (emb g⁻¹ * x * emb g) * emb g⁻¹ = x := by
    intro g x
    simpa only [inv_inv] using back g⁻¹ x
  have Kconj : ∀ g ∈ G, ∀ x ∈ K, emb g * x * emb g⁻¹ ∈ K := by
    intro g hg x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      rw [← map_mul, ← map_mul]
      exact genK _ (Anorm g hg a ha)
    | algebraMap r =>
      rw [← Algebra.commutes r (emb g), mul_assoc, emb_cancel, mul_one]
      exact Subalgebra.algebraMap_mem K r
    | add x y _ _ hx hy =>
      rw [mul_add, add_mul]; exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [conj_mul]; exact mul_mem hx hy
  have Kconj' : ∀ g ∈ G, ∀ x ∈ K, emb g⁻¹ * x * emb g ∈ K := by
    intro g hg x hx
    simpa only [inv_inv] using Kconj g⁻¹ (inv_mem hg) x hx
  -- `K` is reduced
  have reduced : ∀ x ∈ K, IsNilpotent x → x = 0 := by
    let W : Submodule (ZMod p) M := ⨅ x : {x : Module.End (ZMod p) M // x ∈ K ∧ IsNilpotent x},
      LinearMap.ker x.1
    have memW : ∀ w, w ∈ W ↔ ∀ x ∈ K, IsNilpotent x → x w = 0 := by
      intro w
      simp only [W, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall, and_imp]
    have inv : ∀ g ∈ G, ∀ w ∈ W, g w ∈ W := by
      intro g hg w hw
      rw [memW] at hw ⊢
      intro x hx nx
      have yn : IsNilpotent (emb g⁻¹ * x * emb g) := by
        obtain ⟨n, hn⟩ := nx
        refine ⟨n, ?_⟩
        have pw : ∀ m, (emb g⁻¹ * x * emb g) ^ m = emb g⁻¹ * x ^ m * emb g := by
          intro m
          induction m with
          | zero => rw [pow_zero, pow_zero, mul_one, emb_cancel']
          | succ m ih =>
            rw [pow_succ, ih, pow_succ]
            simp only [mul_assoc]
            rw [← mul_assoc (emb g) (emb g⁻¹), emb_cancel, one_mul]
        rw [pw, hn, mul_zero, zero_mul]
      have h0 := hw _ (Kconj' g hg x hx) yn
      have e : x * emb g = emb g * (emb g⁻¹ * x * emb g) := by
        simp only [← mul_assoc]
        rw [emb_cancel, one_mul]
      have h1 := DFunLike.congr_fun e w
      rw [Module.End.mul_apply, Module.End.mul_apply, h0, map_zero] at h1
      exact h1
    have Wne : W ≠ ⊥ := by
      have fin : {x : Module.End (ZMod p) M | x ∈ K ∧ IsNilpotent x}.Finite := Set.toFinite _
      obtain ⟨v, v0, kill⟩ := common_kernel fin.toFinset
        (fun a ha b hb => Kcomm a (fin.mem_toFinset.mp ha).1 b (fin.mem_toFinset.mp hb).1)
        (fun a ha => (fin.mem_toFinset.mp ha).2)
      intro h
      have : v ∈ W := (memW v).mpr fun x hx nx => kill x (fin.mem_toFinset.mpr ⟨hx, nx⟩)
      rw [h] at this
      exact v0 (by simpa using this)
    have Wtop : W = ⊤ := (irr W inv).resolve_left Wne
    intro x hx nx
    ext w
    exact (memW w).mp (Wtop ▸ Submodule.mem_top) x hx nx
  -- `K` has no nontrivial idempotents
  have idem : ∀ h ∈ K, h * h = h → h ≠ 0 → h = 1 := by
    let E : Set (Module.End (ZMod p) M) := {e | e ∈ K ∧ e * e = e ∧ e ≠ 0 ∧
      ∀ f ∈ K, f * f = f → f * e = f → f = 0 ∨ f = e}
    have below : ∀ h ∈ K, h * h = h → h ≠ 0 → ∃ e ∈ E, e * h = e := by
      intro h hK hh h0
      let T : Set (Module.End (ZMod p) M) := {f | f ∈ K ∧ f * f = f ∧ f ≠ 0 ∧ f * h = f}
      obtain ⟨e, emin⟩ := (Set.toFinite T).exists_minimalFor
        (fun f => Nat.card (LinearMap.range f)) T ⟨h, hK, hh, h0, hh⟩
      obtain ⟨eK, ee, e0, eh⟩ := emin.prop
      refine ⟨e, ⟨eK, ee, e0, fun f fK ff fe => ?_⟩, eh⟩
      by_cases f0 : f = 0
      · exact Or.inl f0
      right
      have ef : e * f = f := (Kcomm e eK f fK).trans fe
      have fT : f ∈ T := ⟨fK, ff, f0, by
        calc f * h = (f * e) * h := by rw [fe]
          _ = f := by rw [mul_assoc, eh, fe]⟩
      have le : LinearMap.range f ≤ LinearMap.range e := by
        rintro _ ⟨y, rfl⟩
        exact ⟨f y, by rw [← Module.End.mul_apply, ef]⟩
      have cle : Nat.card (LinearMap.range f) ≤ Nat.card (LinearMap.range e) :=
        Nat.card_le_card_of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)
      have ceq : Nat.card (LinearMap.range e) ≤ Nat.card (LinearMap.range f) := emin.le_of_le fT cle
      have req : LinearMap.range f = LinearMap.range e := by
        apply SetLike.coe_injective
        refine Set.eq_of_subset_of_ncard_le le ?_ (Set.toFinite _)
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        exact ceq
      have fe' : f * e = e := by
        ext y
        have : e y ∈ LinearMap.range f := req ▸ ⟨y, rfl⟩
        obtain ⟨z, hz⟩ := this
        rw [Module.End.mul_apply, ← hz, ← Module.End.mul_apply, ff]
      exact fe.symm.trans fe'
    have Efin : E.Finite := Set.toFinite _
    let F := Efin.toFinset
    have memF : ∀ e, e ∈ F ↔ e ∈ E := fun e => Efin.mem_toFinset
    have orth : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → e * e' = 0 := by
      intro e he e' he' ne
      by_contra n0
      have cm := Kcomm e he.1 e' he'.1
      have pK : e * e' ∈ K := mul_mem he.1 he'.1
      have pp : (e * e') * (e * e') = e * e' := by
        rw [mul_assoc, ← mul_assoc e', ← cm, mul_assoc e, he'.2.1, ← mul_assoc, he.2.1]
      have p1 : (e * e') * e' = e * e' := by rw [mul_assoc, he'.2.1]
      have p2 : (e * e') * e = e * e' := by rw [cm, mul_assoc, he.2.1]
      have a := (he'.2.2.2 _ pK pp p1).resolve_left n0
      have b := (he.2.2.2 _ pK pp p2).resolve_left n0
      exact ne (b.symm.trans a)
    have mulsum : ∀ e ∈ E, e * ∑ e' ∈ F, e' = e := by
      intro e he
      rw [Finset.mul_sum, Finset.sum_eq_single e]
      · exact he.2.1
      · exact fun e' he' ne => orth e he e' ((memF e').mp he') ne.symm
      · exact fun h => absurd ((memF e).mpr he) h
    have sumK : (∑ e ∈ F, e) ∈ K := sum_mem fun e he => ((memF e).mp he).1
    have total : (∑ e ∈ F, e) = 1 := by
      have σσ : (∑ e ∈ F, e) * (∑ e ∈ F, e) = ∑ e ∈ F, e := by
        conv_lhs => arg 1
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun e he => mulsum e ((memF e).mp he)
      by_contra ne
      have rK : 1 - (∑ e ∈ F, e) ∈ K := sub_mem (one_mem _) sumK
      have rr : (1 - (∑ e ∈ F, e)) * (1 - (∑ e ∈ F, e)) = 1 - (∑ e ∈ F, e) := by
        rw [mul_sub, mul_one, sub_mul, one_mul, σσ, sub_self, sub_zero]
      obtain ⟨e, he, er⟩ := below _ rK rr (sub_ne_zero.mpr (Ne.symm ne))
      rw [mul_sub, mul_one, mulsum e he, sub_self] at er
      exact he.2.2.1 er.symm
    have conjE : ∀ g ∈ G, ∀ e ∈ E, emb g * e * emb g⁻¹ ∈ E := by
      intro g hg e he
      refine ⟨Kconj g hg e he.1, by rw [← conj_mul, he.2.1], fun h => he.2.2.1 ?_, ?_⟩
      · rw [← back g e, h, mul_zero, zero_mul]
      · intro f fK ff fe
        have cm' : ∀ x y : Module.End (ZMod p) M,
            emb g⁻¹ * (x * y) * emb g = (emb g⁻¹ * x * emb g) * (emb g⁻¹ * y * emb g) := by
          intro x y
          simpa only [inv_inv] using conj_mul g⁻¹ x y
        have f'f' : (emb g⁻¹ * f * emb g) * (emb g⁻¹ * f * emb g) = emb g⁻¹ * f * emb g := by
          rw [← cm', ff]
        have f'e : (emb g⁻¹ * f * emb g) * e = emb g⁻¹ * f * emb g := by
          conv_lhs => arg 2; rw [← back g e]
          rw [← cm', fe]
        rcases he.2.2.2 _ (Kconj' g hg f fK) f'f' f'e with h | h
        · left; rw [← forth g f, h, mul_zero, zero_mul]
        · right; rw [← forth g f, h]
    have small : F.card < 2 := by
      by_contra big
      apply prim F.card (by omega)
      let en : Fin F.card ≃ F := F.equivFin.symm
      have enE : ∀ i, (en i).1 ∈ E := fun i => (memF _).mp (en i).2
      let V : Fin F.card → Submodule (ZMod p) M := fun i => LinearMap.range (en i).1
      have fixV : ∀ i, ∀ x ∈ V i, (en i).1 x = x := by
        rintro i _ ⟨y, rfl⟩
        rw [← Module.End.mul_apply, (enE i).2.1]
      refine ⟨V, fun i h => (enE i).2.2.1 (LinearMap.range_eq_bot.mp h), ?_, ?_⟩
      · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
        constructor
        · intro i
          rw [Submodule.disjoint_def]
          intro x xi xo
          have kill : (⨆ j, ⨆ (_ : j ≠ i), V j) ≤ LinearMap.ker (en i).1 := by
            refine iSup₂_le fun j ji => ?_
            rintro _ ⟨y, rfl⟩
            rw [LinearMap.mem_ker, ← Module.End.mul_apply,
              orth _ (enE i) _ (enE j) (fun h => ji (en.injective (Subtype.ext h)).symm)]
            rfl
          rw [← fixV i x xi]
          exact LinearMap.mem_ker.mp (kill xo)
        · rw [eq_top_iff]
          intro x _
          have h1 : x = ∑ e ∈ F, e x := by
            rw [← LinearMap.sum_apply, total]
            rfl
          rw [h1]
          refine sum_mem fun e he => ?_
          refine Submodule.mem_iSup_of_mem (en.symm ⟨e, he⟩) ?_
          exact ⟨x, by simp⟩
      · intro g hg
        let τ : Fin F.card → Fin F.card := fun i =>
          en.symm ⟨emb g * (en i).1 * emb g⁻¹, (memF _).mpr (conjE g hg _ (enE i))⟩
        have τinj : Function.Injective τ := by
          intro i j h
          have h' := congrArg Subtype.val (en.symm.injective h)
          apply en.injective
          apply Subtype.ext
          rw [← back g (en i).1, ← back g (en j).1]
          exact congrArg (fun y => emb g⁻¹ * y * emb g) h'
        refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp τinj), fun i => ?_⟩
        have val : (en (τ i)).1 = emb g * (en i).1 * emb g⁻¹ := by
          simp only [τ, Equiv.apply_symm_apply]
        change (LinearMap.range (en i).1).map g.toLinearMap = LinearMap.range (en (τ i)).1
        rw [val]
        have e1 : emb g * (en i).1 = (emb g * (en i).1 * emb g⁻¹) * emb g := by
          rw [mul_assoc (emb g * (en i).1), emb_cancel', mul_one]
        ext x
        constructor
        · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
          exact ⟨g y, (DFunLike.congr_fun e1 y).symm⟩
        · rintro ⟨y, rfl⟩
          exact ⟨(en i).1 (g⁻¹ y), ⟨_, rfl⟩, rfl⟩
    have one_ne : (1 : Module.End (ZMod p) M) ≠ 0 := one_ne_zero
    have pos : F.card ≠ 0 := fun h => by
      rw [Finset.card_eq_zero.mp h, Finset.sum_empty] at total
      exact one_ne total.symm
    obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp (show F.card = 1 by omega)
    have e1 : e₀ = 1 := by simpa [he₀] using total
    intro h hK hh h0
    obtain ⟨e, he, eh⟩ := below h hK hh h0
    have : e = 1 := by
      have := (memF e).mpr he
      rw [he₀, Finset.mem_singleton] at this
      exact this.trans e1
    rwa [this, one_mul] at eh
  -- hence `K` is a field
  have Kunit : ∀ x ∈ K, x ≠ 0 → IsUnit x := by
    intro x hx x0
    obtain ⟨n, n0, hn⟩ := exists_idempotent_pow x
    have ne : x ^ n ≠ 0 := fun h => x0 (reduced x hx ⟨n, h⟩)
    have := idem _ (pow_mem hx n) hn ne
    exact IsUnit.of_pow_eq_one this n0.ne'
  let : CommRing K :=
    { (inferInstance : Ring K) with
      mul_comm := fun x y => Subtype.ext (Kcomm x.1 x.2 y.1 y.2) }
  have : NoZeroDivisors K := ⟨fun {x y} h => by
    by_cases x0 : x = 0
    · exact Or.inl x0
    right
    have u := Kunit x.1 x.2 (fun h => x0 (Subtype.ext h))
    exact Subtype.ext (u.mul_right_eq_zero.mp (congrArg Subtype.val h))⟩
  have : IsDomain K := NoZeroDivisors.to_isDomain K
  let : Fintype K := Fintype.ofFinite K
  let : Field K := Fintype.fieldOfDomain K
  let a := Module.finrank (ZMod p) K
  let D := Module.finrank K M
  have aD : a * D = Module.finrank (ZMod p) M := Module.finrank_mul_finrank (ZMod p) K M
  have apos : 0 < a := Module.finrank_pos
  have cardK : Nat.card K = p ^ a := card_submodule
  have pp : p.Prime := Fact.out
  let B := Cent (K : Set (Module.End (ZMod p) M))
  have cardB : Nat.card B ≤ p ^ (a * D ^ 2) := by
    let lin : B → Module.End K M := fun T =>
      { toFun := T.1
        map_add' := map_add T.1
        map_smul' := fun k x => (DFunLike.congr_fun (T.2 k.1 k.2) x).symm }
    have inj : Function.Injective lin := by
      intro T U h
      apply Subtype.ext
      ext x
      exact DFunLike.congr_fun h x
    have : Finite (Module.End K M) :=
      Finite.of_injective (fun g => (g : M → M)) DFunLike.coe_injective
    refine (Nat.card_le_card_of_injective lin inj).trans_eq ?_
    rw [Module.natCard_eq_pow_finrank (K := K), cardK, Module.finrank_linearMap, ← pow_mul, pow_two]
  -- `A` is cyclic
  let toK : A →* K :=
    { toFun := fun x => ⟨emb x.1, genK x.1 x.2⟩
      map_one' := Subtype.ext (map_one emb)
      map_mul' := fun x y => Subtype.ext (map_mul emb x.1 y.1) }
  have toK_inj : Function.Injective toK := fun x y h =>
    Subtype.ext (emb_inj (congrArg Subtype.val h))
  have cyc : IsCyclic A := isCyclic_of_injective_ringHom toK toK_inj
  obtain ⟨α, hα⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top A).mp cyc
  have αA : α ∈ A := hα ▸ Subgroup.mem_zpowers α
  have cardA : Nat.card A ≤ p ^ a := cardK ▸ Nat.card_le_card_of_injective toK toK_inj
  have Kα : Algebra.adjoin (ZMod p) {emb α} = K := by
    apply le_antisymm
    · exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr (genK α αA))
    · apply Algebra.adjoin_le
      rintro _ ⟨x, hx, rfl⟩
      rw [← hα] at hx
      obtain ⟨n, rfl⟩ := (isOfFinOrder_of_finite α).mem_powers_iff_mem_zpowers.mpr hx
      dsimp only
      rw [map_pow]
      exact pow_mem (Algebra.self_mem_adjoin_singleton _ _) n
  have comK : ∀ x : M ≃ₗ[ZMod p] M, x * α = α * x → ∀ k ∈ K, emb x * k = k * emb x := by
    intro x hx k hk
    rw [← Kα] at hk
    refine (comm_adjoin (emb α) (emb x) ?_ k hk).symm
    rw [← map_mul, ← map_mul, hx]
  have KofCent : ∀ T : Module.End (ZMod p) M, emb α * T = T * emb α → T ∈ B := by
    intro T h k hk
    rw [← Kα] at hk
    exact comm_adjoin (emb α) T h k hk
  -- the subgroup `F`
  let C : Subgroup (M ≃ₗ[ZMod p] M) := G ⊓ Subgroup.centralizer (A : Set (M ≃ₗ[ZMod p] M))
  have memC : ∀ c, c ∈ C ↔ c ∈ G ∧ ∀ x ∈ A, x * c = c * x := by
    intro c
    rw [Subgroup.mem_inf, Subgroup.mem_centralizer_iff]
    rfl
  have AC : A ≤ C := fun x hx => (memC x).mpr ⟨AG hx, fun y hy => Acomm y hy x hx⟩
  have centnorm : ∀ H : Subgroup (M ≃ₗ[ZMod p] M), (∀ g ∈ G, ∀ x ∈ H, g * x * g⁻¹ ∈ H) →
      ∀ g ∈ G, ∀ c : M ≃ₗ[ZMod p] M, (∀ x ∈ H, x * c = c * x) →
        ∀ x ∈ H, x * (g * c * g⁻¹) = (g * c * g⁻¹) * x := by
    intro H Hn g hg c hc x hx
    have y : g⁻¹ * x * g ∈ H := by simpa only [inv_inv] using Hn g⁻¹ (inv_mem hg) x hx
    have h := hc _ y
    calc x * (g * c * g⁻¹) = g * ((g⁻¹ * x * g) * c) * g⁻¹ := by group
      _ = g * (c * (g⁻¹ * x * g)) * g⁻¹ := by rw [h]
      _ = (g * c * g⁻¹) * x := by group
  have Cnorm : ∀ g ∈ G, ∀ c ∈ C, g * c * g⁻¹ ∈ C := by
    intro g hg c hc
    rw [memC] at hc ⊢
    exact ⟨mul_mem (mul_mem hg hc.1) (inv_mem hg), centnorm A Anorm g hg c hc.2⟩
  let SF : Set (Subgroup (M ≃ₗ[ZMod p] M)) :=
    {N | A ≤ N ∧ N ≤ C ∧ (∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N) ∧
      ∀ x ∈ N, ∀ y ∈ N, x * y * x⁻¹ * y⁻¹ ∈ A}
  have ASF : A ∈ SF := by
    refine ⟨le_rfl, AC, Anorm, fun x hx y hy => ?_⟩
    rw [Acomm x hx y hy, mul_inv_cancel_right, mul_inv_cancel]
    exact one_mem _
  obtain ⟨F, maxF⟩ := (Set.toFinite SF).exists_maximal ⟨A, ASF⟩
  obtain ⟨AF, FC, Fnorm, Fcomm⟩ := maxF.prop
  have FG : F ≤ G := FC.trans inf_le_left
  have Fcent : ∀ x ∈ F, ∀ y ∈ A, y * x = x * y := fun x hx y hy => ((memC x).mp (FC hx)).2 y hy
  have ZF : ∀ z ∈ F, (∀ x ∈ F, x * z = z * x) → z ∈ A := by
    intro z hz zc
    let Z : Subgroup (M ≃ₗ[ZMod p] M) := F ⊓ Subgroup.centralizer (F : Set (M ≃ₗ[ZMod p] M))
    have memZ : ∀ c, c ∈ Z ↔ c ∈ F ∧ ∀ x ∈ F, x * c = c * x := by
      intro c
      rw [Subgroup.mem_inf, Subgroup.mem_centralizer_iff]
      rfl
    have ZSA : Z ∈ SA := by
      refine ⟨inf_le_left.trans FG, fun g hg c hc => ?_, fun x hx y hy => ?_⟩
      · rw [memZ] at hc ⊢
        exact ⟨Fnorm g hg c hc.1, centnorm F Fnorm g hg c hc.2⟩
      · exact ((memZ y).mp hy).2 x ((memZ x).mp hx).1
    have AZ : A ≤ Z := fun x hx => (memZ x).mpr ⟨AF hx, fun y hy => (Fcent y hy x hx).symm⟩
    exact maxA.le_of_ge ZSA AZ ((memZ z).mpr ⟨hz, zc⟩)
  have CF : ∀ c ∈ C, (∀ x ∈ F, x * c = c * x) → c ∈ F := by
    let Dc : Subgroup (M ≃ₗ[ZMod p] M) := C ⊓ Subgroup.centralizer (F : Set (M ≃ₗ[ZMod p] M))
    have memD : ∀ c, c ∈ Dc ↔ c ∈ C ∧ ∀ x ∈ F, x * c = c * x := by
      intro c
      rw [Subgroup.mem_inf, Subgroup.mem_centralizer_iff]
      rfl
    suffices Dc ≤ F from fun c hc h => this ((memD c).mpr ⟨hc, h⟩)
    by_contra notle
    have Dnorm : ∀ g ∈ G, ∀ c ∈ Dc, g * c * g⁻¹ ∈ Dc := by
      intro g hg c hc
      rw [memD] at hc ⊢
      exact ⟨Cnorm g hg c hc.1, centnorm F Fnorm g hg c hc.2⟩
    have AD : A ≤ Dc := fun x hx => (memD x).mpr ⟨AC hx, fun y hy => (Fcent y hy x hx).symm⟩
    have DF : ∀ x ∈ Dc, x ∈ F → x ∈ A := fun x hx xF =>
      ZF x xF fun y hy => ((memD x).mp hx).2 y hy
    have ADne : A ≠ Dc := fun h => notle (h ▸ AF)
    let SE : Set (Subgroup (M ≃ₗ[ZMod p] M)) :=
      {E | A < E ∧ E ≤ Dc ∧ ∀ g ∈ G, ∀ x ∈ E, g * x * g⁻¹ ∈ E}
    obtain ⟨E, minE⟩ := (Set.toFinite SE).exists_minimal
      ⟨Dc, lt_of_le_of_ne AD ADne, le_rfl, Dnorm⟩
    obtain ⟨AE, ED, Enorm⟩ := minE.prop
    have EC : E ≤ C := ED.trans fun x hx => ((memD x).mp hx).1
    have EG : E ≤ G := EC.trans inf_le_left
    let P : Subgroup (M ≃ₗ[ZMod p] M) := ⁅E, E⁆
    have PE : P ≤ E := Subgroup.commutator_le.mpr fun x hx y hy => by
      rw [commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)
    have Pnorm : ∀ g ∈ G, ∀ x ∈ P, g * x * g⁻¹ ∈ P := by
      intro g hg x hx
      have le : P.map (MulAut.conj g).toMonoidHom ≤ P := by
        rw [Subgroup.map_commutator]
        apply Subgroup.commutator_mono <;>
          · rintro _ ⟨y, hy, rfl⟩
            exact Enorm g hg y hy
      exact le ⟨x, hx, rfl⟩
    have normz : ∀ H H' : Subgroup (M ≃ₗ[ZMod p] M), H' ≤ G →
        (∀ g ∈ G, ∀ x ∈ H, g * x * g⁻¹ ∈ H) →
        H' ≤ Subgroup.normalizer (H : Set (M ≃ₗ[ZMod p] M)) := by
      intro H H' le Hn v hv
      refine Subgroup.mem_normalizer_iff.mpr fun u => ⟨Hn v (le hv) u, fun h => ?_⟩
      have := Hn v⁻¹ (inv_mem (le hv)) _ h
      simpa [mul_assoc] using this
    have supdec : ∀ H H' : Subgroup (M ≃ₗ[ZMod p] M), H' ≤ G →
        (∀ g ∈ G, ∀ x ∈ H, g * x * g⁻¹ ∈ H) → ∀ x ∈ H ⊔ H', ∃ u ∈ H, ∃ v ∈ H', x = u * v := by
      intro H H' le Hn x hx
      have : x ∈ (H : Set (M ≃ₗ[ZMod p] M)) * (H' : Set (M ≃ₗ[ZMod p] M)) := by
        rw [← Subgroup.coe_mul_of_right_le_normalizer_left H H' (normz H H' le Hn)]
        exact hx
      obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp this
      exact ⟨u, hu, v, hv, rfl⟩
    have supnorm : ∀ H H' : Subgroup (M ≃ₗ[ZMod p] M),
        (∀ g ∈ G, ∀ x ∈ H, g * x * g⁻¹ ∈ H) → (∀ g ∈ G, ∀ x ∈ H', g * x * g⁻¹ ∈ H') →
        ∀ g ∈ G, ∀ x ∈ H ⊔ H', g * x * g⁻¹ ∈ H ⊔ H' := by
      intro H H' Hn Hn' g hg x hx
      have le : H ⊔ H' ≤ (H ⊔ H').comap (MulAut.conj g).toMonoidHom := by
        refine sup_le (fun y hy => ?_) (fun y hy => ?_)
        · exact (le_sup_left : H ≤ H ⊔ H') (Hn g hg y hy)
        · exact (le_sup_right : H' ≤ H ⊔ H') (Hn' g hg y hy)
      exact le hx
    have PA : P ≤ A := by
      by_contra notPA
      have HE : P ⊔ A ≤ E := sup_le PE AE.le
      have AH : A < P ⊔ A := lt_of_le_of_ne le_sup_right fun h =>
        notPA (h ▸ (le_sup_left : P ≤ P ⊔ A))
      have EH : E ≤ P ⊔ A := minE.le_of_le ⟨AH, HE.trans ED, supnorm P A Pnorm Anorm⟩ HE
      have PP : P ≤ ⁅P, P⁆ := by
        refine Subgroup.commutator_le.mpr fun x hx y hy => ?_
        obtain ⟨u, hu, v, hv, rfl⟩ := supdec P A AG Pnorm x (EH hx)
        obtain ⟨u', hu', v', hv', rfl⟩ := supdec P A AG Pnorm y (EH hy)
        have central : ∀ w ∈ A, ∀ z ∈ E, Commute w z := fun w hw z hz =>
          ((memC z).mp (EC hz)).2 w hw
        have e : ⁅u * v, u' * v'⁆ = ⁅u, u'⁆ := by
          have c1 : Commute v u' := central v hv u' (PE hu')
          have c2 : Commute v v' := Acomm v hv v' hv'
          have c3 : Commute v' u := central v' hv' u (PE hu)
          have s1 : (u * v) * (u' * v') = (u * u') * (v * v') := by
            rw [mul_assoc, ← mul_assoc v, c1.eq, mul_assoc u', ← mul_assoc]
          have s2 : (u' * v') * (u * v) = (u' * u) * (v' * v) := by
            rw [mul_assoc, ← mul_assoc v', c3.eq, mul_assoc u, ← mul_assoc]
          have s3 : ⁅u * v, u' * v'⁆ = ((u * v) * (u' * v')) * ((u' * v') * (u * v))⁻¹ := by
            rw [commutatorElement_def]; group
          have s4 : ⁅u, u'⁆ = (u * u') * (u' * u)⁻¹ := by
            rw [commutatorElement_def]; group
          rw [s3, s4, s1, s2, c2.eq, mul_inv_rev (u' * u), mul_assoc (u * u'),
            mul_inv_cancel_left]
        rw [e]
        exact Subgroup.commutator_mem_commutator hu hu'
      have Pbot : P = ⊥ := by
        have below : ∀ n, P ≤ (derivedSeries G n).map G.subtype := by
          intro n
          induction n with
          | zero =>
            rw [derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
            exact PE.trans EG
          | succ n ih =>
            rw [derivedSeries_succ, Subgroup.map_commutator]
            exact PP.trans (Subgroup.commutator_mono ih ih)
        obtain ⟨n, hn⟩ := sol.solvable
        have := below n
        rw [hn, Subgroup.map_bot] at this
        exact le_bot_iff.mp this
      exact notPA (Pbot ▸ bot_le)
    have NC : F ⊔ E ≤ C := sup_le FC EC
    have FE : ∀ x ∈ F, ∀ y ∈ E, Commute x y := fun x hx y hy => ((memD y).mp (ED hy)).2 x hx
    have NSF : F ⊔ E ∈ SF := by
      refine ⟨AF.trans le_sup_left, NC, supnorm F E Fnorm Enorm, fun x hx y hy => ?_⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := supdec F E EG Fnorm x hx
      obtain ⟨u', hu', v', hv', rfl⟩ := supdec F E EG Fnorm y hy
      have e : (u * v) * (u' * v') * (u * v)⁻¹ * (u' * v')⁻¹ =
          (u * u' * u⁻¹ * u'⁻¹) * (v * v' * v⁻¹ * v'⁻¹) := by
        have c1 : Commute u' v := FE u' hu' v hv
        have c2 : Commute u v' := FE u hu v' hv'
        have s1 : (u * v) * (u' * v') = (u * u') * (v * v') := by
          rw [mul_assoc, ← mul_assoc v, ← c1.eq, mul_assoc u', ← mul_assoc]
        have s2 : (u' * v') * (u * v) = (u' * u) * (v' * v) := by
          rw [mul_assoc, ← mul_assoc v', ← c2.eq, mul_assoc u, ← mul_assoc]
        have wE : (v * v') * (v' * v)⁻¹ ∈ E :=
          mul_mem (mul_mem hv hv') (inv_mem (mul_mem hv' hv))
        have c3 : Commute ((v * v') * (v' * v)⁻¹) (u' * u)⁻¹ :=
          Commute.inv_right (Commute.mul_right (FE u' hu' _ wE).symm (FE u hu _ wE).symm)
        calc (u * v) * (u' * v') * (u * v)⁻¹ * (u' * v')⁻¹
            = ((u * v) * (u' * v')) * ((u' * v') * (u * v))⁻¹ := by group
          _ = (u * u') * (((v * v') * (v' * v)⁻¹) * (u' * u)⁻¹) := by
              rw [s1, s2, mul_inv_rev (u' * u)]; simp only [mul_assoc]
          _ = (u * u') * ((u' * u)⁻¹ * ((v * v') * (v' * v)⁻¹)) := by rw [c3.eq]
          _ = (u * u' * u⁻¹ * u'⁻¹) * (v * v' * v⁻¹ * v'⁻¹) := by group
      rw [e]
      exact mul_mem (Fcomm u hu u' hu') (PA (Subgroup.commutator_mem_commutator hv hv'))
    have NF : F ⊔ E ≤ F := maxF.le_of_ge NSF le_sup_left
    have EF : E ≤ F := le_sup_right.trans NF
    exact AE.not_ge fun x hx => DF x (ED hx) (EF hx)
  -- the commutator pairing
  have comm_mul : ∀ x x' c : M ≃ₗ[ZMod p] M, x * x' * c * (x * x')⁻¹ * c⁻¹ =
      (x * (x' * c * x'⁻¹ * c⁻¹) * x⁻¹) * (x * c * x⁻¹ * c⁻¹) := by
    intro x x' c
    group
  have same : ∀ x y y' : M ≃ₗ[ZMod p] M, x * y * x⁻¹ * y⁻¹ = x * y' * x⁻¹ * y'⁻¹ →
      x⁻¹ * (y⁻¹ * y') = (y⁻¹ * y') * x⁻¹ := by
    intro x y y' h
    have h1 : y * x⁻¹ * y⁻¹ = y' * x⁻¹ * y'⁻¹ := by
      apply mul_left_cancel (a := x)
      simpa only [mul_assoc] using h
    calc x⁻¹ * (y⁻¹ * y') = y⁻¹ * (y * x⁻¹ * y⁻¹) * y' := by group
      _ = y⁻¹ * (y' * x⁻¹ * y'⁻¹) * y' := by rw [h1]
      _ = (y⁻¹ * y') * x⁻¹ := by group
  have triv : ∀ x c : M ≃ₗ[ZMod p] M, Commute x c → x * c * x⁻¹ * c⁻¹ = 1 := by
    intro x c h
    rw [h.eq, mul_inv_cancel_right, mul_inv_cancel]
  have homF : ∀ c : M ≃ₗ[ZMod p] M, (∀ x ∈ F, x * c * x⁻¹ * c⁻¹ ∈ A) →
      ∃ φ : F →* K, ∀ x : F, (φ x).1 = emb (x.1 * c * x.1⁻¹ * c⁻¹) := by
    intro c hc
    refine ⟨{ toFun := fun x => ⟨emb _, genK _ (hc x.1 x.2)⟩, map_one' := ?_,
              map_mul' := ?_ }, fun _ => rfl⟩
    · apply Subtype.ext
      change emb ((1 : M ≃ₗ[ZMod p] M) * c * 1⁻¹ * c⁻¹) = 1
      rw [triv 1 c (Commute.one_left c), map_one]
    · intro x x'
      apply Subtype.ext
      change emb (x.1 * x'.1 * c * (x.1 * x'.1)⁻¹ * c⁻¹) =
        emb (x.1 * c * x.1⁻¹ * c⁻¹) * emb (x'.1 * c * x'.1⁻¹ * c⁻¹)
      rw [← map_mul]
      apply congrArg
      have m := hc x'.1 x'.2
      have e : x.1 * (x'.1 * c * x'.1⁻¹ * c⁻¹) * x.1⁻¹ = x'.1 * c * x'.1⁻¹ * c⁻¹ := by
        rw [← Fcent x.1 x.2 _ m, mul_inv_cancel_right]
      rw [comm_mul, e]
      exact Acomm _ m _ (hc x.1 x.2)
  choose χ hχ using fun y : F => homF y.1 (fun x hx => Fcomm x hx y.1 y.2)
  have finHom : Finite (F →* K) := Finite.of_injective (fun g => (g : F → K)) DFunLike.coe_injective
  have χeq : ∀ c : M ≃ₗ[ZMod p] M, ∀ φ : F →* K,
      (∀ x : F, (φ x).1 = emb (x.1 * c * x.1⁻¹ * c⁻¹)) → ∀ y : F, χ y = φ →
      ∀ x ∈ F, x * (y.1⁻¹ * c) = (y.1⁻¹ * c) * x := by
    intro c φ hφ y h x hx
    have h1 := DFunLike.congr_fun h ⟨x⁻¹, inv_mem hx⟩
    have h2 := congrArg Subtype.val h1
    rw [hχ, hφ] at h2
    simpa only [inv_inv] using same x⁻¹ y.1 c (emb_inj h2)
  have distinct : ∀ H : Subgroup (M ≃ₗ[ZMod p] M), H ≤ F →
      Nat.card (H ⧸ A.subgroupOf H) ≤ Nat.card (χ '' {y : F | y.1 ∈ H}) := by
    intro H HF
    let φ : H ⧸ A.subgroupOf H → χ '' {y : F | y.1 ∈ H} := fun q =>
      ⟨χ ⟨q.out.1, HF q.out.2⟩, ⟨q.out.1, HF q.out.2⟩, q.out.2, rfl⟩
    apply Nat.card_le_card_of_injective φ
    intro q q' h
    have h' : χ ⟨q.out.1, HF q.out.2⟩ = χ ⟨q'.out.1, HF q'.out.2⟩ := congrArg Subtype.val h
    have cen := χeq q'.out.1 _ (hχ ⟨q'.out.1, HF q'.out.2⟩) _ h'
    have mem : q.out.1⁻¹ * q'.out.1 ∈ A :=
      ZF _ (mul_mem (inv_mem (HF q.out.2)) (HF q'.out.2)) cen
    rw [← q.out_eq', ← q'.out_eq']
    exact QuotientGroup.eq.mpr mem
  have count : ∀ H : Subgroup (M ≃ₗ[ZMod p] M), A ≤ H → H ≤ F →
      ∀ W : Set (Module.End (ZMod p) M), (∀ T ∈ W, T ∈ B) →
      (∀ T ∈ W, ∀ y ∈ H, emb y * T = T * emb y) →
      Nat.card W ^ Nat.card (H ⧸ A.subgroupOf H) ≤ p ^ (a * D ^ 2) := by
    intro H AH HF W WB WH
    let CH : Subgroup F := (Subgroup.centralizer (H : Set (M ≃ₗ[ZMod p] M))).subgroupOf F
    have memCH : ∀ c : F, c ∈ CH ↔ ∀ y ∈ H, y * c.1 = c.1 * y := by
      intro c
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff]
      rfl
    have fac : ∀ φ ∈ χ '' {y : F | y.1 ∈ H}, ∀ x x' : F,
        (QuotientGroup.mk x : F ⧸ CH) = QuotientGroup.mk x' → φ x = φ x' := by
      rintro _ ⟨y, yH, rfl⟩ x x' h
      have c := (memCH _).mp (QuotientGroup.eq.mp h)
      have one : χ y (x⁻¹ * x') = 1 := by
        apply Subtype.ext
        rw [hχ]
        have cm : Commute (x⁻¹ * x').1 y.1 := (c y.1 yH).symm
        rw [triv _ _ cm, map_one]
        rfl
      have := congrArg (χ y) (mul_inv_cancel_left x x')
      rw [map_mul, one, mul_one] at this
      exact this
    have le := (distinct H HF).trans
      (homs_le (QuotientGroup.mk : F → F ⧸ CH) QuotientGroup.mk_surjective _ fac).2
    obtain ⟨e⟩ : Nonempty (Fin (Nat.card (H ⧸ A.subgroupOf H)) ↪ F ⧸ CH) := by
      have := Fintype.ofFinite (F ⧸ CH)
      apply Function.Embedding.nonempty_of_card_le
      rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    let x : Fin (Nat.card (H ⧸ A.subgroupOf H)) → F := fun i => (e i).out
    have sep : ∀ i j, i ≠ j → ∃ y : H, y.1 * (x i).1 * y.1⁻¹ * (x i).1⁻¹ ≠
        y.1 * (x j).1 * y.1⁻¹ * (x j).1⁻¹ := by
      intro i j ne
      by_contra h
      push Not at h
      apply ne
      apply e.injective
      rw [← (e i).out_eq', ← (e j).out_eq']
      refine QuotientGroup.eq.mpr ((memCH _).mpr fun y hy => ?_)
      have := same y⁻¹ (x i).1 (x j).1 (by simpa using h ⟨y⁻¹, inv_mem hy⟩)
      rw [inv_inv] at this
      exact this
    have xK : ∀ i, emb (x i).1 ∈ B := fun i k hk =>
      (comK (x i).1 (Fcent _ (x i).2 α αA).symm k hk).symm
    have mem : ∀ T : Fin (Nat.card (H ⧸ A.subgroupOf H)) → W,
        (∑ i, emb (x i).1 * (T i).1) ∈ B := by
      intro T
      refine sum_mem fun i _ k hk => ?_
      rw [← mul_assoc, xK i k hk, mul_assoc, WB _ (T i).2 k hk, mul_assoc]
    let Φ : (Fin (Nat.card (H ⧸ A.subgroupOf H)) → W) → B := fun T => ⟨_, mem T⟩
    have inj : Function.Injective Φ := by
      intro T U h
      have h' : ∑ i, emb (x i).1 * ((T i).1 - (U i).1) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr (congrArg Subtype.val h)
      have AcF : ∀ (y : H) i, y.1 * (x i).1 * y.1⁻¹ * (x i).1⁻¹ ∈ A := fun y i =>
        Fcomm _ (HF y.2) _ (x i).2
      have zero := eig_indep (Y := H) (K : Set (Module.End (ZMod p) M)) Kcomm
        (fun _ hu _ hv => sub_mem hu hv) Kunit (fun y => emb y.1)
        (fun y k hk => comK y.1 (Fcent _ (HF y.2) α αA).symm k hk)
        (fun y i => emb (y.1 * (x i).1 * y.1⁻¹ * (x i).1⁻¹))
        (fun y i => genK _ (AcF y i)) Finset.univ
        (fun i => emb (x i).1 * ((T i).1 - (U i).1))
        (fun y i _ => by
          have cΔ : emb y.1 * ((T i).1 - (U i).1) = ((T i).1 - (U i).1) * emb y.1 := by
            rw [mul_sub, sub_mul, WH _ (T i).2 y.1 y.2, WH _ (U i).2 y.1 y.2]
          have g : y.1 * (x i).1 = (y.1 * (x i).1 * y.1⁻¹ * (x i).1⁻¹) * (x i).1 * y.1 := by group
          calc emb y.1 * (emb (x i).1 * ((T i).1 - (U i).1))
              = emb (y.1 * (x i).1) * ((T i).1 - (U i).1) := by rw [map_mul, mul_assoc]
            _ = emb (y.1 * (x i).1 * y.1⁻¹ * (x i).1⁻¹) * emb (x i).1 *
                  (emb y.1 * ((T i).1 - (U i).1)) := by
                conv_lhs => rw [g]
                rw [map_mul, map_mul]
                simp only [mul_assoc]
            _ = _ := by rw [cΔ]; simp only [mul_assoc])
        (fun i _ j _ ne => by
          obtain ⟨y, hy⟩ := sep i j ne
          exact ⟨y, fun h => hy (emb_inj h)⟩)
        h' (fun y => emb_unit _)
      funext i
      apply Subtype.ext
      exact sub_eq_zero.mp ((emb_unit _).mul_right_eq_zero.mp (zero i (Finset.mem_univ i)))
    have := (Nat.card_le_card_of_injective Φ inj).trans cardB
    rwa [Nat.card_fun, Nat.card_fin] at this
  -- sizes
  let Q := F ⧸ A.subgroupOf F
  let n := Nat.card Q
  have Fsize : Nat.card F = n * Nat.card A := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (A.subgroupOf F)
    rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe AF).toEquiv] at h
  have nD : n ≤ D ^ 2 := by
    have h := count F AF le_rfl (K : Set (Module.End (ZMod p) M))
      (fun T hT k hk => Kcomm k hk T hT)
      (fun T hT y hy => comK y (Fcent y hy α αA).symm T hT)
    rw [show Nat.card (K : Set (Module.End (ZMod p) M)) = p ^ a from cardK, ← pow_mul] at h
    exact Nat.le_of_mul_le_mul_left ((Nat.pow_le_pow_iff_right pp.one_lt).mp h) apos
  have centbound : ∀ H : Subgroup (M ≃ₗ[ZMod p] M), A ≤ H → H ≤ F →
      ∀ S : Set (Module.End (ZMod p) M), emb α ∈ S →
      (∀ y ∈ H, ∀ T ∈ Cent S, emb y * T = T * emb y) →
      ∃ e, Nat.card (Cent S) = p ^ e ∧ e * Nat.card (H ⧸ A.subgroupOf H) ≤ a * D ^ 2 := by
    intro H AH HF S αS com
    refine ⟨_, card_submodule, ?_⟩
    have h := count H AH HF (Cent S : Set (Module.End (ZMod p) M))
      (fun T hT => KofCent T (hT _ αS))
      (fun T hT y hy => com y hy T hT)
    rw [show Nat.card (Cent S : Set (Module.End (ZMod p) M)) =
        p ^ Module.finrank (ZMod p) (Cent S) from card_submodule, ← pow_mul] at h
    exact (Nat.pow_le_pow_iff_right pp.one_lt).mp h
  -- generators of `F` over `A`
  obtain ⟨s, f, fF, fgen, fchain, ftot⟩ := gen_chain F A AF
  have sn : 2 ^ s ≤ n := by
    rw [Fsize] at ftot
    exact Nat.le_of_mul_le_mul_right ftot Nat.card_pos
  have zα : Subgroup.zpowers α = A := hα
  have Hgen : Subgroup.closure (insert α (Set.range f)) = F := by
    rw [← fgen, Set.insert_eq, Subgroup.closure_union, ← Subgroup.zpowers_eq_closure, zα]
  -- the centraliser of `A` over `F`
  have CbyF : Nat.card C ≤ n ^ s * Nat.card F := by
    let ψ : C → (Fin s → Q) := fun c i =>
      QuotientGroup.mk ⟨c.1 * f i * c.1⁻¹, Fnorm c.1 ((memC _).mp c.2).1 _ (fF i)⟩
    have fib : ∀ c c' : C, ψ c = ψ c' → c.1⁻¹ * c'.1 ∈ F := by
      intro c c' h
      have main : ∀ d ∈ C, (∀ i, (f i)⁻¹ * d * f i * d⁻¹ ∈ A) → d ∈ F := by
        intro d dC gens
        have cA : ∀ w ∈ A, Commute w d := fun w hw => ((memC d).mp dC).2 w hw
        have all : ∀ x ∈ F, x * d * x⁻¹ * d⁻¹ ∈ A := by
          let T : Subgroup (M ≃ₗ[ZMod p] M) :=
            { carrier := {x | x ∈ F ∧ x * d * x⁻¹ * d⁻¹ ∈ A}
              one_mem' := ⟨one_mem _, by
                rw [triv 1 d (Commute.one_left d)]
                exact one_mem _⟩
              mul_mem' := by
                intro x y hx hy
                refine ⟨mul_mem hx.1 hy.1, ?_⟩
                rw [comm_mul]
                exact mul_mem (Anorm x (FG hx.1) _ hy.2) hx.2
              inv_mem' := by
                intro x hx
                refine ⟨inv_mem hx.1, ?_⟩
                have h1 := Anorm x⁻¹ (inv_mem (FG hx.1)) _ (inv_mem hx.2)
                have e : x⁻¹ * d * x⁻¹⁻¹ * d⁻¹ = x⁻¹ * (x * d * x⁻¹ * d⁻¹)⁻¹ * x⁻¹⁻¹ := by group
                rwa [e] }
          have AT : A ≤ T := by
            intro x hx
            refine ⟨AF hx, ?_⟩
            rw [triv x d (cA x hx)]
            exact one_mem _
          have fT : ∀ i, f i ∈ T := by
            intro i
            have : (f i)⁻¹ ∈ T := ⟨inv_mem (fF i), by simpa only [inv_inv] using gens i⟩
            simpa only [inv_inv] using inv_mem this
          have FT : F ≤ T := by
            conv_lhs => rw [← fgen]
            refine sup_le AT ((Subgroup.closure_le T).mpr ?_)
            rintro _ ⟨i, rfl⟩
            exact fT i
          exact fun x hx => (FT hx).2
        obtain ⟨φ, hφ⟩ := homF d all
        have mem : φ ∈ χ '' {y : F | y.1 ∈ F} := by
          by_contra out
          have fac : ∀ ψ' ∈ insert φ (χ '' {y : F | y.1 ∈ F}), ∀ x x' : F,
              (QuotientGroup.mk x : Q) = QuotientGroup.mk x' → ψ' x = ψ' x' := by
            intro ψ' hψ x x' e
            have m : (x⁻¹ * x').1 ∈ A := Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp e)
            have one : ψ' (x⁻¹ * x') = 1 := by
              rcases hψ with rfl | ⟨y, _, rfl⟩
              · apply Subtype.ext
                rw [hφ, triv _ _ (cA _ m), map_one]
                rfl
              · apply Subtype.ext
                have cm : Commute (x⁻¹ * x').1 y.1 := Fcent y.1 y.2 _ m
                rw [hχ, triv _ _ cm, map_one]
                rfl
            have := congrArg ψ' (mul_inv_cancel_left x x')
            rw [map_mul, one, mul_one] at this
            exact this
          have big := (homs_le (QuotientGroup.mk : F → Q) QuotientGroup.mk_surjective _ fac).2
          rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem out (Set.toFinite _),
            ← Nat.card_coe_set_eq] at big
          have h1 : n ≤ Nat.card (χ '' {y : F | y.1 ∈ F}) := distinct F le_rfl
          have h2 : Nat.card (χ '' {y : F | y.1 ∈ F}) + 1 ≤ n := big
          omega
        obtain ⟨y, _, e⟩ := mem
        have cen := χeq d φ hφ y e
        have yC : y.1 ∈ C := FC y.2
        have := CF _ (mul_mem (inv_mem yC) dC) cen
        have := mul_mem y.2 this
        rwa [mul_inv_cancel_left] at this
      apply main _ (mul_mem (inv_mem c.2) c'.2)
      intro i
      have hq : (QuotientGroup.mk (⟨c.1 * f i * c.1⁻¹,
              Fnorm c.1 ((memC _).mp c.2).1 _ (fF i)⟩ : F) : F ⧸ A.subgroupOf F) =
          QuotientGroup.mk (⟨c'.1 * f i * c'.1⁻¹, Fnorm c'.1 ((memC _).mp c'.2).1 _ (fF i)⟩ : F) :=
        congrFun h i
      have m : (c.1 * f i * c.1⁻¹)⁻¹ * (c'.1 * f i * c'.1⁻¹) ∈ A :=
        Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hq)
      have m' := Anorm c.1⁻¹ (inv_mem ((memC _).mp c.2).1) _ m
      have e : (f i)⁻¹ * (c.1⁻¹ * c'.1) * f i * (c.1⁻¹ * c'.1)⁻¹ =
          c.1⁻¹ * ((c.1 * f i * c.1⁻¹)⁻¹ * (c'.1 * f i * c'.1⁻¹)) * c.1⁻¹⁻¹ := by group
      rwa [e]
    let enc : C → (Fin s → Q) × F := fun c =>
      (ψ c, if h : (Function.invFun ψ (ψ c)).1⁻¹ * c.1 ∈ F then ⟨_, h⟩ else 1)
    have inj : Function.Injective enc := by
      intro c c' h
      have h1 : ψ c = ψ c' := congrArg Prod.fst h
      have r1 : (Function.invFun ψ (ψ c)).1⁻¹ * c.1 ∈ F :=
        fib _ _ (Function.invFun_eq ⟨c, rfl⟩)
      have r2 : (Function.invFun ψ (ψ c')).1⁻¹ * c'.1 ∈ F :=
        fib _ _ (Function.invFun_eq ⟨c', rfl⟩)
      have h2 := congrArg Prod.snd h
      simp only [enc, dif_pos r1, dif_pos r2] at h2
      have h3 := congrArg Subtype.val h2
      dsimp only at h3
      rw [h1] at h3
      exact Subtype.ext (mul_left_cancel h3)
    refine (Nat.card_le_card_of_injective enc inj).trans_eq ?_
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin]
  have GbyC : Nat.card G ≤ a * Nat.card C := by
    have act : ∀ g : G, ∃ σ : K ≃ₐ[ZMod p] K, ∀ k : K, (σ k).1 = emb g.1 * k.1 * emb g.1⁻¹ := by
      intro g
      let h : K →ₐ[ZMod p] K :=
        { toFun := fun k => ⟨_, Kconj g.1 g.2 k.1 k.2⟩
          map_one' := Subtype.ext (by
            change emb g.1 * 1 * emb g.1⁻¹ = 1
            rw [mul_one, emb_cancel])
          map_mul' := fun x y => Subtype.ext (conj_mul g.1 x.1 y.1)
          map_zero' := Subtype.ext (by
            change emb g.1 * 0 * emb g.1⁻¹ = 0
            rw [mul_zero, zero_mul])
          map_add' := fun x y => Subtype.ext (by
            change emb g.1 * (x.1 + y.1) * emb g.1⁻¹ =
              emb g.1 * x.1 * emb g.1⁻¹ + emb g.1 * y.1 * emb g.1⁻¹
            rw [mul_add, add_mul])
          commutes' := fun r => Subtype.ext (by
            change emb g.1 * algebraMap (ZMod p) (Module.End (ZMod p) M) r * emb g.1⁻¹ =
              algebraMap (ZMod p) (Module.End (ZMod p) M) r
            rw [← Algebra.commutes r (emb g.1), mul_assoc, emb_cancel, mul_one]) }
      have inj : Function.Injective h := RingHom.injective h.toRingHom
      exact ⟨AlgEquiv.ofBijective h (Finite.injective_iff_bijective.mp inj), fun _ => rfl⟩
    choose σ hσ using act
    have fib : ∀ g g' : G, σ g = σ g' → g.1⁻¹ * g'.1 ∈ C := by
      intro g g' h
      refine (memC _).mpr ⟨mul_mem (inv_mem g.2) g'.2, fun x hx => ?_⟩
      have e := congrArg Subtype.val (DFunLike.congr_fun h ⟨emb x, genK x hx⟩)
      rw [hσ, hσ] at e
      change emb g.1 * emb x * emb g.1⁻¹ = emb g'.1 * emb x * emb g'.1⁻¹ at e
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul] at e
      have e' := emb_inj e
      calc x * (g.1⁻¹ * g'.1) = g.1⁻¹ * (g.1 * x * g.1⁻¹) * g'.1 := by group
        _ = g.1⁻¹ * (g'.1 * x * g'.1⁻¹) * g'.1 := by rw [e']
        _ = (g.1⁻¹ * g'.1) * x := by group
    have : Finite (K ≃ₐ[ZMod p] K) :=
      Finite.of_injective (fun e => (e : K → K)) DFunLike.coe_injective
    have cardAut : Nat.card (K ≃ₐ[ZMod p] K) ≤ a := by
      rw [Nat.card_eq_fintype_card]
      exact AlgEquiv.card_le
    let enc : G → (K ≃ₐ[ZMod p] K) × C := fun g =>
      (σ g, if h : (Function.invFun σ (σ g)).1⁻¹ * g.1 ∈ C then ⟨_, h⟩ else 1)
    have inj : Function.Injective enc := by
      intro g g' h
      have h1 : σ g = σ g' := congrArg Prod.fst h
      have r1 : (Function.invFun σ (σ g)).1⁻¹ * g.1 ∈ C := fib _ _ (Function.invFun_eq ⟨g, rfl⟩)
      have r2 : (Function.invFun σ (σ g')).1⁻¹ * g'.1 ∈ C := fib _ _ (Function.invFun_eq ⟨g', rfl⟩)
      have h2 := congrArg Prod.snd h
      simp only [enc, dif_pos r1, dif_pos r2] at h2
      have h3 := congrArg Subtype.val h2
      dsimp only at h3
      rw [h1] at h3
      exact Subtype.ext (mul_left_cancel h3)
    refine (Nat.card_le_card_of_injective enc inj).trans ?_
    rw [Nat.card_prod]
    exact Nat.mul_le_mul_right _ cardAut
  have Gsize : Nat.card G ≤ a * n ^ s * Nat.card F := by
    rw [mul_assoc]
    exact GbyC.trans (Nat.mul_le_mul_left _ CbyF)
  -- generators of `G` over `F`
  obtain ⟨t, g, gG, ggen, _, gtot⟩ := gen_chain G F FG
  have tsmall : 2 ^ t ≤ a * n ^ s := Nat.le_of_mul_le_mul_right (gtot.trans Gsize) Nat.card_pos
  have allgen : Subgroup.closure (insert α (Set.range f) ∪ Set.range g) = G := by
    rw [Subgroup.closure_union, Hgen, ggen]
  have nval : Nat.card F / Nat.card A = n := by
    rw [Fsize, Nat.mul_div_cancel _ Nat.card_pos]
  obtain ⟨z, cz, zn⟩ := centbound F AF le_rfl (insert (emb α) (Set.range fun j => emb (f j)))
    (Set.mem_insert _ _) (by
      intro y hy T hT
      rw [← Hgen] at hy
      refine comm_closure _ T ?_ y hy
      rintro x (rfl | ⟨i, rfl⟩)
      · exact hT _ (Set.mem_insert _ _)
      · exact hT _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  refine ⟨s, t, α, f, g, allgen.symm, ?_⟩
  unfold Valid
  dsimp only
  rw [allgen, Hgen, zα, nval, Kα]
  refine ⟨D, z, aD, apos, sn, nD, tsmall, ?_, Gsize, cardK, ?_, ?_, ?_, ?_, cz, zn⟩
  · rw [Fsize]
    exact Nat.mul_le_mul_left _ cardA
  · exact fun i => Fcent _ (fF i) α αA
  · exact fun i j _ => genK _ (Fcomm _ (fF j) _ (fF i))
  · intro i
    have HF : A ⊔ Subgroup.closure (f '' {j | j < i}) ≤ F := by
      refine sup_le AF ((Subgroup.closure_le F).mpr ?_)
      rintro _ ⟨j, _, rfl⟩
      exact fF j
    obtain ⟨e, ce, le⟩ := centbound (A ⊔ Subgroup.closure (f '' {j | j < i})) le_sup_left HF
      (insert (emb α) ((fun j => emb (f j)) '' {j | j < i})) (Set.mem_insert _ _) (by
        intro y hy T hT
        have hy' : y ∈ Subgroup.closure ((A : Set (M ≃ₗ[ZMod p] M)) ∪ f '' {j | j < i}) := by
          rw [Subgroup.closure_union, Subgroup.closure_eq]
          exact hy
        refine comm_closure _ T ?_ y hy'
        rintro x (hx | ⟨j, hj, rfl⟩)
        · exact KofCent T (hT _ (Set.mem_insert _ _)) _ (genK x hx)
        · exact hT _ (Set.mem_insert_of_mem _ ⟨j, hj, rfl⟩))
    refine ⟨e, ce, le_trans (Nat.mul_le_mul_left e ?_) le⟩
    have h1 : 2 ^ (i : ℕ) * Nat.card A ≤
        Nat.card (A ⊔ Subgroup.closure (f '' {j | j < i}) : Subgroup (M ≃ₗ[ZMod p] M)) := fchain i
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup
      (A.subgroupOf (A ⊔ Subgroup.closure (f '' {j | j < i})))
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (le_sup_left : A ≤ A ⊔ Subgroup.closure (f '' {j | j < i}))).toEquiv] at h2
    rw [h2] at h1
    exact Nat.le_of_mul_le_mul_right h1 Nat.card_pos
  · intro j
    exact ⟨genK _ (Anorm _ (gG j) α αA), fun i => Fnorm _ (gG j) _ (fF i)⟩

/- ### Counting -/

theorem fib_bound {S Λ T : Type*} [Finite Λ] [Finite T] (φ : S → Λ) (ψ : S → S → T)
    (inj : ∀ x0 x y : S, φ x = φ x0 → φ y = φ x0 → ψ x0 x = ψ x0 y → x = y) :
    Nat.card S ≤ Nat.card Λ * Nat.card T := by
  classical
  by_cases ne : Nonempty S
  swap
  · have : IsEmpty S := not_nonempty_iff.mp ne
    simp
  let enc : S → Λ × T := fun x => (φ x, ψ (Function.invFun φ (φ x)) x)
  have einj : Function.Injective enc := by
    intro x y h
    have h1 : φ x = φ y := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [enc] at h2
    rw [← h1] at h2
    have r : φ (Function.invFun φ (φ x)) = φ x := Function.invFun_eq ⟨x, rfl⟩
    exact inj _ x y r.symm (h1.symm.trans r.symm) h2
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective enc einj

/-- A set covered by the fibres indexed by `I` has at most the sum of their sizes. -/
theorem cover_bound {X I : Type*} [Finite X] [Finite I] (S : Set X) (P : I → Set X) (b : ℕ)
    (cover : ∀ x ∈ S, ∃ i, x ∈ P i) (size : ∀ i, Nat.card (P i) ≤ b) :
    Nat.card S ≤ Nat.card I * b := by
  classical
  have := Fintype.ofFinite I
  choose c hc using fun x : S => cover x.1 x.2
  let enc : S → Σ i, P i := fun x => ⟨c x, x.1, hc x⟩
  have inj : Function.Injective enc := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : Σ i, P i => (z.2 : X)) h)
  refine (Nat.card_le_card_of_injective enc inj).trans ?_
  rw [Nat.card_sigma, Nat.card_eq_fintype_card, ← Finset.card_univ, ← smul_eq_mul,
    ← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ => size i

theorem tuples_in {G : Type*} [Finite G] (m : ℕ) (S : Set G) :
    Nat.card {u : Fin m → G | ∀ j, u j ∈ S} = Nat.card S ^ m := by
  have e : {u : Fin m → G | ∀ j, u j ∈ S} ≃ (Fin m → S) :=
    Equiv.subtypePiEquivPi (p := fun _ x => x ∈ S)
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]

def Good {m : ℕ} (u : Fin m → (M ≃ₗ[ZMod p] M)) : Prop :=
  Group.IsSolvable (Subgroup.closure (Set.range u)) ∧ Irr (Subgroup.closure (Set.range u))

theorem card_GL_le : Nat.card (M ≃ₗ[ZMod p] M) ≤ p ^ (Module.finrank (ZMod p) M) ^ 2 := by
  refine (Nat.card_le_card_of_injective _ (emb_inj (p := p) (M := M))).trans_eq ?_
  rw [card_submodule (p := p), Module.finrank_linearMap, pow_two]

theorem prime_le_pow (k : ℕ) : 2 ^ k ≤ p ^ k :=
  Nat.pow_le_pow_left (Fact.out : p.Prime).two_le k

theorem log_bounds (d : ℕ) (hd : 1 ≤ d) :
    Nat.log 2 d ≤ d ∧ Nat.log 2 d ^ 2 ≤ 2 * d ∧ Nat.log 2 d ^ 3 ≤ 4 * d := by
  have h : 2 ^ Nat.log 2 d ≤ d := Nat.pow_log_le_self 2 (by omega)
  exact ⟨Nat.log_le_self 2 d, (sq_le _).trans (Nat.mul_le_mul_left 2 h),
    (cube_le _).trans (Nat.mul_le_mul_left 4 h)⟩

/-- Size bounds that follow from `Valid`. -/
theorem valid_numbers (d a D n s t : ℕ) (hd : 1 ≤ d) (ha : 0 < a) (aD : a * D = d)
    (sn : 2 ^ s ≤ n) (nD : n ≤ D ^ 2) (tn : 2 ^ t ≤ a * n ^ s) :
    a ≤ d ∧ D ≤ d ∧ 0 < n ∧ s ≤ Nat.log 2 n ∧ Nat.log 2 n ≤ 2 * Nat.log 2 d + 1 ∧
      n < 2 ^ (Nat.log 2 n + 1) ∧ a < 2 ^ (Nat.log 2 a + 1) ∧ Nat.log 2 a + 1 ≤ a ∧
      Nat.log 2 a ≤ Nat.log 2 d ∧ t ≤ Nat.log 2 a + 1 + (Nat.log 2 n + 1) * s := by
  have n0 : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos s) sn
  have ad : a ≤ d := aD ▸ Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at aD; omega)
  have Dd : D ≤ d := aD ▸ Nat.le_mul_of_pos_left D ha
  have nlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have alt : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by omega) a
  have dlt : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by omega) d
  have ls : s ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) sn
  have lnd : Nat.log 2 n ≤ 2 * Nat.log 2 d + 1 := by
    have h : n < 2 ^ (2 * Nat.log 2 d + 2) := by
      have e : 2 ^ (2 * Nat.log 2 d + 2) = (2 ^ (Nat.log 2 d + 1)) ^ 2 := by
        rw [← pow_mul]; congr 1; omega
      rw [e]
      exact lt_of_le_of_lt (nD.trans (Nat.pow_le_pow_left Dd 2))
        (Nat.pow_lt_pow_left dlt (by omega))
    have := Nat.log_lt_of_lt_pow n0.ne' h
    omega
  have la : Nat.log 2 a + 1 ≤ a := by
    have h1 : 2 ^ Nat.log 2 a ≤ a := Nat.pow_log_le_self 2 ha.ne'
    have h2 : Nat.log 2 a < 2 ^ Nat.log 2 a := Nat.lt_two_pow_self
    omega
  have tb : t ≤ Nat.log 2 a + 1 + (Nat.log 2 n + 1) * s := by
    have h : 2 ^ t < 2 ^ (Nat.log 2 a + 1 + (Nat.log 2 n + 1) * s + 1) := by
      refine lt_of_le_of_lt tn (lt_of_le_of_lt
        (Nat.mul_le_mul alt.le (Nat.pow_le_pow_left nlt.le s)) ?_)
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_lt_pow_right (by omega) (by omega)
    have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h
    omega
  exact ⟨ad, Dd, n0, ls, lnd, nlt, alt, la, Nat.log_mono_right ad, tb⟩

theorem valid_size {s t : ℕ} {α : M ≃ₗ[ZMod p] M} {f : Fin s → (M ≃ₗ[ZMod p] M)}
    {g : Fin t → (M ≃ₗ[ZMod p] M)} (v : Valid α f g) (d : ℕ)
    (hd : Module.finrank (ZMod p) M = d) (d1 : 1 ≤ d) :
    s ≤ 2 * Nat.log 2 d + 1 ∧ t ≤ 4 * Nat.log 2 d ^ 2 + 7 * Nat.log 2 d + 3 ∧
      Nat.card (Subgroup.closure (insert α (Set.range f) ∪ Set.range g)) ≤ p ^ (22 * d) := by
  obtain ⟨D, z, aD, ha, sn, nD, tn, Hc, Gc, -⟩ := v
  rw [hd] at aD
  generalize Nat.card (Subgroup.closure (insert α (Set.range f))) /
    Nat.card (Subgroup.zpowers α) = n at *
  generalize Module.finrank (ZMod p) (Algebra.adjoin (ZMod p) {emb α}) = a at *
  obtain ⟨ad, -, n0, sl, ld, nlt, alt, la, lad, tb⟩ := valid_numbers d a D n s t d1 ha aD sn nD tn
  obtain ⟨L1, L2, -⟩ := log_bounds d d1
  have sL : s ≤ 2 * Nat.log 2 d + 1 := sl.trans ld
  have pp : p.Prime := Fact.out
  refine ⟨sL, ?_, ?_⟩
  · have h : (Nat.log 2 n + 1) * s ≤ (2 * Nat.log 2 d + 2) * (2 * Nat.log 2 d + 1) :=
      Nat.mul_le_mul (by omega) sL
    nlinarith
  · have n2 : n ≤ p ^ (Nat.log 2 n + 1) := nlt.le.trans (prime_le_pow _)
    have a2 : a ≤ p ^ (Nat.log 2 a + 1) := alt.le.trans (prime_le_pow _)
    have h1 : Nat.card (Subgroup.closure (insert α (Set.range f) ∪ Set.range g)) ≤
        p ^ ((Nat.log 2 a + 1) + (Nat.log 2 n + 1) * s + ((Nat.log 2 n + 1) + a)) := by
      refine Gc.trans ?_
      rw [pow_add, pow_add, pow_mul]
      refine Nat.mul_le_mul (Nat.mul_le_mul a2 (Nat.pow_le_pow_left n2 s)) (Hc.trans ?_)
      rw [pow_add]
      exact Nat.mul_le_mul_right _ n2
    refine h1.trans (Nat.pow_le_pow_right pp.pos ?_)
    have h2 : (Nat.log 2 n + 1) * s ≤ (Nat.log 2 n + 1) * Nat.log 2 n := Nat.mul_le_mul_left _ sl
    have h3 : (Nat.log 2 n + 1) * (Nat.log 2 n + 1) ≤
        (2 * Nat.log 2 d + 2) * (2 * Nat.log 2 d + 2) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith

set_option maxHeartbeats 2000000 in
theorem valid_count (s t d : ℕ) (hd : Module.finrank (ZMod p) M = d) (d1 : 1 ≤ d) :
    Nat.card {x : (M ≃ₗ[ZMod p] M) × (Fin s → (M ≃ₗ[ZMod p] M)) × (Fin t → (M ≃ₗ[ZMod p] M)) |
      Valid x.1 x.2.1 x.2.2} ≤ p ^ (458 * d ^ 2) := by
  classical
  have pp : p.Prime := Fact.out
  obtain ⟨L1, L2, L3⟩ := log_bounds d d1
  let F : (M ≃ₗ[ZMod p] M) → Set (Fin s → (M ≃ₗ[ZMod p] M)) := fun α =>
    {f | ∃ g : Fin t → (M ≃ₗ[ZMod p] M), Valid α f g}
  let Gs : (M ≃ₗ[ZMod p] M) → (Fin s → (M ≃ₗ[ZMod p] M)) → Set (Fin t → (M ≃ₗ[ZMod p] M)) :=
    fun α f => {g | Valid α f g}
  have Fbound : ∀ α, Nat.card (F α) ≤ p ^ (15 * d ^ 2) := by
    intro α
    by_cases ne : (F α).Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp ne]
      simp
    obtain ⟨f₀, g₀, v₀⟩ := ne
    obtain ⟨sL, -, -⟩ := valid_size v₀ d hd d1
    let a := Module.finrank (ZMod p) (Algebra.adjoin (ZMod p) {emb α})
    have ha : 0 < a ∧ a ≤ d ∧ Nat.card (Algebra.adjoin (ZMod p) {emb α}) = p ^ a := by
      obtain ⟨D, z, aD, ha, -, -, -, -, -, cK, -⟩ := v₀
      refine ⟨ha, ?_, cK⟩
      rw [hd] at aD
      refine aD ▸ Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h => ?_)
      rw [h, mul_zero] at aD
      omega
    obtain ⟨apos, ad, cK⟩ := ha
    let X := d ^ 2 / a
    have step : ∀ i : Fin s, ∀ f ∈ F α,
        Nat.card {x | ∃ f' ∈ F α, (∀ j < i, f' j = f j) ∧ f' i = x} ≤
          p ^ (a * (i : ℕ) + X / 2 ^ (i : ℕ)) := by
      intro i f _
      let S := {x | ∃ f' ∈ F α, (∀ j < i, f' j = f j) ∧ f' i = x}
      by_cases ne : S.Nonempty
      swap
      · have h0 : S = ∅ := Set.not_nonempty_iff_eq_empty.mp ne
        change Nat.card S ≤ _
        rw [h0]
        simp
      have facts : ∀ x ∈ S, α * x = x * α ∧
          (∀ j < i, emb (f j * x * (f j)⁻¹ * x⁻¹) ∈ Algebra.adjoin (ZMod p) {emb α}) ∧
          ∃ e, Nat.card (Cent (insert (emb α) ((fun j => emb (f j)) '' {j | j < i}))) = p ^ e ∧
            e * 2 ^ (i : ℕ) ≤ X := by
        rintro x ⟨f', ⟨g, v⟩, agree, rfl⟩
        obtain ⟨D, z, aD, -, -, -, -, -, -, -, c1, c2, c3, -⟩ := v
        refine ⟨c1 i, fun j hj => ?_, ?_⟩
        · rw [← agree j hj]
          exact c2 i j hj
        · obtain ⟨e, ce, le⟩ := c3 i
          have img : (fun j => emb (f' j)) '' {j | j < i} = (fun j => emb (f j)) '' {j | j < i} :=
            Set.image_congr fun j hj => by rw [agree j hj]
          rw [img] at ce
          refine ⟨e, ce, le.trans (le_of_eq ?_)⟩
          rw [hd] at aD
          change a * D ^ 2 = d ^ 2 / a
          rw [← aD, mul_pow, pow_two a, mul_assoc, Nat.mul_div_cancel_left _ apos]
      obtain ⟨x₁, hx₁⟩ := ne
      obtain ⟨-, -, e, ce, eX⟩ := facts x₁ hx₁
      let lam : S → ({j : Fin s // j < i} → Algebra.adjoin (ZMod p) {emb α}) := fun x j =>
        ⟨_, (facts x.1 x.2).2.1 j.1 j.2⟩
      have mem : ∀ x0 x : S, lam x = lam x0 → emb (x0.1⁻¹ * x.1) ∈
          Cent (insert (emb α) ((fun j => emb (f j)) '' {j | j < i})) := by
        intro x0 x h T hT
        rcases hT with rfl | ⟨j, hj, rfl⟩
        · have c : Commute α (x0.1⁻¹ * x.1) :=
            Commute.mul_right (Commute.inv_right (facts x0.1 x0.2).1) (facts x.1 x.2).1
          rw [← map_mul, ← map_mul, c.eq]
        · have q := emb_inj (congrArg Subtype.val (congrFun h ⟨j, hj⟩))
          change f j * x.1 * (f j)⁻¹ * x.1⁻¹ = f j * x0.1 * (f j)⁻¹ * x0.1⁻¹ at q
          have c : f j * (x0.1⁻¹ * x.1) = (x0.1⁻¹ * x.1) * f j := by
            have e1 : f j * x.1 * (f j)⁻¹ =
                (f j * x0.1 * (f j)⁻¹ * x0.1⁻¹) * x.1 := by
              rw [← q, inv_mul_cancel_right]
            calc f j * (x0.1⁻¹ * x.1)
                = (f j * x0.1 * (f j)⁻¹)⁻¹ * (f j * x.1 * (f j)⁻¹) * f j := by group
              _ = (x0.1⁻¹ * x.1) * f j := by rw [e1]; group
          rw [← map_mul, ← map_mul, c]
      let ψ : S → S → Cent (insert (emb α) ((fun j => emb (f j)) '' {j | j < i})) := fun x0 x =>
        if h : lam x = lam x0 then ⟨_, mem x0 x h⟩ else 0
      have bound := fib_bound lam ψ (fun x0 x y hx hy h => by
        simp only [ψ, dif_pos hx, dif_pos hy] at h
        have := emb_inj (congrArg Subtype.val h)
        exact Subtype.ext (mul_left_cancel this))
      refine bound.trans ?_
      have ij : Nat.card {j : Fin s // j < i} = (i : ℕ) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        have : Finset.univ.filter (fun j => j < i) = Finset.Iio i := by ext; simp
        rw [this, Fin.card_Iio]
      rw [Nat.card_fun, ij, cK, ce, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right pp.pos (Nat.add_le_add_left
        ((Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr eX) _)
    refine (seq_count s (F α) _ step).trans ?_
    rw [Finset.prod_pow_eq_pow_sum]
    refine Nat.pow_le_pow_right pp.pos ?_
    rw [Finset.sum_add_distrib]
    have h1 : ∑ i : Fin s, a * (i : ℕ) ≤ a * (s * s) := by
      refine (Finset.sum_le_sum (g := fun _ => a * s)
        fun i _ => Nat.mul_le_mul_left a i.isLt.le).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    have h2 : ∑ i : Fin s, X / 2 ^ (i : ℕ) ≤ 2 * X := by
      rw [Fin.sum_univ_eq_sum_range (fun i => X / 2 ^ i)]
      exact (Nat.geom_sum_le le_rfl X s).trans (by omega)
    have h3 : X ≤ d ^ 2 := Nat.div_le_self _ _
    have h4 : s * s ≤ (2 * Nat.log 2 d + 1) * (2 * Nat.log 2 d + 1) := Nat.mul_le_mul sL sL
    have h5 : s * s ≤ 13 * d := by nlinarith
    have h6 : a * (s * s) ≤ d * (13 * d) := Nat.mul_le_mul ad h5
    nlinarith
  have Gbound : ∀ α f, Nat.card (Gs α f) ≤ p ^ (442 * d ^ 2) := by
    intro α f
    by_cases ne : (Gs α f).Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp ne]
      simp
    obtain ⟨g₀, v₀⟩ := ne
    obtain ⟨sL, -, -⟩ := valid_size v₀ d hd d1
    let K := Algebra.adjoin (ZMod p) {emb α}
    let H := Subgroup.closure (insert α (Set.range f))
    let n := Nat.card H / Nat.card (Subgroup.zpowers α)
    let a := Module.finrank (ZMod p) K
    have v₀' := v₀
    obtain ⟨D, z, aD, apos, sn, nD, tn, Hc, -, cK, -, -, -, -, cz, zn⟩ := v₀'
    rw [hd] at aD
    change 0 < a at apos
    change a * D = d at aD
    change 2 ^ s ≤ n at sn
    change n ≤ D ^ 2 at nD
    change 2 ^ t ≤ a * n ^ s at tn
    change Nat.card H ≤ n * p ^ a at Hc
    change Nat.card K = p ^ a at cK
    change z * n ≤ a * D ^ 2 at zn
    obtain ⟨ad, Dd, n0, sl, ld, nlt, alt, la, lad, tb⟩ :=
      valid_numbers d a D n s t d1 apos aD sn nD tn
    let S := {x : M ≃ₗ[ZMod p] M | emb (x * α * x⁻¹) ∈ K ∧ ∀ i, x * f i * x⁻¹ ∈ H}
    have Sbound : Nat.card S ≤ p ^ (a + s * (Nat.log 2 n + 1 + a) + z) := by
      let lam : S → K × (Fin s → H) := fun x => (⟨_, x.2.1⟩, fun i => ⟨_, x.2.2 i⟩)
      have mem : ∀ x0 x : S, lam x = lam x0 → emb (x0.1⁻¹ * x.1) ∈
          Cent (insert (emb α) (Set.range fun j => emb (f j))) := by
        intro x0 x h T hT
        have conj : ∀ y : M ≃ₗ[ZMod p] M, x.1 * y * x.1⁻¹ = x0.1 * y * x0.1⁻¹ →
            y * (x0.1⁻¹ * x.1) = (x0.1⁻¹ * x.1) * y := by
          intro y e
          calc y * (x0.1⁻¹ * x.1) = x0.1⁻¹ * (x0.1 * y * x0.1⁻¹) * x.1 := by group
            _ = x0.1⁻¹ * (x.1 * y * x.1⁻¹) * x.1 := by rw [e]
            _ = (x0.1⁻¹ * x.1) * y := by group
        rcases hT with rfl | ⟨j, rfl⟩
        · have q := emb_inj (congrArg (fun z : K × (Fin s → H) => z.1.1) h)
          rw [← map_mul, ← map_mul, conj α q]
        · have q := congrArg (fun z : K × (Fin s → H) => (z.2 j).1) h
          dsimp only
          rw [← map_mul, ← map_mul, conj (f j) q]
      let ψ : S → S → Cent (insert (emb α) (Set.range fun j => emb (f j))) := fun x0 x =>
        if h : lam x = lam x0 then ⟨_, mem x0 x h⟩ else 0
      have bound := fib_bound lam ψ (fun x0 x y hx hy h => by
        simp only [ψ, dif_pos hx, dif_pos hy] at h
        have := emb_inj (congrArg Subtype.val h)
        exact Subtype.ext (mul_left_cancel this))
      refine bound.trans ?_
      rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, cK, cz]
      have Hp : Nat.card H ≤ p ^ (Nat.log 2 n + 1 + a) := by
        refine Hc.trans ?_
        rw [pow_add]
        exact Nat.mul_le_mul_right _ (nlt.le.trans (prime_le_pow _))
      rw [pow_add, pow_add, mul_comm s, pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Hp s))
    have sub : Gs α f ⊆ {g | ∀ j, g j ∈ S} := by
      intro g v j
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, c4, -⟩ := v
      exact c4 j
    have h1 : Nat.card (Gs α f) ≤ Nat.card S ^ t :=
      (Nat.card_mono (Set.toFinite _) sub).trans_eq (tuples_in t S)
    refine h1.trans ((Nat.pow_le_pow_left Sbound t).trans ?_)
    rw [← pow_mul]
    refine Nat.pow_le_pow_right pp.pos ?_
    have zX : z ≤ a * D ^ 2 := (Nat.le_mul_of_pos_right z n0).trans zn
    have aX : a * (a * D ^ 2) = d ^ 2 := by rw [← aD]; ring
    have Xd : a * D ^ 2 ≤ d ^ 2 := (Nat.le_mul_of_pos_left _ apos).trans_eq aX
    have tz : z * t ≤ 4 * d ^ 2 := by
      have l1 : (Nat.log 2 a + 1) * z ≤ d ^ 2 :=
        (Nat.mul_le_mul la zX).trans_eq aX
      have ln : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 n0.ne'
      have l2 : (Nat.log 2 n + 1) * Nat.log 2 n ≤ 3 * n := by
        have q1 := sq_le (Nat.log 2 n)
        have q2 : Nat.log 2 n < 2 ^ Nat.log 2 n := Nat.lt_two_pow_self
        nlinarith
      have l3 : (Nat.log 2 n + 1) * s ≤ 3 * n := (Nat.mul_le_mul_left _ sl).trans l2
      have l4 : z * ((Nat.log 2 n + 1) * s) ≤ 3 * d ^ 2 := by
        refine (Nat.mul_le_mul_left z l3).trans ?_
        have : z * (3 * n) = 3 * (z * n) := by ring
        rw [this]
        exact Nat.mul_le_mul_left 3 (zn.trans Xd)
      have := Nat.mul_le_mul_left z tb
      nlinarith
    have tL : t ≤ 4 * Nat.log 2 d ^ 2 + 7 * Nat.log 2 d + 3 := (valid_size v₀ d hd d1).2.1
    have base : a + s * (Nat.log 2 n + 1 + a) ≤ d * (10 * Nat.log 2 d + 6) := by
      have q : Nat.log 2 n + 1 + a ≤ 5 * d := by omega
      have := Nat.mul_le_mul sL q
      nlinarith
    have main : (a + s * (Nat.log 2 n + 1 + a)) * t ≤ 438 * d ^ 2 := by
      refine (Nat.mul_le_mul base tL).trans ?_
      have e : (10 * Nat.log 2 d + 6) * (4 * Nat.log 2 d ^ 2 + 7 * Nat.log 2 d + 3) ≤ 438 * d := by
        nlinarith
      calc d * (10 * Nat.log 2 d + 6) * (4 * Nat.log 2 d ^ 2 + 7 * Nat.log 2 d + 3)
          = d * ((10 * Nat.log 2 d + 6) * (4 * Nat.log 2 d ^ 2 + 7 * Nat.log 2 d + 3)) := by ring
        _ ≤ d * (438 * d) := Nat.mul_le_mul_left d e
        _ = 438 * d ^ 2 := by ring
    calc (a + s * (Nat.log 2 n + 1 + a) + z) * t
        = (a + s * (Nat.log 2 n + 1 + a)) * t + z * t := by ring
      _ ≤ 438 * d ^ 2 + 4 * d ^ 2 := Nat.add_le_add main tz
      _ = 442 * d ^ 2 := by ring
  let V := {x : (M ≃ₗ[ZMod p] M) × (Fin s → (M ≃ₗ[ZMod p] M)) × (Fin t → (M ≃ₗ[ZMod p] M)) |
    Valid x.1 x.2.1 x.2.2}
  have step1 : Nat.card V ≤ Nat.card (M ≃ₗ[ZMod p] M) * (p ^ (15 * d ^ 2) * p ^ (442 * d ^ 2)) := by
    let P : (M ≃ₗ[ZMod p] M) →
        Set ((M ≃ₗ[ZMod p] M) × (Fin s → (M ≃ₗ[ZMod p] M)) × (Fin t → (M ≃ₗ[ZMod p] M))) :=
      fun α => {x | x ∈ V ∧ x.1 = α}
    refine cover_bound V P _ (fun x hx => ⟨x.1, hx, rfl⟩) fun α => ?_
    let Q : F α → Set ((M ≃ₗ[ZMod p] M) × (Fin s → (M ≃ₗ[ZMod p] M)) ×
        (Fin t → (M ≃ₗ[ZMod p] M))) := fun f => {x | x ∈ V ∧ x.1 = α ∧ x.2.1 = f.1}
    refine (cover_bound (P α) Q (p ^ (442 * d ^ 2)) ?_ ?_).trans (Nat.mul_le_mul_right _ (Fbound α))
    · rintro ⟨β, f, g⟩ ⟨v, rfl⟩
      exact ⟨⟨f, g, v⟩, v, rfl, rfl⟩
    · intro f
      refine le_trans ?_ (Gbound α f.1)
      have mem : ∀ x : Q f, x.1.2.2 ∈ Gs α f.1 := by
        rintro ⟨⟨β, f', g⟩, v, h1, h2⟩
        change β = α at h1
        change f' = f.1 at h2
        subst h1 h2
        exact v
      refine Nat.card_le_card_of_injective (fun x => ⟨x.1.2.2, mem x⟩) ?_
      intro x y h
      have h3 : x.1.2.2 = y.1.2.2 := congrArg Subtype.val h
      apply Subtype.ext
      exact Prod.ext (x.2.2.1.trans y.2.2.1.symm)
        (Prod.ext (x.2.2.2.trans y.2.2.2.symm) h3)
  refine step1.trans ?_
  have h := card_GL_le (p := p) (M := M)
  rw [hd] at h
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right pp.pos (by omega)

theorem primitive_count (m d : ℕ) (hd : Module.finrank (ZMod p) M = d) (d1 : 1 ≤ d) :
    Nat.card {u : Fin m → (M ≃ₗ[ZMod p] M) | Good u ∧
      ∀ k, 2 ≤ k → ¬ Imp (Subgroup.closure (Set.range u)) k} ≤ p ^ (481 * d ^ 2 + 22 * d * m) := by
  classical
  have pp : p.Prime := Fact.out
  obtain ⟨L1, L2, L3⟩ := log_bounds d d1
  have : Nontrivial M := Module.nontrivial_of_finrank_pos (R := ZMod p) (by omega)
  let S0 := 2 * Nat.log 2 d + 2
  let T0 := 4 * Nat.log 2 d ^ 2 + 7 * Nat.log 2 d + 4
  let P : Fin S0 × Fin T0 → Set (Fin m → (M ≃ₗ[ZMod p] M)) := fun i =>
    {u | ∃ x : (M ≃ₗ[ZMod p] M) × (Fin i.1.val → (M ≃ₗ[ZMod p] M)) ×
        (Fin i.2.val → (M ≃ₗ[ZMod p] M)), Valid x.1 x.2.1 x.2.2 ∧
      ∀ j, u j ∈ Subgroup.closure (insert x.1 (Set.range x.2.1) ∪ Set.range x.2.2)}
  have size : ∀ i, Nat.card (P i) ≤ p ^ (458 * d ^ 2) * p ^ (22 * d * m) := by
    intro i
    let V := {x : (M ≃ₗ[ZMod p] M) × (Fin i.1.val → (M ≃ₗ[ZMod p] M)) ×
      (Fin i.2.val → (M ≃ₗ[ZMod p] M)) | Valid x.1 x.2.1 x.2.2}
    let Q : V → Set (Fin m → (M ≃ₗ[ZMod p] M)) := fun x =>
      {u | ∀ j, u j ∈ (Subgroup.closure
        (insert x.1.1 (Set.range x.1.2.1) ∪ Set.range x.1.2.2) : Set (M ≃ₗ[ZMod p] M))}
    refine (cover_bound (P i) Q (p ^ (22 * d * m)) ?_ ?_).trans
      (Nat.mul_le_mul_right _ (valid_count _ _ d hd d1))
    · rintro u ⟨x, v, h⟩
      exact ⟨⟨x, v⟩, h⟩
    · intro x
      refine (tuples_in m _).trans_le ?_
      rw [pow_mul]
      exact Nat.pow_le_pow_left (valid_size x.2 d hd d1).2.2 m
  have h := cover_bound {u : Fin m → (M ≃ₗ[ZMod p] M) | Good u ∧
      ∀ k, 2 ≤ k → ¬ Imp (Subgroup.closure (Set.range u)) k} P _ (by
    rintro u ⟨⟨sol, irr⟩, prim⟩
    obtain ⟨s, t, α, f, g, eq, v⟩ := primitive_structure _ sol irr prim
    obtain ⟨sL, tL, -⟩ := valid_size v d hd d1
    refine ⟨(⟨s, by omega⟩, ⟨t, by omega⟩), (α, f, g), v, fun j => ?_⟩
    change u j ∈ Subgroup.closure (insert α (Set.range f) ∪ Set.range g)
    rw [← eq]
    exact Subgroup.subset_closure ⟨j, rfl⟩) size
  refine h.trans ?_
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin]
  have hS : S0 ≤ p ^ S0 := (Nat.lt_two_pow_self).le.trans (prime_le_pow _)
  have hT : T0 ≤ p ^ T0 := (Nat.lt_two_pow_self).le.trans (prime_le_pow _)
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul hS hT)).trans ?_
  rw [← pow_add, ← pow_add, ← pow_add]
  refine Nat.pow_le_pow_right pp.pos ?_
  have q : S0 + T0 ≤ 23 * d ^ 2 := by
    have : d ≤ d ^ 2 := Nat.le_self_pow (by omega) d
    simp only [S0, T0]
    omega
  omega

/- ### Permutation groups -/

theorem perm_count (m k : ℕ) (hk : 2 ≤ k) :
    Nat.card {σ : Fin m → Equiv.Perm (Fin k) |
      Group.IsSolvable (Subgroup.closure (Set.range σ)) ∧
      MulAction.IsPreprimitive (Subgroup.closure (Set.range σ)) (Fin k)} ≤
    k.factorial ^ Nat.log 2 k * (k ^ (Nat.log 2 k + 1)) ^ m := by
  classical
  let l := Nat.log 2 k
  let x0 : Fin k := ⟨0, by omega⟩
  let W := {w : Fin l → Equiv.Perm (Fin k) |
    Nat.card (Subgroup.closure (Set.range w)) = k ∧
    ∀ y, ∃ n ∈ Subgroup.closure (Set.range w), n x0 = y}
  let Nz : (Fin l → Equiv.Perm (Fin k)) → Set (Equiv.Perm (Fin k)) := fun w =>
    {τ | ∀ i, τ * w i * τ⁻¹ ∈ Subgroup.closure (Set.range w)}
  have Nzb : ∀ w ∈ W, Nat.card (Nz w) ≤ k ^ (l + 1) := by
    rintro w ⟨wc, wt⟩
    let enc : Nz w → Fin k × (Fin l → Subgroup.closure (Set.range w)) := fun τ =>
      (τ.1 x0, fun i => ⟨_, τ.2 i⟩)
    have inj : Function.Injective enc := by
      intro τ τ' h
      have h1 : τ.1 x0 = τ'.1 x0 := congrArg Prod.fst h
      have h2 : ∀ i, τ.1 * w i * τ.1⁻¹ = τ'.1 * w i * τ'.1⁻¹ := fun i =>
        congrArg (fun z : Fin k × (Fin l → Subgroup.closure (Set.range w)) => (z.2 i).1) h
      have conj : ∀ n ∈ Subgroup.closure (Set.range w),
          (MulAut.conj τ.1).toMonoidHom n = (MulAut.conj τ'.1).toMonoidHom n := by
        intro n hn
        refine MonoidHom.eqOn_closure (s := Set.range w) ?_ hn
        rintro _ ⟨i, rfl⟩
        exact h2 i
      apply Subtype.ext
      apply Equiv.ext
      intro y
      obtain ⟨n, hn, rfl⟩ := wt y
      have e : τ.1 * n * τ.1⁻¹ = τ'.1 * n * τ'.1⁻¹ := conj n hn
      have a1 : τ.1 (n x0) = (τ.1 * n * τ.1⁻¹) (τ.1 x0) := by
        simp [Equiv.Perm.mul_apply]
      have a2 : τ'.1 (n x0) = (τ'.1 * n * τ'.1⁻¹) (τ'.1 x0) := by
        simp [Equiv.Perm.mul_apply]
      rw [a1, a2, e, h1]
    refine (Nat.card_le_card_of_injective enc inj).trans_eq ?_
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_fin, wc, pow_succ']
  have cover : ∀ σ ∈ {σ : Fin m → Equiv.Perm (Fin k) |
      Group.IsSolvable (Subgroup.closure (Set.range σ)) ∧
      MulAction.IsPreprimitive (Subgroup.closure (Set.range σ)) (Fin k)},
      ∃ w : W, σ ∈ {σ : Fin m → Equiv.Perm (Fin k) | ∀ j, σ j ∈ Nz w.1} := by
    rintro σ ⟨sol, prim⟩
    let P := Subgroup.closure (Set.range σ)
    have trans : MulAction.IsPretransitive P (Fin k) := inferInstance
    have Pne : (⊤ : Subgroup P) ≠ ⊥ := by
      intro h
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq P x0 (⟨1, by omega⟩ : Fin k)
      have : g = 1 := Subgroup.mem_bot.mp (h ▸ Subgroup.mem_top g)
      rw [this, one_smul] at hg
      exact absurd (congrArg Fin.val hg) (by simp [x0])
    have ex : ∃ n, derivedSeries P n = ⊥ := sol.solvable
    have pos : Nat.find ex ≠ 0 := fun h => by
      have := Nat.find_spec ex
      rw [h, derivedSeries_zero] at this
      exact Pne this
    obtain ⟨r, hr⟩ : ∃ r, Nat.find ex = r + 1 := ⟨Nat.find ex - 1, by omega⟩
    let N := derivedSeries P r
    have Nne : N ≠ ⊥ := Nat.find_min ex (by omega)
    have Nab : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a := by
      intro a ha b hb
      have h : ⁅a, b⁆ ∈ derivedSeries P (r + 1) := by
        rw [derivedSeries_succ]
        exact Subgroup.commutator_mem_commutator ha hb
      rw [← hr, Nat.find_spec ex, Subgroup.mem_bot] at h
      exact commutatorElement_eq_one_iff_mul_comm.mp h
    have Nnormal : N.Normal := derivedSeries_normal P r
    have faithful : ∀ g : P, (∀ y : Fin k, g • y = y) → g = 1 := by
      intro g h
      apply Subtype.ext
      exact Equiv.ext h
    have Ntrans : MulAction.IsPretransitive N (Fin k) := by
      have := prim
      apply (MulAction.IsPreprimitive.isQuasiPreprimitive
        (M := P) (α := Fin k)).isPretransitive_of_normal
      intro h
      apply Nne
      rw [Subgroup.eq_bot_iff_forall]
      intro g hg
      refine faithful g fun y => ?_
      have : y ∈ MulAction.fixedPoints N (Fin k) := h ▸ Set.mem_univ y
      exact this ⟨g, hg⟩
    have free : ∀ g ∈ N, g • x0 = x0 → g = 1 := by
      intro g hg h
      refine faithful g fun y => ?_
      obtain ⟨n, hn⟩ := MulAction.exists_smul_eq N x0 y
      have hn' : n.1 • x0 = y := hn
      rw [← hn', ← mul_smul, Nab g hg n.1 n.2, mul_smul, h]
    have Nc : Nat.card N = k := by
      have bij : Function.Bijective (fun n : N => n.1 • x0) := by
        constructor
        · intro a b h
          have : (b.1⁻¹ * a.1) • x0 = x0 := by
            have h' : a.1 • x0 = b.1 • x0 := h
            rw [mul_smul, h', inv_smul_smul]
          have := free _ (mul_mem (inv_mem b.2) a.2) this
          exact Subtype.ext (inv_mul_eq_one.mp this).symm
        · intro y
          exact MulAction.exists_smul_eq N x0 y
      rw [Nat.card_eq_of_bijective _ bij, Nat.card_fin]
    let N' := N.map P.subtype
    have N'c : Nat.card N' = k :=
      (Nat.card_congr (N.equivMapOfInjective P.subtype P.subtype_injective).toEquiv).symm.trans Nc
    obtain ⟨s, v, -, gen, -, tot⟩ := gen_chain N' ⊥ bot_le
    rw [bot_sup_eq] at gen
    rw [Subgroup.card_bot, mul_one, N'c] at tot
    have sl : s ≤ l := Nat.le_log_of_pow_le (by omega) tot
    let w : Fin l → Equiv.Perm (Fin k) := fun i => if h : i.val < s then v ⟨i.val, h⟩ else 1
    have wgen : Subgroup.closure (Set.range w) = N' := by
      rw [← gen]
      apply le_antisymm
      · rw [Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        simp only [w]
        split
        · exact Subgroup.subset_closure ⟨_, rfl⟩
        · exact one_mem _
      · rw [Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        refine Subgroup.subset_closure ⟨⟨i.val, lt_of_lt_of_le i.isLt sl⟩, ?_⟩
        simp [w, i.isLt]
    have wW : w ∈ W := by
      refine ⟨by rw [wgen, N'c], fun y => ?_⟩
      obtain ⟨n, hn⟩ := MulAction.exists_smul_eq N x0 y
      refine ⟨n.1.1, ?_, hn⟩
      rw [wgen]
      exact ⟨n.1, n.2, rfl⟩
    refine ⟨⟨w, wW⟩, fun j i => ?_⟩
    change σ j * w i * (σ j)⁻¹ ∈ Subgroup.closure (Set.range w)
    have wi : w i ∈ N' := wgen ▸ Subgroup.subset_closure ⟨i, rfl⟩
    rw [wgen]
    obtain ⟨n, hn, e⟩ := wi
    let sj : P := ⟨σ j, Subgroup.subset_closure ⟨j, rfl⟩⟩
    refine ⟨sj * n * sj⁻¹, Nnormal.conj_mem n hn sj, ?_⟩
    rw [← e]
    rfl
  have h := cover_bound _ (fun w : W => {σ : Fin m → Equiv.Perm (Fin k) | ∀ j, σ j ∈ Nz w.1})
    ((k ^ (l + 1)) ^ m) cover (fun w => (tuples_in m _).trans_le
      (Nat.pow_le_pow_left (Nzb w.1 w.2) m))
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  refine (Finite.card_subtype_le _).trans_eq ?_
  rw [Nat.card_fun, Nat.card_fin, Nat.card_perm, Nat.card_fin]

theorem perm_count_pow (m k : ℕ) (hk : 2 ≤ k) :
    Nat.card {σ : Fin m → Equiv.Perm (Fin k) |
      Group.IsSolvable (Subgroup.closure (Set.range σ)) ∧
      MulAction.IsPreprimitive (Subgroup.closure (Set.range σ)) (Fin k)} ≤
    p ^ (3 * k ^ 2 + 5 * k * m) := by
  have pp : p.Prime := Fact.out
  refine (perm_count m k hk).trans ?_
  have l1 : Nat.log 2 k ≤ k := Nat.log_le_self 2 k
  have l2 : Nat.log 2 k ^ 2 ≤ 2 * k :=
    (sq_le _).trans (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega)))
  have klt : k ≤ p ^ (Nat.log 2 k + 1) :=
    (Nat.lt_pow_succ_log_self (by omega) k).le.trans (prime_le_pow _)
  have fac : k.factorial ≤ p ^ ((Nat.log 2 k + 1) * k) := by
    refine (Nat.factorial_le_pow k).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left klt k
  rw [pow_add p]
  refine Nat.mul_le_mul ?_ ?_
  · refine (Nat.pow_le_pow_left fac _).trans ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right pp.pos ?_
    have q : (Nat.log 2 k + 1) * Nat.log 2 k ≤ 3 * k := by nlinarith
    calc (Nat.log 2 k + 1) * k * Nat.log 2 k = ((Nat.log 2 k + 1) * Nat.log 2 k) * k := by ring
      _ ≤ 3 * k * k := Nat.mul_le_mul_right _ q
      _ = 3 * k ^ 2 := by ring
  · rw [pow_mul p (5 * k)]
    refine Nat.pow_le_pow_left ?_ m
    refine (Nat.pow_le_pow_left klt _).trans ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right pp.pos ?_
    nlinarith

/- ### The imprimitive case -/

set_option maxHeartbeats 1000000 in
theorem imprimitive_encode (m k d : ℕ) (hd : Module.finrank (ZMod p) M = d) (hk : 2 ≤ k)
    (u : Fin m → (M ≃ₗ[ZMod p] M)) (good : Good u)
    (imp : Imp (Subgroup.closure (Set.range u)) k)
    (minimal : ∀ k', 2 ≤ k' → k' < k → ¬ Imp (Subgroup.closure (Set.range u)) k') :
    ∃ d' : ℕ, k * d' = d ∧ 1 ≤ d' ∧
      ∃ (Θ : (Fin k → (Fin d' → ZMod p)) ≃ₗ[ZMod p] M) (σ : Fin m → Equiv.Perm (Fin k))
        (h : Fin m → Fin k → ((Fin d' → ZMod p) ≃ₗ[ZMod p] (Fin d' → ZMod p))),
        (Group.IsSolvable (Subgroup.closure (Set.range σ)) ∧
          MulAction.IsPreprimitive (Subgroup.closure (Set.range σ)) (Fin k)) ∧
        Good (fun i : Fin (m * k) => h (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) ∧
        ∀ j x, u j (Θ x) = Θ (fun i => h j ((σ j).symm i) (x ((σ j).symm i))) := by
  classical
  obtain ⟨sol, irr⟩ := good
  let G := Subgroup.closure (Set.range u)
  obtain ⟨V, Vne, Vint, Vperm⟩ := imp
  have Vind : iSupIndep V := Vint.submodule_iSupIndep
  have Vtop : iSup V = ⊤ := Vint.submodule_iSup_eq_top
  have Vinj : Function.Injective V := by
    intro i j h
    by_contra ne
    have := Vind.pairwiseDisjoint ne
    rw [Function.onFun, h, disjoint_self] at this
    exact Vne j this
  choose ρf hρ using fun g : G => Vperm g.1 g.2
  have uniq : ∀ (g : G) (i i' : Fin k), (V i).map g.1.toLinearMap = V i' → ρf g i = i' :=
    fun g i i' h => Vinj ((hρ g i).symm.trans h)
  let ρ : G →* Equiv.Perm (Fin k) :=
    { toFun := ρf
      map_one' := Equiv.ext fun i => uniq 1 i i (by
        change (V i).map LinearMap.id = V i
        exact Submodule.map_id _)
      map_mul' := fun g g' => Equiv.ext fun i => uniq (g * g') i _ (by
        change (V i).map (g.1.toLinearMap.comp g'.1.toLinearMap) = V (ρf g (ρf g' i))
        rw [Submodule.map_comp, hρ, hρ]) }
  have mapV : ∀ (g : G) (i : Fin k), (V i).map g.1.toLinearMap = V (ρ g i) := hρ
  have memV : ∀ (g : G) (i : Fin k), ∀ v ∈ V i, g.1 v ∈ V (ρ g i) := fun g i v hv =>
    mapV g i ▸ Submodule.mem_map_of_mem hv
  let i0 : Fin k := ⟨0, by omega⟩
  have transitive : ∀ i j : Fin k, ∃ g : G, ρ g i = j := by
    intro i j
    let O : Set (Fin k) := {j | ∃ g : G, ρ g i = j}
    by_contra out
    have outO : j ∉ O := out
    let Y := ⨆ o ∈ O, V o
    have inv : ∀ g ∈ G, ∀ y ∈ Y, g y ∈ Y := by
      intro g hg y hy
      have le : Y.map g.toLinearMap ≤ Y := by
        simp only [Y, Submodule.map_iSup]
        refine iSup₂_le fun o ho => ?_
        rw [mapV ⟨g, hg⟩ o]
        obtain ⟨g', hg'⟩ := ho
        exact le_iSup₂ (f := fun o (_ : o ∈ O) => V o) (ρ ⟨g, hg⟩ o)
          ⟨⟨g, hg⟩ * g', by rw [map_mul, Equiv.Perm.mul_apply, hg']⟩
      exact le (Submodule.mem_map_of_mem hy)
    have iO : i ∈ O := ⟨1, by rw [map_one]; rfl⟩
    have Yne : Y ≠ ⊥ := fun h => Vne i (le_bot_iff.mp
      (h ▸ le_iSup₂ (f := fun o (_ : o ∈ O) => V o) i iO))
    have Ytop : Y = ⊤ := (irr Y inv).resolve_left Yne
    have dis : Disjoint (V j) Y := Vind.disjoint_biSup outO
    rw [Ytop, disjoint_top] at dis
    exact Vne j dis
  -- dimensions
  let d' := Module.finrank (ZMod p) (V i0)
  have dims : ∀ i, Module.finrank (ZMod p) (V i) = d' := by
    intro i
    obtain ⟨g, hg⟩ := transitive i0 i
    rw [← hg, ← mapV g i0]
    exact LinearEquiv.finrank_map_eq g.1 (V i0)
  have d'1 : 1 ≤ d' := Submodule.one_le_finrank_iff.mpr (Vne i0)
  have kd : k * d' = d := by
    have e := (LinearEquiv.ofBijective (DirectSum.coeLinearMap V) Vint).finrank_eq
    rw [Module.finrank_directSum] at e
    simp only [dims, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at e
    rw [e, hd]
  -- transversal and coordinates
  have trv : ∀ i : Fin k, ∃ g : G, ρ g i0 = i ∧ (i = i0 → g = 1) := by
    intro i
    by_cases h : i = i0
    · exact ⟨1, by rw [map_one, h]; rfl, fun _ => rfl⟩
    · obtain ⟨g, hg⟩ := transitive i0 i
      exact ⟨g, hg, fun h' => absurd h' h⟩
  choose τ τρ τ1 using trv
  let U := Fin d' → ZMod p
  obtain ⟨e⟩ : Nonempty (U ≃ₗ[ZMod p] V i0) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by
      change Module.finrank (ZMod p) (Fin d' → ZMod p) = d'
      rw [Module.finrank_fin_fun])
  let θ : Fin k → (U →ₗ[ZMod p] M) := fun i =>
    (τ i).1.toLinearMap ∘ₗ (V i0).subtype ∘ₗ e.toLinearMap
  have θmem : ∀ i x, θ i x ∈ V i := by
    intro i x
    have := memV (τ i) i0 _ (e x).2
    rwa [τρ] at this
  have θinj : ∀ i, Function.Injective (θ i) := fun i x y h =>
    e.injective (Subtype.ext ((τ i).1.injective h))
  let Θl : (Fin k → U) →ₗ[ZMod p] M := ∑ i, θ i ∘ₗ LinearMap.proj i
  have Θap : ∀ x, Θl x = ∑ i, θ i (x i) := by
    intro x
    simp [Θl, LinearMap.sum_apply]
  have Θinj : Function.Injective Θl := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, Θap] at hx
    funext i
    have h1 : θ i (x i) ∈ ⨆ j ∈ {j | j ≠ i}, V j := by
      have : θ i (x i) = -∑ j ∈ Finset.univ.erase i, θ j (x j) := by
        rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ (fun j => θ j (x j))
          (Finset.mem_univ i)]
        exact hx
      rw [this]
      refine neg_mem (sum_mem fun j hj => ?_)
      exact le_iSup₂ (f := fun j (_ : j ∈ {j | j ≠ i}) => V j) j (Finset.ne_of_mem_erase hj)
        (θmem j _)
    have dis : Disjoint (V i) (⨆ j ∈ {j | j ≠ i}, V j) := Vind.disjoint_biSup (by simp)
    have z := Submodule.disjoint_def.mp dis _ (θmem i (x i)) h1
    exact θinj i (z.trans (map_zero _).symm)
  have dimdom : Module.finrank (ZMod p) (Fin k → U) = Module.finrank (ZMod p) M := by
    rw [Module.finrank_pi_fintype]
    simp only [U, Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    rw [kd, hd]
  let Θ : (Fin k → U) ≃ₗ[ZMod p] M := LinearEquiv.ofBijective Θl
    ⟨Θinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimdom).mp Θinj⟩
  -- the cocycle
  let sc : G → Fin k → G := fun g i => (τ (ρ g i))⁻¹ * g * τ i
  have fix : ∀ g i, ρ (sc g i) i0 = i0 := by
    intro g i
    simp only [sc, map_mul, map_inv, Equiv.Perm.mul_apply, τρ]
    rw [Equiv.Perm.inv_eq_iff_eq, τρ]
  let Stab : Subgroup G := (MulAction.stabilizer (Equiv.Perm (Fin k)) i0).comap ρ
  have scS : ∀ g i, sc g i ∈ Stab := fix
  have pres : ∀ g : Stab, (V i0).map g.1.1.toLinearMap = V i0 := by
    intro g
    rw [mapV g.1 i0]
    exact congrArg V g.2
  obtain ⟨ψ, hh, rel, cocycle, hh1, hψ, hmem⟩ : ∃ (ψ : Stab →* (U ≃ₗ[ZMod p] U))
      (hh : G → Fin k → (U ≃ₗ[ZMod p] U)),
      (∀ (g : G) (i : Fin k) (x : U), g.1 (θ i x) = θ (ρ g i) (hh g i x)) ∧
      (∀ g g' i, hh (g * g') i = hh g (ρ g' i) * hh g' i) ∧ (∀ i, hh 1 i = 1) ∧
      (∀ g : Stab, hh g.1 i0 = ψ g) ∧ (∀ g i, hh g i ∈ ψ.range) := by
    let res : Stab → (V i0 ≃ₗ[ZMod p] V i0) := fun g => g.1.1.ofSubmodules (V i0) (V i0) (pres g)
    let ψ : Stab →* (U ≃ₗ[ZMod p] U) :=
      { toFun := fun g => (e.trans (res g)).trans e.symm
        map_one' := by
          apply LinearEquiv.ext
          intro x
          change e.symm (res 1 (e x)) = x
          have : res 1 (e x) = e x := Subtype.ext rfl
          rw [this, e.symm_apply_apply]
        map_mul' := fun g g' => by
          apply LinearEquiv.ext
          intro x
          change e.symm (res (g * g') (e x)) = e.symm (res g (e (e.symm (res g' (e x)))))
          rw [e.apply_symm_apply]
          exact congrArg e.symm (Subtype.ext rfl) }
    have ψval : ∀ (g : Stab) (x : U), (e (ψ g x)).1 = g.1.1 (e x).1 := by
      intro g x
      change (e (e.symm (res g (e x)))).1 = _
      rw [e.apply_symm_apply]
      rfl
    let hh : G → Fin k → (U ≃ₗ[ZMod p] U) := fun g i => ψ ⟨sc g i, scS g i⟩
    have rel : ∀ (g : G) (i : Fin k) (x : U), g.1 (θ i x) = θ (ρ g i) (hh g i x) := by
      intro g i x
      change g.1 ((τ i).1 (e x).1) = (τ (ρ g i)).1 (e (ψ ⟨sc g i, scS g i⟩ x)).1
      rw [ψval]
      change g.1 ((τ i).1 (e x).1) =
        (τ (ρ g i)).1 ((τ (ρ g i)).1.symm (g.1 ((τ i).1 (e x).1)))
      rw [LinearEquiv.apply_symm_apply]
    have cocycle : ∀ g g' i, hh (g * g') i = hh g (ρ g' i) * hh g' i := by
      intro g g' i
      change ψ ⟨sc (g * g') i, _⟩ = ψ ⟨sc g (ρ g' i), _⟩ * ψ ⟨sc g' i, _⟩
      rw [← map_mul]
      apply congrArg
      apply Subtype.ext
      change sc (g * g') i = sc g (ρ g' i) * sc g' i
      simp only [sc, map_mul, Equiv.Perm.mul_apply]
      group
    have hh1 : ∀ i, hh 1 i = 1 := by
      intro i
      change ψ ⟨sc 1 i, _⟩ = 1
      rw [← map_one ψ]
      apply congrArg
      apply Subtype.ext
      change sc 1 i = 1
      simp only [sc, map_one, Equiv.Perm.one_apply, mul_one, inv_mul_cancel]
    refine ⟨ψ, hh, rel, cocycle, hh1, fun g => ?_, fun g i => ⟨⟨sc g i, scS g i⟩, rfl⟩⟩
    have g0 : ρ g.1 i0 = i0 := g.2
    have q : sc g.1 i0 = g.1 := by
      simp only [sc, g0, τ1 i0 rfl, inv_one, one_mul, mul_one]
    have q' : (⟨sc g.1 i0, scS g.1 i0⟩ : Stab) = g := Subtype.ext q
    exact congrArg (fun z : Stab => ψ z) q'
  let uG : Fin m → G := fun j => ⟨u j, Subgroup.subset_closure ⟨j, rfl⟩⟩
  let h : Fin m → Fin k → (U ≃ₗ[ZMod p] U) := fun j i => hh (uG j) i
  let fam : Fin (m * k) → (U ≃ₗ[ZMod p] U) := fun i =>
    h (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  let H0 := Subgroup.closure (Set.range fam)
  have allH : ∀ g : G, ∀ i, hh g i ∈ H0 := by
    have : ∀ x ∈ G, ∀ (hx : x ∈ G), ∀ i, hh ⟨x, hx⟩ i ∈ H0 := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        intro _ i
        exact Subgroup.subset_closure ⟨finProdFinEquiv (j, i), by
          simp only [fam, h, Equiv.symm_apply_apply]
          rfl⟩
      | one =>
        intro hx i
        change hh 1 i ∈ H0
        rw [hh1]
        exact one_mem _
      | mul x y hx hy ihx ihy =>
        intro _ i
        change hh (⟨x, hx⟩ * ⟨y, hy⟩) i ∈ H0
        rw [cocycle]
        exact mul_mem (ihx hx _) (ihy hy _)
      | inv x hx ih =>
        intro _ i
        change hh (⟨x, hx⟩ : G)⁻¹ i ∈ H0
        have c := cocycle ⟨x, hx⟩ (⟨x, hx⟩ : G)⁻¹ i
        rw [mul_inv_cancel, hh1] at c
        rw [eq_inv_of_mul_eq_one_right c.symm]
        exact inv_mem (ih hx _)
    exact fun g i => this g.1 g.2 g.2 i
  have range : H0 = ψ.range := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact hmem _ _
    · rintro _ ⟨g, rfl⟩
      rw [← hψ g]
      exact allH g.1 i0
  have Hsol : Group.IsSolvable H0 := by
    rw [range]
    have : Group.IsSolvable G := sol
    exact solvable_of_surjective ψ.rangeRestrict_surjective
  have Hirr : Irr H0 := by
    intro W inv
    by_cases W0 : W = ⊥
    · exact Or.inl W0
    right
    let Y := ⨆ i, W.map (θ i)
    have Yinv : ∀ g ∈ G, ∀ y ∈ Y, g y ∈ Y := by
      intro g hg y hy
      have le : Y.map g.toLinearMap ≤ Y := by
        simp only [Y, Submodule.map_iSup]
        refine iSup_le fun i => ?_
        rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        refine Submodule.mem_iSup_of_mem (ρ ⟨g, hg⟩ i) ⟨hh ⟨g, hg⟩ i w,
          inv _ (allH _ i) w hw, (rel ⟨g, hg⟩ i w).symm⟩
      exact le (Submodule.mem_map_of_mem hy)
    have Yne : Y ≠ ⊥ := by
      intro h0
      apply W0
      rw [Submodule.eq_bot_iff]
      intro w hw
      have : θ i0 w ∈ Y := Submodule.mem_iSup_of_mem i0 ⟨w, hw, rfl⟩
      rw [h0, Submodule.mem_bot] at this
      exact θinj i0 (this.trans (map_zero _).symm)
    have Ytop : Y = ⊤ := (irr Y Yinv).resolve_left Yne
    have le : Y ≤ (Submodule.pi Set.univ fun _ : Fin k => W).map Θ.toLinearMap := by
      refine iSup_le fun i => ?_
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨Pi.single i w, fun j _ => ?_, ?_⟩
      · by_cases ji : j = i
        · subst ji; simpa using hw
        · simp [ji]
      · change Θl (Pi.single i w) = θ i w
        rw [Θap, Finset.sum_eq_single i]
        · rw [Pi.single_eq_same]
        · intro j _ ji
          rw [Pi.single_eq_of_ne ji, map_zero]
        · exact fun c => absurd (Finset.mem_univ i) c
    rw [eq_top_iff]
    intro w _
    have : Θ (Pi.single i0 w) ∈ (Submodule.pi Set.univ fun _ : Fin k => W).map Θ.toLinearMap :=
      le (Ytop ▸ Submodule.mem_top)
    obtain ⟨y, hy, ey⟩ := this
    have : y = Pi.single i0 w := Θ.injective ey
    have := hy i0 (Set.mem_univ _)
    rw [‹y = Pi.single i0 w›, Pi.single_eq_same] at this
    exact this
  -- the permutation group
  let σ : Fin m → Equiv.Perm (Fin k) := fun j => ρ (uG j)
  have Pimg : Subgroup.closure (Set.range σ) = ρ.range := by
    have top : Subgroup.closure (Set.range uG) = ⊤ := by
      apply Subgroup.map_injective G.subtype_injective
      rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map, Subgroup.range_subtype, ← Set.range_comp]
      rfl
    rw [MonoidHom.range_eq_map, ← top, MonoidHom.map_closure, ← Set.range_comp]
    rfl
  have Psol : Group.IsSolvable (Subgroup.closure (Set.range σ)) := by
    rw [Pimg]
    have : Group.IsSolvable G := sol
    exact solvable_of_surjective ρ.rangeRestrict_surjective
  have lift : ∀ q : Subgroup.closure (Set.range σ), ∃ g : G, ρ g = q.1 := by
    intro q
    have : q.1 ∈ ρ.range := Pimg ▸ q.2
    exact this
  have memP : ∀ g : G, ρ g ∈ Subgroup.closure (Set.range σ) := fun g => Pimg ▸ ⟨g, rfl⟩
  have Ptrans : MulAction.IsPretransitive (Subgroup.closure (Set.range σ)) (Fin k) := by
    refine ⟨fun i j => ?_⟩
    obtain ⟨g, hg⟩ := transitive i j
    exact ⟨⟨ρ g, memP g⟩, hg⟩
  have Pprim : MulAction.IsPreprimitive (Subgroup.closure (Set.range σ)) (Fin k) := by
    refine { Ptrans with isTrivialBlock_of_isBlock := ?_ }
    intro B hB
    by_contra triv
    rw [MulAction.IsTrivialBlock, not_or] at triv
    obtain ⟨nsub, nuniv⟩ := triv
    rw [Set.not_subsingleton_iff] at nsub
    obtain ⟨b1, hb1, b2, hb2, b12⟩ := nsub
    have sys := hB.isBlockSystem (G := Subgroup.closure (Set.range σ)) ⟨b1, hb1⟩
    let BS := Set.range fun q : Subgroup.closure (Set.range σ) => q • B
    have part : Setoid.IsPartition BS := sys.1
    have BSfin : BS.Finite := Set.toFinite _
    let c := BSfin.toFinset
    have memc : ∀ C, C ∈ c ↔ C ∈ BS := fun C => BSfin.mem_toFinset
    have Bc : B ∈ c := (memc B).mpr ⟨1, one_smul _ B⟩
    have cne : ∀ C ∈ c, C.Nonempty := by
      intro C hC
      rw [memc] at hC
      exact Setoid.nonempty_of_mem_partition part hC
    have cov : ∀ i : Fin k, ∃ C ∈ c, i ∈ C := by
      intro i
      obtain ⟨C, ⟨hC, hi⟩, -⟩ := part.2 i
      exact ⟨C, (memc C).mpr hC, hi⟩
    have disj : ∀ C ∈ c, ∀ C' ∈ c, ∀ i, i ∈ C → i ∈ C' → C = C' := by
      intro C hC C' hC' i hi hi'
      obtain ⟨D, -, uni⟩ := part.2 i
      exact (uni C ⟨(memc C).mp hC, hi⟩).trans (uni C' ⟨(memc C').mp hC', hi'⟩).symm
    have two : 2 ≤ c.card := by
      obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem B).mp nuniv
      obtain ⟨C, hC, xC⟩ := cov x
      have : 1 < c.card := Finset.one_lt_card.mpr ⟨B, Bc, C, hC, fun h => hx (h ▸ xC)⟩
      omega
    have fewer : c.card < k := by
      choose pt hpt using fun C : c => cne C.1 C.2
      have ptinj : Function.Injective pt := by
        intro C C' h
        exact Subtype.ext (disj C.1 C.2 C'.1 C'.2 (pt C) (hpt C) (h ▸ hpt C'))
      have miss : ∃ x, x ∉ Set.range pt := by
        by_cases h : b1 = pt ⟨B, Bc⟩
        · refine ⟨b2, fun ⟨C, hC⟩ => ?_⟩
          have : C = ⟨B, Bc⟩ := Subtype.ext (disj C.1 C.2 B Bc b2 (hC ▸ hpt C) hb2)
          rw [this, ← h] at hC
          exact b12 hC
        · refine ⟨b1, fun ⟨C, hC⟩ => ?_⟩
          have : C = ⟨B, Bc⟩ := Subtype.ext (disj C.1 C.2 B Bc b1 (hC ▸ hpt C) hb1)
          rw [this] at hC
          exact h hC.symm
      obtain ⟨x, hx⟩ := miss
      have := Fintype.card_lt_of_injective_of_notMem pt ptinj hx
      simpa using this
    apply minimal c.card two fewer
    let en : Fin c.card ≃ c := c.equivFin.symm
    let part' : Fin c.card → Finset (Fin k) := fun a => Finset.univ.filter (fun i => i ∈ (en a).1)
    have mempart : ∀ a i, i ∈ part' a ↔ i ∈ (en a).1 := by
      intro a i
      simp [part']
    let Wc : Fin c.card → Submodule (ZMod p) M := fun a => (part' a).sup V
    have leW : ∀ a i, i ∈ (en a).1 → V i ≤ Wc a := fun a i hi =>
      Finset.le_sup ((mempart a i).mpr hi)
    have sind : Finset.SupIndep Finset.univ V := iSupIndep_iff_supIndep_univ.mp Vind
    refine ⟨Wc, fun a h => ?_, ?_, fun g hg => ?_⟩
    · obtain ⟨i, hi⟩ := cne _ (en a).2
      exact Vne i (le_bot_iff.mp (h ▸ leW a i hi))
    · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
      constructor
      · intro a
        have dis : Disjoint (Wc a) ((part' a)ᶜ.sup V) :=
          sind.disjoint_sup_sup (Finset.subset_univ _) (Finset.subset_univ _) disjoint_compl_right
        refine dis.mono_right (iSup₂_le fun b ba => Finset.sup_le fun i hi => ?_)
        refine Finset.le_sup (Finset.mem_compl.mpr fun hia => ba ?_)
        exact en.injective (Subtype.ext (disj _ (en b).2 _ (en a).2 i
          ((mempart b i).mp hi) ((mempart a i).mp hia)))
      · rw [eq_top_iff, ← Vtop]
        refine iSup_le fun i => ?_
        obtain ⟨C, hC, iC⟩ := cov i
        refine le_iSup_of_le (en.symm ⟨C, hC⟩) (leW _ i ?_)
        rw [Equiv.apply_symm_apply]
        exact iC
    · let q : Subgroup.closure (Set.range σ) := ⟨ρ ⟨g, hg⟩, memP _⟩
      have qc : ∀ C ∈ c, q • C ∈ c := by
        intro C hC
        rw [memc] at hC ⊢
        obtain ⟨r, rfl⟩ := hC
        exact ⟨q * r, mul_smul q r B⟩
      let π : Fin c.card → Fin c.card := fun a => en.symm ⟨q • (en a).1, qc _ (en a).2⟩
      have πinj : Function.Injective π := by
        intro a b h
        have h' : q • (en a).1 = q • (en b).1 := congrArg Subtype.val (en.symm.injective h)
        exact en.injective (Subtype.ext (MulAction.injective q h'))
      refine ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.mp πinj), fun a => ?_⟩
      change (Wc a).map g.toLinearMap = Wc (π a)
      have img : part' (π a) = (part' a).image (ρ ⟨g, hg⟩) := by
        ext i
        rw [mempart, Finset.mem_image]
        have e1 : (en (π a)).1 = q • (en a).1 := by simp only [π, Equiv.apply_symm_apply]
        rw [e1, Set.mem_smul_set]
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y, (mempart a y).mpr hy, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y, (mempart a y).mp hy, rfl⟩
      simp only [Wc]
      rw [img, Finset.sup_image, Finset.sup_eq_iSup, Finset.sup_eq_iSup]
      simp only [Submodule.map_iSup, Function.comp]
      exact iSup_congr fun i => iSup_congr fun _ => mapV ⟨g, hg⟩ i
  refine ⟨d', kd, d'1, Θ, σ, h, ⟨Psol, Pprim⟩, ⟨Hsol, Hirr⟩, fun j x => ?_⟩
  change u j (Θl x) = Θl (fun i => h j ((σ j).symm i) (x ((σ j).symm i)))
  rw [Θap, Θap, map_sum]
  refine Fintype.sum_equiv (σ j) _ _ fun i => ?_
  rw [Equiv.symm_apply_apply]
  exact rel (uG j) i (x i)

/- ### The bound -/

set_option maxHeartbeats 2000000 in
theorem main_bound (p : ℕ) [Fact p.Prime] (d : ℕ) (d1 : 1 ≤ d) (m : ℕ) :
    Nat.card {u : Fin m → ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p)) | Good u} ≤
      p ^ ((100 * d - 10) * m + 1000 * d ^ 2) := by
  classical
  have pp : p.Prime := Fact.out
  induction d using Nat.strong_induction_on generalizing m with
  | h d ih =>
    let M := Fin d → ZMod p
    have hd : Module.finrank (ZMod p) M = d := Module.finrank_fin_fun _
    let E := (100 * d - 10) * m + 255 * d ^ 2
    let All := {u : Fin m → (M ≃ₗ[ZMod p] M) | Good u}
    let Pr := {u : Fin m → (M ≃ₗ[ZMod p] M) | Good u ∧
      ∀ k, 2 ≤ k → ¬ Imp (Subgroup.closure (Set.range u)) k}
    let Im : Fin (d + 1) → Set (Fin m → (M ≃ₗ[ZMod p] M)) := fun k =>
      {u | Good u ∧ 2 ≤ k.val ∧ Imp (Subgroup.closure (Set.range u)) k.val ∧
        ∀ k', 2 ≤ k' → k' < k.val → ¬ Imp (Subgroup.closure (Set.range u)) k'}
    have Imb : ∀ k, Nat.card (Im k) ≤ p ^ ((100 * d - 10) * m + 254 * d ^ 2) := by
      intro k
      by_cases ne : (Im k).Nonempty
      swap
      · rw [Set.not_nonempty_iff_eq_empty.mp ne]
        simp
      obtain ⟨u₀, g₀, k2, i₀, min₀⟩ := ne
      obtain ⟨d', kd, d'1, -⟩ := imprimitive_encode m k.val d hd k2 u₀ g₀ i₀ min₀
      have d'lt : d' < d := by
        have : 2 * d' ≤ d := kd ▸ Nat.mul_le_mul_right d' k2
        omega
      let U := Fin d' → ZMod p
      let Θs := (Fin k.val → U) ≃ₗ[ZMod p] M
      let Ss := {σ : Fin m → Equiv.Perm (Fin k.val) |
        Group.IsSolvable (Subgroup.closure (Set.range σ)) ∧
        MulAction.IsPreprimitive (Subgroup.closure (Set.range σ)) (Fin k.val)}
      let Hs := {v : Fin (m * k.val) → (U ≃ₗ[ZMod p] U) | Good v}
      have : Finite Θs := Finite.of_injective (fun f => (f : (Fin k.val → U) → M))
        DFunLike.coe_injective
      have enc : ∀ u : Im k, ∃ z : Θs × Ss × Hs, ∀ j x,
          u.1 j (z.1 x) = z.1 (fun i =>
            z.2.2.1 (finProdFinEquiv (j, (z.2.1.1 j).symm i)) (x ((z.2.1.1 j).symm i))) := by
        rintro ⟨u, g, k2', i, min⟩
        obtain ⟨e', ke, -, Θ, σ, h, hσ, hg, rel⟩ :=
          imprimitive_encode m k.val d hd k2' u g i min
        have : e' = d' := Nat.eq_of_mul_eq_mul_left (by omega) (ke.trans kd.symm)
        subst this
        refine ⟨(Θ, ⟨σ, hσ⟩, ⟨_, hg⟩), fun j x => ?_⟩
        simp only [Equiv.symm_apply_apply]
        exact rel j x
      choose z hz using enc
      have zinj : Function.Injective z := by
        intro u v h
        apply Subtype.ext
        funext j
        apply LinearEquiv.ext
        intro y
        obtain ⟨x, rfl⟩ := (z u).1.surjective y
        rw [hz u j x]
        rw [h, hz v j x]
      refine (Nat.card_le_card_of_injective z zinj).trans ?_
      rw [Nat.card_prod, Nat.card_prod]
      have Θb : Nat.card Θs ≤ p ^ d ^ 2 := by
        have : Finite ((Fin k.val → U) →ₗ[ZMod p] M) :=
          Finite.of_injective (fun f => (f : (Fin k.val → U) → M)) DFunLike.coe_injective
        refine (Nat.card_le_card_of_injective (fun f : Θs => f.toLinearMap)
          (fun _ _ h => LinearEquiv.toLinearMap_injective h)).trans_eq ?_
        rw [card_submodule (p := p), Module.finrank_linearMap, Module.finrank_pi_fintype, hd]
        simp only [U, Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
        rw [kd, pow_two]
      have Sb : Nat.card Ss ≤ p ^ (3 * k.val ^ 2 + 5 * k.val * m) := perm_count_pow m k.val k2
      have Hb : Nat.card Hs ≤ p ^ ((100 * d' - 10) * (m * k.val) + 1000 * d' ^ 2) :=
        ih d' d'lt d'1 (m * k.val)
      refine (Nat.mul_le_mul Θb (Nat.mul_le_mul Sb Hb)).trans ?_
      rw [← pow_add, ← pow_add]
      refine Nat.pow_le_pow_right pp.pos ?_
      have kle : k.val ≤ d := Nat.lt_succ_iff.mp k.isLt
      have q1 : k.val ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left kle 2
      have q2 : 4 * d' ^ 2 ≤ d ^ 2 := by
        have : 2 * d' ≤ d := kd ▸ Nat.mul_le_mul_right d' k2
        have := Nat.pow_le_pow_left this 2
        rwa [mul_pow] at this
      have q3 : 5 * k.val * m + (100 * d' - 10) * (m * k.val) ≤ (100 * d - 10) * m := by
        have c : 5 * k.val + (100 * d' - 10) * k.val ≤ 100 * d - 10 := by
          have e1 : (100 * d' - 10) * k.val = 100 * d - 10 * k.val := by
            rw [Nat.sub_mul, mul_assoc, mul_comm d', kd]
          have e2 : 10 * k.val ≤ 100 * d := by omega
          rw [e1]
          omega
        calc 5 * k.val * m + (100 * d' - 10) * (m * k.val)
            = (5 * k.val + (100 * d' - 10) * k.val) * m := by ring
          _ ≤ (100 * d - 10) * m := Nat.mul_le_mul_right m c
      omega
    have nonprim : Nat.card {u : Fin m → (M ≃ₗ[ZMod p] M) | ∃ k, u ∈ Im k} ≤ p ^ E := by
      refine (cover_bound _ Im _ (fun u hu => hu) Imb).trans ?_
      rw [Nat.card_fin]
      have h : d + 1 ≤ p ^ d := Nat.lt_two_pow_self.trans_le (prime_le_pow d)
      refine (Nat.mul_le_mul_right _ h).trans ?_
      rw [← pow_add]
      refine Nat.pow_le_pow_right pp.pos ?_
      have : d ≤ d ^ 2 := Nat.le_self_pow (by omega) d
      simp only [E]
      omega
    have split : All ⊆ Pr ∪ {u | ∃ k, u ∈ Im k} := by
      intro u g
      by_cases h : ∀ k, 2 ≤ k → ¬ Imp (Subgroup.closure (Set.range u)) k
      · exact Or.inl ⟨g, h⟩
      right
      push Not at h
      have ex : ∃ k, 2 ≤ k ∧ Imp (Subgroup.closure (Set.range u)) k := h
      have spec := Nat.find_spec ex
      have min : ∀ k', 2 ≤ k' → k' < Nat.find ex → ¬ Imp (Subgroup.closure (Set.range u)) k' :=
        fun k' k2 lt i => Nat.find_min ex lt ⟨k2, i⟩
      obtain ⟨d', kd, d'1, -⟩ := imprimitive_encode m _ d hd spec.1 u g spec.2 min
      have : Nat.find ex ≤ d := le_of_le_of_eq (Nat.le_mul_of_pos_right _ d'1) kd
      exact ⟨⟨Nat.find ex, by omega⟩, g, spec.1, spec.2, min⟩
    have Prb : Nat.card Pr ≤ p ^ (481 * d ^ 2 + 22 * d * m) := primitive_count m d hd d1
    have total : Nat.card All ≤ Nat.card Pr + Nat.card {u : Fin m → (M ≃ₗ[ZMod p] M) | ∃ k, u ∈ Im k} := by
      refine (Nat.card_mono (Set.toFinite _) split).trans ?_
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      exact Set.ncard_union_le _ _
    let F := (100 * d - 10) * m + 481 * d ^ 2
    have a1 : 481 * d ^ 2 + 22 * d * m ≤ F := by
      have : 22 * d * m ≤ (100 * d - 10) * m := Nat.mul_le_mul_right m (by omega)
      simp only [F]
      omega
    have a2 : E ≤ F := by simp only [E, F]; omega
    have sum : Nat.card All ≤ 2 * p ^ F := by
      have h1 := Prb.trans (Nat.pow_le_pow_right pp.pos a1)
      have h2 := nonprim.trans (Nat.pow_le_pow_right pp.pos a2)
      omega
    refine sum.trans ((Nat.mul_le_mul_right _ pp.two_le).trans ?_)
    rw [← pow_succ']
    refine Nat.pow_le_pow_right pp.pos ?_
    have : 1 ≤ d ^ 2 := Nat.one_le_pow _ _ d1
    simp only [F]
    omega

theorem exists_coords (p d : ℕ) [Fact p.Prime] (A : Type) [AddCommGroup A] [Module (ZMod p) A]
    [Finite A] (c : Nat.card A = p ^ d) : Nonempty (A ≃ₗ[ZMod p] (Fin d → ZMod p)) := by
  have pp : p.Prime := Fact.out
  have h : Nat.card A = p ^ Module.finrank (ZMod p) A := card_submodule
  have hd : Module.finrank (ZMod p) A = d := Nat.pow_right_injective pp.two_le (h.symm.trans c)
  exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (by rw [hd, Module.finrank_fin_fun])

theorem comm_bound (p d m : ℕ) [Fact p.Prime] (d1 : 1 ≤ d) (V : Type) [CommGroup V] [Finite V]
    (cardV : Nat.card V = p ^ d) (expV : ∀ x : V, x ^ p = 1) :
    Nat.card {u : Fin m → MulAut V //
        Group.IsSolvable (Subgroup.closure (Set.range u)) ∧
        ∀ W : Subgroup V, (∀ i, W.map (u i).toMonoidHom = W) → W = ⊥ ∨ W = ⊤} ≤
      p ^ (100 * d * m + 1000 * d ^ 2) := by
  classical
  have pp : p.Prime := Fact.out
  let : Module (ZMod p) (Additive V) := AddCommGroup.zmodModule (n := p) fun x => by
    exact expV x.toMul
  have : Finite (Additive V) := inferInstanceAs (Finite V)
  obtain ⟨e⟩ : Nonempty ((Additive V) ≃ₗ[ZMod p] (Fin d → ZMod p)) := exists_coords p d (Additive V) cardV
  let lin : MulAut V → ((Additive V) ≃ₗ[ZMod p] (Additive V)) := fun a =>
    { (MulEquiv.toAdditive a) with
      map_smul' := fun c x => ZMod.map_smul (MulEquiv.toAdditive a).toAddMonoidHom c x }
  let φ : MulAut V →* ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p)) :=
    { toFun := fun a => (e.symm.trans (lin a)).trans e
      map_one' := by
        apply LinearEquiv.ext
        intro x
        change e (e.symm x) = x
        exact e.apply_symm_apply x
      map_mul' := fun a b => by
        apply LinearEquiv.ext
        intro x
        change e (lin (a * b) (e.symm x)) = e (lin a (e.symm (e (lin b (e.symm x)))))
        rw [e.symm_apply_apply]
        rfl }
  have φinj : Function.Injective φ := by
    intro a b h
    apply MulEquiv.ext
    intro x
    have := DFunLike.congr_fun h (e (Additive.ofMul x))
    change e (lin a (e.symm (e (Additive.ofMul x)))) =
      e (lin b (e.symm (e (Additive.ofMul x)))) at this
    rw [e.symm_apply_apply] at this
    exact congrArg Additive.toMul (e.injective this)
  obtain ⟨f, hf⟩ : ∃ f : V → (Fin d → ZMod p), ∀ x, f x = e (Additive.ofMul x) :=
    ⟨fun x => e (Additive.ofMul x), fun _ => rfl⟩
  have fmul : ∀ x y, f (x * y) = f x + f y := by
    intro x y
    rw [hf, hf, hf]
    exact e.map_add _ _
  have f1 : f 1 = 0 := by
    rw [hf]
    exact e.map_zero
  have finv : ∀ x, f x⁻¹ = -f x := by
    intro x
    rw [hf, hf]
    exact e.map_neg _
  have fsymm : ∀ x, e.symm (f x) = Additive.ofMul x := fun x => by
    rw [hf]
    exact e.symm_apply_apply _
  have back : ∀ w, f (Additive.toMul (e.symm w)) = w := fun w => by
    rw [hf]
    exact e.apply_symm_apply w
  have fsurj : ∀ w, ∃ x, f x = w := fun w => ⟨_, back w⟩
  have flin : ∀ (a : MulAut V) (x : V), φ a (f x) = f (a x) := fun a x => by
    change e (lin a (e.symm (f x))) = f (a x)
    rw [fsymm, hf]
    rfl
  have good : ∀ u : Fin m → MulAut V,
      Group.IsSolvable (Subgroup.closure (Set.range u)) →
      (∀ W : Subgroup V, (∀ i, W.map (u i).toMonoidHom = W) → W = ⊥ ∨ W = ⊤) →
      Good (fun i => φ (u i)) := by
    intro u sol irr
    have img : Subgroup.closure (Set.range fun i => φ (u i)) =
        (Subgroup.closure (Set.range u)).map φ := by
      rw [MonoidHom.map_closure, ← Set.range_comp]
      rfl
    constructor
    · rw [img]
      have := sol
      exact solvable_of_surjective (φ.subgroupMap_surjective _)
    · intro W' inv
      let W : Subgroup V :=
        { carrier := {x | f x ∈ W'}
          one_mem' := by
            change f 1 ∈ W'
            rw [f1]
            exact zero_mem _
          mul_mem' := fun {x y} hx hy => by
            change f (x * y) ∈ W'
            rw [fmul]
            exact add_mem hx hy
          inv_mem' := fun {x} hx => by
            change f x⁻¹ ∈ W'
            rw [finv]
            exact neg_mem hx }
      have stable : ∀ i, W.map (u i).toMonoidHom = W := by
        intro i
        have le : W.map (u i).toMonoidHom ≤ W := by
          rintro _ ⟨x, hx, rfl⟩
          have h := inv (φ (u i)) (Subgroup.subset_closure ⟨i, rfl⟩) _ hx
          change f (u i x) ∈ W'
          rw [flin] at h
          exact h
        exact Subgroup.eq_of_le_of_card_ge le
          (Nat.card_congr (W.equivMapOfInjective _ (u i).injective).toEquiv).le
      rcases irr W stable with h | h
      · left
        rw [Submodule.eq_bot_iff]
        intro w hw
        obtain ⟨x, rfl⟩ := fsurj w
        have m1 : x ∈ W := hw
        rw [h, Subgroup.mem_bot] at m1
        rw [m1, f1]
      · right
        rw [eq_top_iff]
        intro w _
        obtain ⟨x, rfl⟩ := fsurj w
        have m1 : x ∈ W := h ▸ Subgroup.mem_top x
        exact m1
  have main := main_bound p d d1 m
  refine le_trans (Nat.card_le_card_of_injective
    (fun u => (⟨fun i => φ (u.1 i), good u.1 u.2.1 u.2.2⟩ :
      {v : Fin m → ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p)) | Good v})) ?_)
    (main.trans (Nat.pow_le_pow_right pp.pos ?_))
  · intro u v h
    apply Subtype.ext
    funext i
    exact φinj (congrFun (congrArg Subtype.val h) i)
  · have : (100 * d - 10) * m ≤ 100 * d * m := Nat.mul_le_mul_right m (Nat.sub_le _ _)
    omega

theorem final_bound : ∃ C₁ D₁ : ℕ, ∀ (p d m : ℕ), p.Prime → 1 ≤ d → 1 ≤ m →
    ∀ V : FiniteGrp.{0}, Nat.card V = p ^ d → IsMulCommutative V → (∀ x : V, x ^ p = 1) →
      Nat.card {u : Fin m → MulAut V //
        Group.IsSolvable (Subgroup.closure (Set.range u)) ∧
        ∀ W : Subgroup V, (∀ i, W.map (u i).toMonoidHom = W) → W = ⊥ ∨ W = ⊤} ≤
      p ^ (C₁ * d * m + D₁ * d ^ 2) := by
  refine ⟨100, 1000, fun p d m pp d1 _ V cardV commV expV => ?_⟩
  have : Fact p.Prime := ⟨pp⟩
  let : CommGroup V := { (inferInstance : Group V) with mul_comm := commV.is_comm.comm }
  exact comm_bound p d m d1 V cardV expV

end WolfPyber

lemma step_H1 : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 :=
  WolfPyber.final_bound
end Child1

section Child2

/-
Proof of `Erdos1160.erdos_1160.variants.sum.R3.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2`:
Assuming the Wolf–Pyber bound on `m`-tuples generating an irreducible solvable subgroup of
`MulAut V` for an elementary abelian `p`-group `V`, we prove the `p`-group automorphism tuple
bound for `K` of order `p^f` (`f ≤ e`) with a prescribed `p`-subgroup `S ≤ MulAut K` of order
dividing `p^e`:

`Nat.card {u : Fin m → MulAut K // ...} ≤ p ^ (C₂ * e * m + D₂ * e ^ 2)`.

We induct strongly on `f` with the sharp invariant
`|S|^m * p^(C₁ * f * m + (D₁ + 3) * f^2)`:
1. Every nontrivial `p`-group `K` has a nontrivial elementary abelian `p`-subgroup inside its
   center `Z(K)` fixed setwise by all of `MulAut K`, so any `u : Fin m → MulAut K` admits a
   minimal nontrivial `u`-invariant central elementary abelian subgroup `A ≤ Z(K)` of order
   `p^d` (`1 ≤ d ≤ f`), on which `u` acts irreducibly.
2. For fixed `A`, the kernel `U` of `autStab A →* MulAut (K ⧸ A) × MulAut A` is an elementary
   abelian `p`-group of order at most `p^(d * (f - d))`.
3. For a fixed pair of quotient and central actions `(u_Q, u_V)`, every valid subgroup `L`
   meets `U` in `N = S_B ⊓ U`, lies in the normalizer `H` of `N`, and corresponds to a section
   modulo `N` agreeing on the `p`-Sylow image `S̄`, so coset averaging over `L̄ ⧸ S̄` bounds
   subgroup choices by `|U| ≤ p^(d * (f - d))` and generator lifts inside `L` by `|N|^m`.
4. Combining `|S_Q| * |N| ≤ |S|` with `|SubCentral d| ≤ p^(f * d)` and summing over `1 ≤ d ≤ f`
   absorbs all overhead into `(D₁ + 3) * f^2`.
-/

open scoped BigOperators
open Finset Erdos1160 CategoryTheory

namespace OMA.PGroupAutTuple

lemma subgroup_map_closure {G H : Type*} [Group G] [Group H] (f : G →* H) (s : Set G) :
    (Subgroup.closure s).map f = Subgroup.closure (f '' s) := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    intro x hx
    exact Subgroup.subset_closure ⟨x, hx, rfl⟩
  · rw [Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, Subgroup.subset_closure hx, rfl⟩

lemma isPGroup_of_injective {G H : Type*} [Group G] [Group H] {p : ℕ}
    (f : G →* H) (hf : Function.Injective f) (hpH : IsPGroup p H) :
    IsPGroup p G := by
  intro g
  obtain ⟨k, hk⟩ := hpH (f g)
  exact ⟨k, hf (by rw [map_pow, hk, map_one])⟩

lemma isPGroup_subgroupOf {G : Type*} [Group G] {p : ℕ} {S L : Subgroup G}
    (hpS : IsPGroup p S) : IsPGroup p (S.subgroupOf L) := by
  rintro ⟨⟨x, _⟩, hx⟩
  obtain ⟨k, hk⟩ := hpS ⟨x, hx⟩
  refine ⟨k, Subtype.ext (Subtype.ext ?_)⟩
  change x ^ p ^ k = 1
  exact congrArg (Subtype.val : S → G) hk

lemma index_eq_of_mulEquiv {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (e : G ≃* H) (S : Subgroup G) :
    (S.map e.toMonoidHom).index = S.index := by
  have hG : S.index * Nat.card S = Nat.card G := Subgroup.index_mul_card S
  have hH : (S.map e.toMonoidHom).index * Nat.card (S.map e.toMonoidHom) = Nat.card H :=
    Subgroup.index_mul_card (S.map e.toMonoidHom)
  have hGH : Nat.card G = Nat.card H := Nat.card_congr e.toEquiv
  have hS : Nat.card (S.map e.toMonoidHom) = Nat.card S := by
    let eS : S ≃* S.map e.toMonoidHom :=
      { toFun := fun s => ⟨e s.1, ⟨s.1, s.2, rfl⟩⟩
        invFun := fun t => ⟨e.symm t.1, by
          obtain ⟨s, hs, hst⟩ := t.2
          have h1 : e.symm t.1 = s := by rw [← hst]; exact e.symm_apply_apply s
          rwa [h1]⟩
        left_inv := fun s => Subtype.ext (e.symm_apply_apply s.1)
        right_inv := fun t => Subtype.ext (e.apply_symm_apply t.1)
        map_mul' := fun a b => Subtype.ext (map_mul e a.1 b.1) }
    exact (Nat.card_congr eS.toEquiv).symm
  rw [hS, ← hGH, ← hG] at hH
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hH

lemma card_le_one_of_subsingleton (α : Type*) [Subsingleton α] : Nat.card α ≤ 1 :=
  (Nat.card_le_card_of_injective (fun _ : α => ()) fun _ _ _ => Subsingleton.elim _ _).trans
    (by simp)

lemma card_eq_sum_fibers {α β : Type*} [Finite α] [Fintype β] (f : α → β) :
    Nat.card α = ∑ b : β, Nat.card {a : α // f a = b} := by
  classical
  let _ : ∀ b : β, Finite {a : α // f a = b} := fun b =>
    Finite.of_injective (Subtype.val : {a : α // f a = b} → α) Subtype.val_injective
  let iso : α ≃ Σ b : β, {a : α // f a = b} :=
    { toFun := fun a => ⟨f a, a, rfl⟩
      invFun := fun s => s.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _, rfl⟩ => rfl }
  exact (Nat.card_congr iso).trans Nat.card_sigma

lemma card_le_mul_of_fiber_le {α β : Type*} [Finite α] [Finite β] (f : α → β) (B : ℕ)
    (hf : ∀ b : β, Nat.card {a : α // f a = b} ≤ B) :
    Nat.card α ≤ Nat.card β * B := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  calc Nat.card α
      = ∑ b : β, Nat.card {a : α // f a = b} := card_eq_sum_fibers f
    _ ≤ ∑ _b : β, B := Finset.sum_le_sum fun b _ => hf b
    _ = Nat.card β * B := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]

/-- Relative generation when the subgroup index divides `p^b`. -/
lemma exists_gen_prime_pow_aux {P : Type*} [Group P] [Finite P] {p : ℕ} (hp : p.Prime) :
    ∀ (b : ℕ) (K : Subgroup P), K.index ∣ p ^ b → ∀ m : ℕ, b ≤ m →
      ∃ gen : Fin m → P, K ⊔ Subgroup.closure (Set.range gen) = ⊤ := by
  intro b
  induction b with
  | zero =>
    intro K hK m _
    have hK1 : K.index = 1 := Nat.dvd_one.mp (by simpa using hK)
    have hKt : K = ⊤ := Subgroup.index_eq_one.mp hK1
    exact ⟨fun _ => 1, by rw [hKt]; exact top_sup_eq _⟩
  | succ b ih =>
    intro K hK m hm
    by_cases hKt : K = ⊤
    · exact ⟨fun _ => 1, by rw [hKt]; exact top_sup_eq _⟩
    · obtain ⟨x, hx⟩ : ∃ x, x ∉ K := by
        by_contra h
        exact hKt (eq_top_iff.mpr fun y _ => by_contra fun hy => h ⟨y, hy⟩)
      set K' : Subgroup P := K ⊔ Subgroup.zpowers x
      have hmul : K.relIndex K' * K'.index = K.index := Subgroup.relIndex_mul_index le_sup_left
      have hrel_ne1 : K.relIndex K' ≠ 1 := by
        rw [Ne, Subgroup.relIndex_eq_one]
        intro hle
        exact hx (hle (le_sup_right (a := K) (Subgroup.mem_zpowers x)))
      let q := (K.relIndex K').minFac
      have hq : q.Prime := Nat.minFac_prime hrel_ne1
      have hq_dvd_pb : q ∣ p ^ (b + 1) :=
        (Nat.minFac_dvd _).trans ((Dvd.intro K'.index hmul).trans hK)
      have hqp : q = p :=
        (Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hq_dvd_pb) |>.resolve_left hq.ne_one
      obtain ⟨d, hd⟩ : p ∣ K.relIndex K' := hqp ▸ Nat.minFac_dvd _
      have hdvd' : K'.index ∣ p ^ b := by
        have h1 : p * (d * K'.index) ∣ p * p ^ b := by
          have heq1 : p * (d * K'.index) = K.index := by
            calc p * (d * K'.index) = (p * d) * K'.index := (mul_assoc p d _).symm
              _ = K.relIndex K' * K'.index := by rw [← hd]
              _ = K.index := hmul
          rw [heq1, ← pow_succ' p b]
          exact hK
        exact (Dvd.intro_left d rfl).trans (Nat.dvd_of_mul_dvd_mul_left hp.pos h1)
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨gen', hgen'⟩ := ih K' hdvd' m' (by omega)
      refine ⟨Fin.cons x gen', ?_⟩
      rw [eq_top_iff, ← hgen']
      refine sup_le (sup_le le_sup_left ?_) ?_
      · rw [Subgroup.zpowers_le]
        exact le_sup_right (a := K) (Subgroup.subset_closure ⟨0, rfl⟩)
      · refine le_sup_of_le_right (Subgroup.closure_mono ?_)
        rintro _ ⟨i, rfl⟩
        exact ⟨i.succ, rfl⟩

lemma exists_gen_prime_pow {P : Type*} [Group P] [Finite P] {p b m : ℕ} (hp : p.Prime)
    (hcard : Nat.card P = p ^ b) (hm : b ≤ m) :
    ∃ gen : Fin m → P, Subgroup.closure (Set.range gen) = ⊤ := by
  obtain ⟨gen, hgen⟩ := exists_gen_prime_pow_aux hp b (⊥ : Subgroup P)
    (by rw [Subgroup.index_bot, hcard]) m hm
  exact ⟨gen, by simpa using hgen⟩

/-- Number of subgroups of `K` of order `p^d` is at most `|K|^d`. -/
lemma card_subgroups_prime_pow_le (K : Type*) [Group K] [Finite K] {p d : ℕ} (hp : p.Prime) :
    Nat.card {A : Subgroup K // Nat.card A = p ^ d} ≤ (Nat.card K) ^ d := by
  classical
  let T := {A : Subgroup K // Nat.card A = p ^ d}
  have hex : ∀ A : T, ∃ v : Fin d → K, Subgroup.closure (Set.range v) = A.1 := by
    intro A
    obtain ⟨gen, hgen⟩ := exists_gen_prime_pow hp A.2 le_rfl
    refine ⟨fun i => (gen i : K), ?_⟩
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact (gen i).2
    · intro x hx
      have hx' : (⟨x, hx⟩ : A.1) ∈ (⊤ : Subgroup A.1) := Subgroup.mem_top _
      rw [← hgen] at hx'
      have hmap := Subgroup.mem_map_of_mem A.1.subtype hx'
      rw [subgroup_map_closure] at hmap
      refine Subgroup.closure_mono ?_ hmap
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  choose code hcode using hex
  have hinj : Function.Injective code := by
    intro A B h
    apply Subtype.ext
    rw [← hcode A, ← hcode B, h]
  calc Nat.card T
      ≤ Nat.card (Fin d → K) := Nat.card_le_card_of_injective code hinj
    _ = (Nat.card K) ^ d := by simp [Nat.card_fun]

/-- Recovering an element of exponent `p` from its `m`-th power when `¬ p ∣ m`. -/
lemma eq_of_pow_eq_of_exp_prime {M : Type*} [Group M] {p m : ℕ} (hp : p.Prime)
    (hnotdvd : ¬ p ∣ m) {a b : M} (ha : a ^ p = 1) (hb : b ^ p = 1) (heq : a ^ m = b ^ m) :
    a = b := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have hm0 : (m : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff m p).not.mpr hnotdvd
  let k : ℕ := ((m : ZMod p)⁻¹).val
  have hmk_zmod : ((m * k : ℕ) : ZMod p) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ hm0]
  have hmod : (m * k) % p = 1 := by
    have hv := congrArg ZMod.val hmk_zmod
    rwa [ZMod.val_natCast, ZMod.val_one] at hv
  have hdiv : m * k = p * (m * k / p) + 1 := by
    have h := (Nat.div_add_mod (m * k) p).symm
    rwa [hmod] at h
  have hpow_self : ∀ {x : M}, x ^ p = 1 → (x ^ m) ^ k = x := by
    intro x hx
    rw [← pow_mul, hdiv, pow_add, pow_mul, hx, one_pow, one_mul, pow_one]
  calc a = (a ^ m) ^ k := (hpow_self ha).symm
    _ = (b ^ m) ^ k := by rw [heq]
    _ = b := hpow_self hb

/-- Stabilizer of a subgroup `A ≤ K` inside `MulAut K`. -/
def autStab {K : Type*} [Group K] (A : Subgroup K) : Subgroup (MulAut K) where
  carrier := {φ : MulAut K | A.map φ.toMonoidHom = A}
  one_mem' := by
    change A.map (MonoidHom.id K) = A
    exact Subgroup.map_id A
  mul_mem' := by
    intro φ ψ hφ hψ
    change A.map (φ.toMonoidHom.comp ψ.toMonoidHom) = A
    rw [← Subgroup.map_map, hψ, hφ]
  inv_mem' := by
    intro φ hφ
    apply le_antisymm
    · rintro _ ⟨a, ha, rfl⟩
      have ha' : a ∈ A.map φ.toMonoidHom := hφ.symm ▸ ha
      obtain ⟨b, hb, rfl⟩ := ha'
      change φ.symm (φ b) ∈ A
      simpa using hb
    · intro a ha
      refine ⟨φ a, ?_, by simp⟩
      rw [← hφ]
      exact ⟨a, ha, rfl⟩

/-- Restriction of `autStab A` to `MulAut A`. -/
def restrictAut {K : Type*} [Group K] (A : Subgroup K) : autStab A →* MulAut A where
  toFun φ :=
    { toFun := fun a => ⟨φ.1 a.1, by
        have h : φ.1 a.1 ∈ A.map φ.1.toMonoidHom := ⟨a.1, a.2, rfl⟩
        rwa [φ.2] at h⟩
      invFun := fun a => ⟨φ.1.symm a.1, by
        have hinv : A.map φ.1⁻¹.toMonoidHom = A := (autStab A).inv_mem φ.2
        have h : φ.1⁻¹ a.1 ∈ A.map φ.1⁻¹.toMonoidHom := ⟨a.1, a.2, rfl⟩
        rwa [hinv] at h⟩
      left_inv := fun a => Subtype.ext (φ.1.symm_apply_apply a.1)
      right_inv := fun a => Subtype.ext (φ.1.apply_symm_apply a.1)
      map_mul' := fun a b => Subtype.ext (map_mul φ.1 a.1 b.1) }
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- Induced action of `autStab A` on `K ⧸ A` when `A` is normal. -/
noncomputable def quotientAut {K : Type*} [Group K] (A : Subgroup K) [A.Normal] :
    autStab A →* MulAut (K ⧸ A) where
  toFun φ := QuotientGroup.congr A A φ.1 φ.2
  map_one' := by
    ext q
    refine QuotientGroup.induction_on q fun _ => rfl
  map_mul' _ _ := by
    ext q
    refine QuotientGroup.induction_on q fun _ => rfl

lemma normal_of_le_center {K : Type*} [Group K] {A : Subgroup K} (hAc : A ≤ Subgroup.center K) :
    A.Normal := by
  refine ⟨fun a ha g => ?_⟩
  have hc : g * a = a * g := (Subgroup.mem_center_iff.mp (hAc ha)) g
  have h1 : g * a * g⁻¹ = a := by
    calc g * a * g⁻¹ = a * g * g⁻¹ := by rw [hc]
      _ = a := by group
  rwa [h1]

lemma comm_of_le_center {K : Type*} [Group K] {A : Subgroup K} (hAc : A ≤ Subgroup.center K) :
    IsMulCommutative A := by
  refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
  change a.1 * b.1 = b.1 * a.1
  exact (Subgroup.mem_center_iff.mp (hAc b.2)) a.1

/-- Minimal nontrivial `u`-invariant central elementary abelian subgroup of `K`. -/
lemma exists_min_central_elem_inv {K : Type*} [Group K] [Finite K] {p f m : ℕ}
    (hp : p.Prime) (hf : 1 ≤ f) (hK : Nat.card K = p ^ f) (u : Fin m → MulAut K) :
    ∃ (A : Subgroup K) (d : ℕ) (hu : ∀ i, u i ∈ autStab A),
      1 ≤ d ∧ d ≤ f ∧ Nat.card A = p ^ d ∧ A ≤ Subgroup.center K ∧
      (∀ a : A, a ^ p = 1) ∧
      (∀ W : Subgroup A,
        (∀ i, W.map (restrictAut A ⟨u i, hu i⟩).toMonoidHom = W) → W = ⊥ ∨ W = ⊤) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p K := IsPGroup.of_card hK
  have : Group.IsNilpotent K := hpg.isNilpotent
  have hKgt1 : 1 < Nat.card K := by
    rw [hK]
    exact one_lt_pow₀ hp.one_lt (by omega)
  have : Nontrivial K := (Finite.one_lt_card_iff_nontrivial).mp hKgt1
  have hZne : Subgroup.center K ≠ ⊥ := @Group.IsNilpotent.center_ne_bot K _ _ _
  let E₀ : Subgroup K :=
    { carrier := {x : K | x ∈ Subgroup.center K ∧ x ^ p = 1}
      one_mem' := ⟨(Subgroup.center K).one_mem, one_pow p⟩
      mul_mem' := by
        rintro x y ⟨hxZ, hxp⟩ ⟨hyZ, hyp⟩
        refine ⟨(Subgroup.center K).mul_mem hxZ hyZ, ?_⟩
        have hc : Commute x y := (Subgroup.mem_center_iff.mp hyZ) x
        rw [hc.mul_pow, hxp, hyp, mul_one]
      inv_mem' := by
        rintro x ⟨hxZ, hxp⟩
        exact ⟨(Subgroup.center K).inv_mem hxZ, by rw [inv_pow, hxp, inv_one]⟩ }
  have hE₀_ne : E₀ ≠ ⊥ := by
    have hZpg : IsPGroup p (Subgroup.center K) := hpg.to_subgroup _
    have hpdvd : p ∣ Nat.card (Subgroup.center K) :=
      hZpg.card_eq_or_dvd.resolve_left fun hc1 =>
        hZne (Subgroup.eq_bot_of_card_eq _ hc1)
    let _ : Fintype (Subgroup.center K) := Fintype.ofFinite _
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card (G := Subgroup.center K) p
      (by rwa [← Nat.card_eq_fintype_card])
    have hzp : (z : K) ^ p = 1 := congrArg Subtype.val (hz ▸ pow_orderOf_eq_one z)
    have hzne : (z : K) ≠ 1 := by
      intro h1
      have hz1 : z = 1 := Subtype.ext h1
      rw [hz1, orderOf_one] at hz
      exact hp.ne_one hz.symm
    intro hEb
    have hm : (z : K) ∈ E₀ := ⟨z.2, hzp⟩
    rw [hEb, Subgroup.mem_bot] at hm
    exact hzne hm
  have hE₀_char : ∀ φ : MulAut K, φ ∈ autStab E₀ := by
    have hle : ∀ φ : MulAut K, E₀.map φ.toMonoidHom ≤ E₀ := by
      rintro φ _ ⟨x, ⟨hxZ, hxp⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [Subgroup.mem_center_iff]
        intro g
        calc g * φ x = φ (φ.symm g * x) := by simp
          _ = φ (x * φ.symm g) := by rw [(Subgroup.mem_center_iff.mp hxZ) (φ.symm g)]
          _ = φ x * g := by simp
      · change φ x ^ p = 1
        rw [← map_pow, hxp, map_one]
    intro φ
    apply le_antisymm (hle φ)
    intro x hx
    refine ⟨φ.symm x, hle φ⁻¹ ⟨x, hx, rfl⟩, by simp⟩
  let _ : Finite (Subgroup K) :=
    Finite.of_injective (fun B : Subgroup K => (B : Set K)) SetLike.coe_injective
  have wf : WellFounded ((· < ·) : Subgroup K → Subgroup K → Prop) :=
    Finite.wellFounded_of_trans_of_irrefl _
  let S_set := {B : Subgroup K | B ≤ Subgroup.center K ∧ B ≠ ⊥ ∧
    (∀ b : B, b ^ p = 1) ∧ ∀ i, u i ∈ autStab B}
  have hE₀_mem : E₀ ∈ S_set :=
    ⟨fun _ hx => hx.1, hE₀_ne, fun b => Subtype.ext b.2.2, fun i => hE₀_char (u i)⟩
  obtain ⟨A, ⟨hAc, hAne, hAexp, huA⟩, hmin⟩ := wf.has_min S_set ⟨E₀, hE₀_mem⟩
  obtain ⟨d, hAd⟩ := (hpg.to_subgroup A).exists_card_eq
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    rw [hd_eq, pow_zero] at hAd
    exact hAne (Subgroup.eq_bot_of_card_eq A hAd)
  have hdf : d ≤ f := by
    have hdvd : p ^ d ∣ p ^ f := hAd ▸ hK ▸ A.card_subgroup_dvd_card
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  refine ⟨A, d, huA, hd1, hdf, hAd, hAc, hAexp, ?_⟩
  intro W hWinv
  let W' : Subgroup K := W.map A.subtype
  have hW'le : W' ≤ A := by
    rintro _ ⟨w, _, rfl⟩
    exact w.2
  rcases eq_or_ne W' ⊥ with hWb | hWne
  · left
    rw [eq_bot_iff]
    intro w hw
    have hm : (w : K) ∈ W' := ⟨w, hw, rfl⟩
    rw [hWb, Subgroup.mem_bot] at hm
    exact Subgroup.mem_bot.mpr (Subtype.ext hm)
  · right
    have hW'_mem : W' ∈ S_set := by
      refine ⟨hW'le.trans hAc, hWne, ?_, ?_⟩
      · rintro ⟨_, w, _, rfl⟩
        apply Subtype.ext
        change (w : K) ^ p = 1
        exact congrArg Subtype.val (hAexp w)
      · intro i
        change W'.map (u i).toMonoidHom = W'
        have hmap_eq : W'.map (u i).toMonoidHom =
            (W.map (restrictAut A ⟨u i, huA i⟩).toMonoidHom).map A.subtype := by
          ext x
          simp only [W', Subgroup.mem_map]
          constructor
          · rintro ⟨_, ⟨a, haW, rfl⟩, rfl⟩
            exact ⟨⟨u i a.1, by
              have h : u i a.1 ∈ A.map (u i).toMonoidHom := ⟨a.1, a.2, rfl⟩
              rwa [huA i] at h⟩, ⟨a, haW, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨a, haW, rfl⟩, rfl⟩
            exact ⟨a.1, ⟨a, haW, rfl⟩, rfl⟩
        rw [hmap_eq, hWinv i]
    have hWA_eq : W' = A := by
      by_contra hne
      exact hmin W' hW'_mem (lt_of_le_of_ne hW'le hne)
    rw [eq_top_iff]
    intro a _
    have haW' : (a : K) ∈ W' := hWA_eq.symm ▸ a.2
    obtain ⟨w, hwW, hweq⟩ := haW'
    have hwa : w = a := Subtype.ext hweq
    exact hwa ▸ hwW

/-- Properties of the kernel `U = ker(autStab A →* MulAut (K ⧸ A) × MulAut A)` when `A ≤ Z(K)`. -/
lemma stab_ker_props {K : Type*} [Group K] [Finite K] {p f d : ℕ}
    (hp : p.Prime) (hdf : d ≤ f) (hK : Nat.card K = p ^ f)
    (A : Subgroup K) (hAc : A ≤ Subgroup.center K) (hAd : Nat.card A = p ^ d)
    (hAexp : ∀ a : A, a ^ p = 1) :
    letI : A.Normal := normal_of_le_center hAc
    let π : autStab A →* MulAut (K ⧸ A) × MulAut A :=
      (quotientAut A).prod (restrictAut A)
    IsMulCommutative π.ker ∧ (∀ τ : π.ker, τ ^ p = 1) ∧
      Nat.card π.ker ≤ p ^ (d * (f - d)) ∧ IsPGroup p π.ker := by
  classical
  let _ : A.Normal := normal_of_le_center hAc
  let π : autStab A →* MulAut (K ⧸ A) × MulAut A :=
    (quotientAut A).prod (restrictAut A)
  have hdisp_mem : ∀ (τ : π.ker) (x : K), τ.1.1 x * x⁻¹ ∈ A := by
    intro τ x
    have hq : quotientAut A τ.1 = 1 := congrArg Prod.fst τ.2
    have hqx : quotientAut A τ.1 (QuotientGroup.mk' A x) = QuotientGroup.mk' A x :=
      congrFun (congrArg DFunLike.coe hq) (QuotientGroup.mk' A x)
    change QuotientGroup.mk' A (τ.1.1 x) = QuotientGroup.mk' A x at hqx
    refine (QuotientGroup.eq_one_iff (τ.1.1 x * x⁻¹)).mp ?_
    change QuotientGroup.mk' A (τ.1.1 x * x⁻¹) = 1
    rw [map_mul, map_inv, hqx, mul_inv_cancel]
  have hfix_A : ∀ (τ : π.ker) {a : K}, a ∈ A → τ.1.1 a = a := by
    intro τ a ha
    have hr : restrictAut A τ.1 = 1 := congrArg Prod.snd τ.2
    have hra : restrictAut A τ.1 ⟨a, ha⟩ = ⟨a, ha⟩ :=
      congrFun (congrArg DFunLike.coe hr) ⟨a, ha⟩
    exact congrArg Subtype.val hra
  have hcomm_U : IsMulCommutative π.ker := by
    refine ⟨⟨fun τ₁ τ₂ => ?_⟩⟩
    apply Subtype.ext
    apply Subtype.ext
    ext x
    obtain ⟨a₁, ha₁, hx₁⟩ : ∃ a₁ ∈ A, τ₁.1.1 x = a₁ * x :=
      ⟨τ₁.1.1 x * x⁻¹, hdisp_mem τ₁ x, by group⟩
    obtain ⟨a₂, ha₂, hx₂⟩ : ∃ a₂ ∈ A, τ₂.1.1 x = a₂ * x :=
      ⟨τ₂.1.1 x * x⁻¹, hdisp_mem τ₂ x, by group⟩
    have hc12 : a₂ * a₁ = a₁ * a₂ := (Subgroup.mem_center_iff.mp (hAc ha₁)) a₂
    change τ₁.1.1 (τ₂.1.1 x) = τ₂.1.1 (τ₁.1.1 x)
    calc τ₁.1.1 (τ₂.1.1 x)
        = τ₁.1.1 (a₂ * x) := congrArg _ hx₂
      _ = a₂ * (a₁ * x) := by rw [map_mul, hfix_A τ₁ ha₂, hx₁]
      _ = a₁ * (a₂ * x) := by rw [← mul_assoc, ← mul_assoc, hc12]
      _ = τ₂.1.1 (τ₁.1.1 x) := by rw [hx₁, map_mul, hfix_A τ₂ ha₁, hx₂]
  have hexp_U : ∀ τ : π.ker, τ ^ p = 1 := by
    intro τ
    apply Subtype.ext
    apply Subtype.ext
    ext x
    let a : K := τ.1.1 x * x⁻¹
    have ha : a ∈ A := hdisp_mem τ x
    have hap : a ^ p = 1 := congrArg Subtype.val (hAexp ⟨a, ha⟩)
    have hiter : ∀ k : ℕ, ((τ ^ k : π.ker).1.1 x) = a ^ k * x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Subgroup.coe_mul, Subgroup.coe_mul, MulAut.mul_apply, ih,
          map_mul, hfix_A τ (A.pow_mem ha k)]
        have hx : τ.1.1 x = a * x := by dsimp only [a]; group
        rw [hx, ← mul_assoc, ← pow_succ]
    change (τ ^ p : π.ker).1.1 x = x
    rw [hiter p, hap, one_mul]
  have hQcard : Nat.card (K ⧸ A) = p ^ (f - d) := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup A
    rw [hK, hAd] at hmul
    have hsub : f = (f - d) + d := (Nat.sub_add_cancel hdf).symm
    rw [hsub, pow_add] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul.symm
  obtain ⟨genQ, hgenQ⟩ := exists_gen_prime_pow hp hQcard le_rfl
  have hpre : ∀ j : Fin (f - d), ∃ g : K, QuotientGroup.mk' A g = genQ j :=
    fun j => QuotientGroup.mk'_surjective A (genQ j)
  choose gQ hgQ using hpre
  have hsup_top : A ⊔ Subgroup.closure (Set.range gQ) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hqx : QuotientGroup.mk' A x ∈ (⊤ : Subgroup (K ⧸ A)) := Subgroup.mem_top _
    rw [← hgenQ] at hqx
    have hsub : Subgroup.closure (Set.range genQ) ≤
        (Subgroup.closure (Set.range gQ)).map (QuotientGroup.mk' A) := by
      rw [subgroup_map_closure]
      refine Subgroup.closure_mono ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨gQ j, ⟨j, rfl⟩, hgQ j⟩
    obtain ⟨y, hy, hyx⟩ := hsub hqx
    have hxyA : x * y⁻¹ ∈ A := (QuotientGroup.eq_one_iff (x * y⁻¹)).mp (by
      change QuotientGroup.mk' A (x * y⁻¹) = 1
      rw [map_mul, map_inv, hyx, mul_inv_cancel])
    have hx_eq : x = (x * y⁻¹) * y := by group
    rw [hx_eq]
    exact mul_mem (Subgroup.mem_sup_left hxyA) (Subgroup.mem_sup_right hy)
  let codeU (τ : π.ker) (j : Fin (f - d)) : A := ⟨τ.1.1 (gQ j) * (gQ j)⁻¹, hdisp_mem τ (gQ j)⟩
  have hinjU : Function.Injective codeU := by
    intro τ₁ τ₂ heq
    apply Subtype.ext
    apply Subtype.ext
    ext x
    let EqSub : Subgroup K :=
      { carrier := {y : K | τ₁.1.1 y = τ₂.1.1 y}
        one_mem' := by simp
        mul_mem' := fun {y z} hy hz => by
          change τ₁.1.1 (y * z) = τ₂.1.1 (y * z)
          rw [map_mul, map_mul, hy, hz]
        inv_mem' := fun {y} hy => by
          change τ₁.1.1 y⁻¹ = τ₂.1.1 y⁻¹
          rw [map_inv, map_inv, hy] }
    have htop : EqSub = ⊤ := by
      rw [eq_top_iff, ← hsup_top]
      refine sup_le ?_ ?_
      · intro a ha
        change τ₁.1.1 a = τ₂.1.1 a
        rw [hfix_A τ₁ ha, hfix_A τ₂ ha]
      · rw [Subgroup.closure_le]
        rintro _ ⟨j, rfl⟩
        have hj := congrArg Subtype.val (congrFun heq j)
        change τ₁.1.1 (gQ j) * (gQ j)⁻¹ = τ₂.1.1 (gQ j) * (gQ j)⁻¹ at hj
        exact mul_right_cancel hj
    have hxmem : x ∈ EqSub := htop ▸ Subgroup.mem_top x
    exact hxmem
  have hcardU : Nat.card π.ker ≤ p ^ (d * (f - d)) := by
    calc Nat.card π.ker
        ≤ Nat.card (Fin (f - d) → A) := Nat.card_le_card_of_injective codeU hinjU
      _ = (Nat.card A) ^ (f - d) := by simp [Nat.card_fun]
      _ = p ^ (d * (f - d)) := by rw [hAd, ← pow_mul]
  exact ⟨hcomm_U, hexp_U, hcardU, fun τ => ⟨1, by simpa using hexp_U τ⟩⟩

/-- A `p`-subgroup of a finite group `G` whose index is not divisible by `p` is a Sylow `p`-subgroup. -/
noncomputable def sylow_of_pGroup_not_dvd_index {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Subgroup G) (hpP : IsPGroup p P) (hidx : ¬ p ∣ P.index) :
    Sylow p G := by
  have hp : p.Prime := Fact.out
  let a := Classical.choose hpP.exists_card_eq
  have ha : Nat.card P = p ^ a := Classical.choose_spec hpP.exists_card_eq
  have hmul : P.index * p ^ a = Nat.card G := by rw [← ha, Subgroup.index_mul_card]
  have hidx0 : P.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hpa0 : p ^ a ≠ 0 := pow_ne_zero a hp.ne_zero
  have hfac : (Nat.card G).factorization p = a := by
    rw [← hmul, Nat.factorization_mul hidx0 hpa0, Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hidx, zero_add, hp.factorization_pow,
      Finsupp.single_eq_same]
  exact Sylow.ofCard P (ha.trans (hfac ▸ rfl))

/-- Surjective image of a subgroup of `p'`-index also has `p'`-index. -/
lemma not_dvd_index_map_of_surjective {G Q : Type*} [Group G] [Finite G] [Group Q] [Finite Q]
    {p : ℕ} (f : G →* Q) (hsurj : Function.Surjective f) (S : Subgroup G)
    (hidx : ¬ p ∣ S.index) :
    ¬ p ∣ (S.map f).index := by
  intro hdvd
  apply hidx
  have hle : S ≤ (S.map f).comap f := Subgroup.le_comap_map f S
  have hmul : S.relIndex ((S.map f).comap f) * ((S.map f).comap f).index = S.index :=
    Subgroup.relIndex_mul_index hle
  have hcomap_idx : ((S.map f).comap f).index = (S.map f).index :=
    Subgroup.index_comap_of_surjective (S.map f) hsurj
  rw [hcomap_idx] at hmul
  exact hdvd.trans ⟨S.relIndex ((S.map f).comap f), by rw [mul_comm]; exact hmul.symm⟩

/-- Bounding the fiber of subgroups `L ≤ B` lifting `L̄` with fixed `p`-Sylow `S_B` over an
elementary abelian `p`-kernel `U = π.ker`. -/
lemma subgroup_lifts_card_le {B W : Type*} [Group B] [Finite B] [Group W] [Finite W]
    {p : ℕ} (hp : p.Prime) (π : B →* W)
    (hUcomm : IsMulCommutative π.ker) (hUexp : ∀ τ : π.ker, τ ^ p = 1)
    (hpU : IsPGroup p π.ker) (S_B : Subgroup B) (hpS : IsPGroup p S_B)
    (Lbar : Subgroup W) :
    Nat.card {L : Subgroup B // L.map π = Lbar ∧ S_B ≤ L ∧ ¬ p ∣ (S_B.subgroupOf L).index} ≤
      Nat.card π.ker := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let U := π.ker
  let N : Subgroup B := S_B ⊓ U
  let Fib := {L : Subgroup B // L.map π = Lbar ∧ S_B ≤ L ∧ ¬ p ∣ (S_B.subgroupOf L).index}
  by_cases hne : Nonempty Fib
  swap
  · have hemp : IsEmpty Fib := ⟨fun x => hne ⟨x⟩⟩
    rw [Nat.card_eq_zero.mpr (.inl hemp)]
    exact Nat.zero_le _
  let L₀ := Classical.choice hne
  have hLU_eq : ∀ L : Fib, L.1 ⊓ U = N := by
    intro L
    apply le_antisymm
    · intro x hx
      have hpSL : IsPGroup p (S_B.subgroupOf L.1) := isPGroup_subgroupOf hpS
      let sylL : Sylow p L.1 := sylow_of_pGroup_not_dvd_index (S_B.subgroupOf L.1) hpSL L.2.2.2
      let K_L : Subgroup L.1 := (L.1 ⊓ U).subgroupOf L.1
      have hKL_norm : K_L.Normal := by
        refine ⟨fun k hk g => ?_⟩
        change (g * k * g⁻¹ : L.1).1 ∈ L.1 ⊓ U
        exact ⟨(g * k * g⁻¹ : L.1).2, (inferInstance : U.Normal).conj_mem k.1 hk.2 g.1⟩
      have hpKL : IsPGroup p K_L := by
        have hpLU : IsPGroup p ↥(L.1 ⊓ U) :=
          isPGroup_of_injective
            (Subgroup.inclusion (inf_le_right : L.1 ⊓ U ≤ U))
            (Subgroup.inclusion_injective _) hpU
        exact isPGroup_subgroupOf hpLU
      have hle_syl : K_L ≤ sylL.toSubgroup := hpKL.le_sylow_of_normal sylL
      have hxKL : (⟨x, hx.1⟩ : L.1) ∈ K_L := hx
      have hxS : x ∈ S_B := hle_syl hxKL
      exact ⟨hxS, hx.2⟩
    · exact inf_le_inf_right U L.2.2.1
  let H : Subgroup B :=
    { carrier := {g : B | ∀ x : B, x ∈ N ↔ g * x * g⁻¹ ∈ N}
      one_mem' := fun x => by simp
      mul_mem' := fun {g₁ g₂} h₁ h₂ x => by
        rw [h₂ x, h₁ (g₂ * x * g₂⁻¹)]
        have heq : g₁ * (g₂ * x * g₂⁻¹) * g₁⁻¹ = (g₁ * g₂) * x * (g₁ * g₂)⁻¹ := by group
        rw [heq]
      inv_mem' := fun {g} hg x => by
        have h := hg (g⁻¹ * x * g)
        simpa [mul_assoc] using h.symm }
  have hU_le_H : U ≤ H := by
    intro u hu x
    constructor
    · intro hx
      have hcomm : u * x = x * u :=
        congrArg Subtype.val (hUcomm.is_comm.comm ⟨u, hu⟩ ⟨x, hx.2⟩)
      have heq : u * x * u⁻¹ = x := by
        calc u * x * u⁻¹ = x * u * u⁻¹ := by rw [hcomm]
          _ = x := by group
      rwa [heq]
    · intro hx
      have hcomm : u⁻¹ * (u * x * u⁻¹) = (u * x * u⁻¹) * u⁻¹ :=
        congrArg Subtype.val (hUcomm.is_comm.comm ⟨u⁻¹, U.inv_mem hu⟩ ⟨u * x * u⁻¹, hx.2⟩)
      have heq : x = u * x * u⁻¹ := by
        calc x = u⁻¹ * (u * x * u⁻¹) * u := by group
          _ = (u * x * u⁻¹) * u⁻¹ * u := by rw [hcomm]
          _ = u * x * u⁻¹ := by group
      rwa [heq]
  have hL_le_H : ∀ L : Fib, L.1 ≤ H := by
    intro L g hg x
    rw [← hLU_eq L]
    constructor
    · intro hx
      exact ⟨L.1.mul_mem (L.1.mul_mem hg hx.1) (L.1.inv_mem hg),
        (inferInstance : U.Normal).conj_mem x hx.2 g⟩
    · intro hx
      have hx' : g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ ∈ L.1 ⊓ U :=
        ⟨L.1.mul_mem (L.1.mul_mem (L.1.inv_mem hg) hx.1) (L.1.inv_mem (L.1.inv_mem hg)),
          (inferInstance : U.Normal).conj_mem _ hx.2 g⁻¹⟩
      have heq : g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ = x := by group
      rwa [heq] at hx'
  have hS_le_H : S_B ≤ H := L₀.2.2.1.trans (hL_le_H L₀)
  let N_H : Subgroup H := N.subgroupOf H
  have hNH_norm : N_H.Normal := ⟨fun n hn h => (h.2 n.1).mp hn⟩
  let _ : N_H.Normal := hNH_norm
  let Hbar := H ⧸ N_H
  let qN : H →* Hbar := QuotientGroup.mk' N_H
  let U_H : Subgroup H := U.subgroupOf H
  let Ubar : Subgroup Hbar := U_H.map qN
  have hUbar_norm : Ubar.Normal := by
    refine ⟨fun y hy q => ?_⟩
    obtain ⟨u, hu, rfl⟩ := hy
    obtain ⟨h, hq_eq⟩ := QuotientGroup.mk'_surjective N_H q
    rw [← hq_eq]
    refine ⟨h * u * h⁻¹, ?_, ?_⟩
    · exact (inferInstance : U.Normal).conj_mem u.1 hu h.1
    · change qN (h * u * h⁻¹) = qN h * qN u * (qN h)⁻¹
      simp [map_mul, map_inv]
  let _ : Ubar.Normal := hUbar_norm
  let _ : CommGroup Ubar :=
    { (inferInstance : Group Ubar) with
      mul_comm := by
        rintro ⟨_, ⟨u₁, hu₁, rfl⟩⟩ ⟨_, ⟨u₂, hu₂, rfl⟩⟩
        apply Subtype.ext
        change qN (u₁ * u₂) = qN (u₂ * u₁)
        congr 1
        apply Subtype.ext
        change u₁.1 * u₂.1 = u₂.1 * u₁.1
        exact congrArg Subtype.val (hUcomm.is_comm.comm ⟨u₁.1, hu₁⟩ ⟨u₂.1, hu₂⟩) }
  have hUbar_exp : ∀ u : Ubar, u ^ p = 1 := by
    rintro ⟨_, ⟨u, hu, rfl⟩⟩
    apply Subtype.ext
    change (qN u) ^ p = 1
    rw [← map_pow]
    have hup : u ^ p = 1 := by
      apply Subtype.ext
      change u.1 ^ p = 1
      exact congrArg Subtype.val (hUexp ⟨u.1, hu⟩)
    rw [hup, map_one]
  have hUbar_card : Nat.card Ubar ≤ Nat.card U := by
    let f_UH : U_H → Ubar := fun u => ⟨qN u.1, ⟨u.1, u.2, rfl⟩⟩
    have hsurj_UH : Function.Surjective f_UH := by
      rintro ⟨_, u, hu, rfl⟩
      exact ⟨⟨u, hu⟩, rfl⟩
    have hle1 : Nat.card Ubar ≤ Nat.card U_H :=
      Nat.card_le_card_of_injective (Function.surjInv hsurj_UH) (Function.injective_surjInv hsurj_UH)
    let inc_UH : U_H → U := fun u => ⟨u.1.1, u.2⟩
    have hle2 : Nat.card U_H ≤ Nat.card U :=
      Nat.card_le_card_of_injective inc_UH fun a b h =>
        Subtype.ext (Subtype.ext (congrArg (Subtype.val : U → B) h))
    exact hle1.trans hle2
  let πbar : Hbar →* W :=
    QuotientGroup.lift N_H (π.comp H.subtype) (fun x hx => hx.2)
  have hker_πbar : πbar.ker ≤ Ubar := by
    intro q hq
    obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective N_H q
    exact ⟨h, hq, rfl⟩
  let M_of (L : Fib) : Subgroup Hbar := (L.1.subgroupOf H).map qN
  have hM_inj : ∀ L₁ L₂ : Fib, M_of L₁ = M_of L₂ → L₁ = L₂ := by
    intro L₁ L₂ hM
    have hNH_le : ∀ L : Fib, N_H ≤ L.1.subgroupOf H :=
      fun L x hx => L.2.2.1 hx.1
    have hc1 : (M_of L₁).comap qN = L₁.1.subgroupOf H :=
      Subgroup.comap_map_eq_self ((QuotientGroup.ker_mk' N_H).trans_le (hNH_le L₁))
    have hc2 : (M_of L₂).comap qN = L₂.1.subgroupOf H :=
      Subgroup.comap_map_eq_self ((QuotientGroup.ker_mk' N_H).trans_le (hNH_le L₂))
    have hsub_eq : L₁.1.subgroupOf H = L₂.1.subgroupOf H := by rw [← hc1, ← hc2, hM]
    apply Subtype.ext
    ext g
    constructor
    · intro hg
      have hm : (⟨g, hL_le_H L₁ hg⟩ : H) ∈ L₁.1.subgroupOf H := hg
      rw [hsub_eq] at hm
      exact hm
    · intro hg
      have hm : (⟨g, hL_le_H L₂ hg⟩ : H) ∈ L₂.1.subgroupOf H := hg
      rw [← hsub_eq] at hm
      exact hm
  have hsec : ∀ L : Fib, ∃ σ : Lbar →* Hbar,
      σ.range = M_of L ∧ (∀ x : Lbar, πbar (σ x) = x.1) ∧
      (∀ (s : B) (hs : s ∈ S_B) (hms : π s ∈ Lbar), σ ⟨π s, hms⟩ =
        qN ⟨s, hS_le_H hs⟩) := by
    intro L
    let resM : M_of L →* Lbar :=
      { toFun := fun y => ⟨πbar y.1, by
          obtain ⟨h, hhL, hhy⟩ := y.2
          rw [← hhy]
          have hm : π h.1 ∈ L.1.map π := ⟨h.1, hhL, rfl⟩
          exact L.2.1 ▸ hm⟩
        map_one' := by ext; simp
        map_mul' := fun a b => by ext; simp }
    have hbij : Function.Bijective resM := by
      constructor
      · intro a b hab
        have hab1 : πbar a.1 = πbar b.1 := congrArg Subtype.val hab
        have h1 : πbar (a.1 * b.1⁻¹) = 1 := by
          rw [map_mul, map_inv, hab1, mul_inv_cancel]
        obtain ⟨ha_h, haL, ha_eq⟩ := a.2
        obtain ⟨hb_h, hbL, hb_eq⟩ := b.2
        have hab_eq : qN (ha_h * hb_h⁻¹) = a.1 * b.1⁻¹ := by simp [ha_eq, hb_eq]
        rw [← hab_eq] at h1
        have hπ_one : π (ha_h.1 * hb_h.1⁻¹) = 1 := h1
        have hmem_LU : ha_h.1 * hb_h.1⁻¹ ∈ L.1 ⊓ U :=
          ⟨L.1.mul_mem haL (L.1.inv_mem hbL), hπ_one⟩
        rw [hLU_eq L] at hmem_LU
        have hmem_NH : ha_h * hb_h⁻¹ ∈ N_H := hmem_LU
        have hq1 : qN (ha_h * hb_h⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hmem_NH
        rw [hab_eq] at hq1
        exact Subtype.ext (mul_inv_eq_one.mp hq1)
      · intro x
        have hx : x.1 ∈ L.1.map π := L.2.1.ge x.2
        obtain ⟨g, hgL, hgx⟩ := hx
        exact ⟨⟨qN ⟨g, hL_le_H L hgL⟩, ⟨⟨g, hL_le_H L hgL⟩, hgL, rfl⟩⟩, Subtype.ext hgx⟩
    let eM : M_of L ≃* Lbar := MulEquiv.ofBijective resM hbij
    let σ : Lbar →* Hbar := (M_of L).subtype.comp eM.symm.toMonoidHom
    refine ⟨σ, ?_, ?_, ?_⟩
    · ext y
      simp only [σ, MonoidHom.mem_range, MonoidHom.comp_apply, Subgroup.coe_subtype]
      exact ⟨fun ⟨x, hx⟩ => hx ▸ (eM.symm x).2,
        fun hy => ⟨eM ⟨y, hy⟩, by simp⟩⟩
    · intro x
      have h := eM.apply_symm_apply x
      exact congrArg Subtype.val h
    · intro s hs hms
      let m_s : M_of L := ⟨qN ⟨s, hS_le_H hs⟩, ⟨⟨s, hS_le_H hs⟩, L.2.2.1 hs, rfl⟩⟩
      have hm : eM m_s = ⟨π s, hms⟩ := rfl
      rw [← hm]
      change (M_of L).subtype (eM.symm (eM m_s)) = m_s.1
      rw [eM.symm_apply_apply]
      rfl
  choose σ hσ_range hσ_proj hσ_S using hsec
  let Sbar : Subgroup Lbar := (S_B.map π).subgroupOf Lbar
  have hSbar_idx : ¬ p ∣ Sbar.index := by
    let π_L₀ : L₀.1 →* Lbar :=
      { toFun := fun g => ⟨π g.1, by
          have hm : π g.1 ∈ L₀.1.map π := ⟨g.1, g.2, rfl⟩
          exact L₀.2.1.le hm⟩
        map_one' := by ext; simp
        map_mul' := fun a b => by ext; simp }
    have hsurj₀ : Function.Surjective π_L₀ := by
      intro x
      have hx : x.1 ∈ L₀.1.map π := L₀.2.1.ge x.2
      obtain ⟨g, hg, hgx⟩ := hx
      exact ⟨⟨g, hg⟩, Subtype.ext hgx⟩
    have hmap_eq : (S_B.subgroupOf L₀.1).map π_L₀ = Sbar := by
      ext x
      simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Sbar]
      constructor
      · rintro ⟨⟨s, hsL⟩, hsS, rfl⟩
        exact ⟨s, hsS, rfl⟩
      · rintro ⟨s, hsS, hsx⟩
        exact ⟨⟨s, L₀.2.2.1 hsS⟩, hsS, Subtype.ext hsx⟩
    rw [← hmap_eq]
    exact not_dvd_index_map_of_surjective π_L₀ hsurj₀ (S_B.subgroupOf L₀.1) L₀.2.2.2
  let act₀ : Lbar →* MulAut Ubar := (@MulAut.conjNormal Hbar _ Ubar _).comp (σ L₀)
  have hδ_mem : ∀ (L : Fib) (x : Lbar), σ L x * (σ L₀ x)⁻¹ ∈ Ubar := by
    intro L x
    apply hker_πbar
    rw [MonoidHom.mem_ker, map_mul, map_inv, hσ_proj L x, hσ_proj L₀ x, mul_inv_cancel]
  let δ_of (L : Fib) (x : Lbar) : Ubar := ⟨σ L x * (σ L₀ x)⁻¹, hδ_mem L x⟩
  have hδ_cocycle : ∀ (L : Fib) (x y : Lbar), δ_of L (x * y) = δ_of L x * act₀ x (δ_of L y) := by
    intro L x y
    apply Subtype.ext
    rw [Subgroup.coe_mul]
    change σ L (x * y) * (σ L₀ (x * y))⁻¹ =
      (σ L x * (σ L₀ x)⁻¹) * (σ L₀ x * (σ L y * (σ L₀ y)⁻¹) * (σ L₀ x)⁻¹)
    rw [map_mul, map_mul]
    group
  have hδ_Sbar : ∀ (L : Fib) (x : Sbar), δ_of L x.1 = 1 := by
    intro L x
    obtain ⟨s, hsS, hsx⟩ := x.2
    have hms : π s ∈ Lbar := hsx ▸ x.1.2
    have hx_eq : x.1 = ⟨π s, hms⟩ := Subtype.ext hsx.symm
    apply Subtype.ext
    change σ L x.1 * (σ L₀ x.1)⁻¹ = 1
    rw [hx_eq, hσ_S L s hsS hms, hσ_S L₀ s hsS hms, mul_inv_cancel]
  let _ : Fintype (Lbar ⧸ Sbar) := Fintype.ofFinite _
  let m_idx := Fintype.card (Lbar ⧸ Sbar)
  have hm_notdvd : ¬ p ∣ m_idx := by
    have hm_eq : m_idx = Sbar.index :=
      (Nat.card_eq_fintype_card (α := Lbar ⧸ Sbar)).symm.trans Sbar.index_eq_card.symm
    rwa [hm_eq]
  let desc (L : Fib) : Lbar ⧸ Sbar → Ubar :=
    Quotient.lift (fun x : Lbar => δ_of L x) (by
      intro x₁ x₂ hrel
      have hmem : x₁⁻¹ * x₂ ∈ Sbar := QuotientGroup.leftRel_apply.mp hrel
      have h1 : δ_of L (x₁⁻¹ * x₂) = 1 := hδ_Sbar L ⟨x₁⁻¹ * x₂, hmem⟩
      have hx₂ : x₂ = x₁ * (x₁⁻¹ * x₂) := by group
      exact (calc δ_of L x₂ = δ_of L (x₁ * (x₁⁻¹ * x₂)) := congrArg (δ_of L) hx₂
        _ = δ_of L x₁ * act₀ x₁ (δ_of L (x₁⁻¹ * x₂)) := hδ_cocycle L x₁ _
        _ = δ_of L x₁ := by rw [h1, map_one, mul_one]).symm)
  let S_avg (L : Fib) : Ubar := ∏ q : Lbar ⧸ Sbar, desc L q
  have hS_avg_eq : ∀ (L : Fib) (x : Lbar), (δ_of L x) ^ m_idx = S_avg L * (act₀ x (S_avg L))⁻¹ := by
    intro L x
    have hperm : S_avg L = ∏ q : Lbar ⧸ Sbar, desc L (x • q) :=
      (Equiv.prod_comp (MulAction.toPerm x : Lbar ⧸ Sbar ≃ Lbar ⧸ Sbar) (desc L)).symm
    have hstep : ∀ q : Lbar ⧸ Sbar, desc L (x • q) = δ_of L x * act₀ x (desc L q) := by
      intro q
      refine Quotient.inductionOn' q fun y => ?_
      exact hδ_cocycle L x y
    have hprod : S_avg L = (δ_of L x) ^ m_idx * act₀ x (S_avg L) := by
      calc S_avg L = ∏ q : Lbar ⧸ Sbar, desc L (x • q) := hperm
        _ = ∏ q : Lbar ⧸ Sbar, (δ_of L x * act₀ x (desc L q)) :=
            Finset.prod_congr rfl fun q _ => hstep q
        _ = (∏ _q : Lbar ⧸ Sbar, δ_of L x) * (∏ q : Lbar ⧸ Sbar, act₀ x (desc L q)) :=
            Finset.prod_mul_distrib
        _ = (δ_of L x) ^ m_idx * act₀ x (S_avg L) := by
            rw [Finset.prod_const, Finset.card_univ, ← map_prod]
    exact eq_mul_inv_of_mul_eq hprod.symm
  have hSinj : Function.Injective S_avg := by
    intro L₁ L₂ hS
    have hδ_eq : ∀ x : Lbar, δ_of L₁ x = δ_of L₂ x := by
      intro x
      apply eq_of_pow_eq_of_exp_prime hp hm_notdvd (hUbar_exp _) (hUbar_exp _)
      rw [hS_avg_eq L₁ x, hS_avg_eq L₂ x, hS]
    have hσ_eq : σ L₁ = σ L₂ := by
      ext x
      have hx := congrArg Subtype.val (hδ_eq x)
      change σ L₁ x * (σ L₀ x)⁻¹ = σ L₂ x * (σ L₀ x)⁻¹ at hx
      exact mul_right_cancel hx
    exact hM_inj L₁ L₂ (by rw [← hσ_range L₁, ← hσ_range L₂, hσ_eq])
  exact (Nat.card_le_card_of_injective S_avg hSinj).trans hUbar_card

/-- Valid `m`-tuples in `MulAut K` with prescribed `p`-Sylow `S`. -/
abbrev ValidTuples (p m : ℕ) (K : Type*) [Group K] (S : Subgroup (MulAut K)) : Type _ :=
  {u : Fin m → MulAut K //
    Group.IsSolvable (Subgroup.closure (Set.range u)) ∧
    S ≤ Subgroup.closure (Set.range u) ∧
    ¬ p ∣ (S.subgroupOf (Subgroup.closure (Set.range u))).index}

lemma f_le_pow_prime (f p : ℕ) (hp : p.Prime) : f ≤ p ^ f := by
  calc f ≤ 2 ^ f := f.lt_two_pow_self.le
    _ ≤ p ^ f := Nat.pow_le_pow_left hp.two_le f

/-- Strong induction over `f` proving the sharp `|S|^m * p^(C₁ * f * m + (D₁ + 3) * f^2)` bound. -/
theorem aut_tuples_bound_ind {C₁ D₁ p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (h1 : ∀ (d : ℕ), 1 ≤ d →
      ∀ V : FiniteGrp.{0}, Nat.card V = p ^ d → IsMulCommutative V → (∀ x : V, x ^ p = 1) →
        Nat.card {u : Fin m → MulAut V //
          Group.IsSolvable (Subgroup.closure (Set.range u)) ∧
          ∀ W : Subgroup V, (∀ i, W.map (u i).toMonoidHom = W) → W = ⊥ ∨ W = ⊤} ≤
        p ^ (C₁ * d * m + D₁ * d ^ 2)) :
    ∀ (f : ℕ) (K : FiniteGrp.{0}) (S : Subgroup (MulAut K)),
      Nat.card K = p ^ f → IsPGroup p S →
      Nat.card (ValidTuples p m K S) ≤
        (Nat.card S) ^ m * p ^ (C₁ * f * m + (D₁ + 3) * f ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  intro f
  induction f using Nat.strong_induction_on with
  | h f ih =>
    intro K S hK hpS
    classical
    let _ : Finite (MulAut K) :=
      Finite.of_injective (fun φ : MulAut K => (φ : K → K)) DFunLike.coe_injective
    let _ : Finite (ValidTuples p m K S) :=
      Finite.of_injective Subtype.val Subtype.val_injective
    rcases eq_or_ne f 0 with rfl | hf0
    · rw [pow_zero] at hK
      let _ : Subsingleton K := (Nat.card_eq_one_iff_unique.mp hK).1
      let _ : Subsingleton (MulAut K) :=
        ⟨fun a b => by ext x; exact Subsingleton.elim _ _⟩
      let _ : Subsingleton (ValidTuples p m K S) :=
        ⟨fun a b => Subtype.ext (funext fun _ => Subsingleton.elim _ _)⟩
      have hcard1 : Nat.card (ValidTuples p m K S) ≤ 1 := card_le_one_of_subsingleton _
      have hSpos : 1 ≤ (Nat.card S) ^ m := Nat.one_le_pow m _ Nat.card_pos
      calc Nat.card (ValidTuples p m K S) ≤ 1 := hcard1
        _ ≤ (Nat.card S) ^ m := hSpos
        _ = (Nat.card S) ^ m * p ^ (C₁ * 0 * m + (D₁ + 3) * 0 ^ 2) := by simp
    · have hf1 : 1 ≤ f := Nat.pos_of_ne_zero hf0
      let SubCentral (d : Fin f) :=
        {A : Subgroup K // Nat.card A = p ^ (d.val + 1) ∧ A ≤ Subgroup.center K ∧
          (∀ a : A, a ^ p = 1) ∧ S ≤ autStab A}
      let LabelA := Σ d : Fin f, SubCentral d
      have hex_A : ∀ u : ValidTuples p m K S, ∃ lbl : LabelA,
          (∃ hu : ∀ i, u.1 i ∈ autStab lbl.2.1,
            ∀ W : Subgroup lbl.2.1,
              (∀ i, W.map (restrictAut lbl.2.1 ⟨u.1 i, hu i⟩).toMonoidHom = W) →
                W = ⊥ ∨ W = ⊤) := by
        intro u
        obtain ⟨A, d, huA, _, hdf, hAd, hAc, hAexp, hirr⟩ :=
          exists_min_central_elem_inv hp hf1 hK u.1
        have hS_le_stab : S ≤ autStab A := by
          refine u.2.2.1.trans ?_
          rw [Subgroup.closure_le]
          rintro _ ⟨i, rfl⟩
          exact huA i
        let d' : Fin f := ⟨d - 1, by omega⟩
        have hd_eq : d'.val + 1 = d := by dsimp [d']; omega
        exact ⟨⟨d', ⟨A, hd_eq.symm ▸ hAd, hAc, hAexp, hS_le_stab⟩⟩, huA, hirr⟩
      choose labelOf hlabelOf using hex_A
      let FiberA (lbl : LabelA) := {u : ValidTuples p m K S // labelOf u = lbl}
      have hcard_AFib : ∀ lbl : LabelA,
          Nat.card (FiberA lbl) ≤
            (Nat.card S) ^ m *
              p ^ (C₁ * f * m + ((D₁ + 3) * (f - (lbl.1.val + 1)) ^ 2 +
                D₁ * (lbl.1.val + 1) ^ 2 + (lbl.1.val + 1) * (f - (lbl.1.val + 1)))) := by
        intro lbl
        let d_fin := lbl.1
        let A_sub := lbl.2
        let d := d_fin.val + 1
        have hd1 : 1 ≤ d := by omega
        have hdf : d ≤ f := by omega
        let a := f - d
        have ha_lt : a < f := by omega
        let A := A_sub.1
        have hAd : Nat.card A = p ^ d := A_sub.2.1
        have hAc : A ≤ Subgroup.center K := A_sub.2.2.1
        have hAexp : ∀ x : A, x ^ p = 1 := A_sub.2.2.2.1
        have hS_stab : S ≤ autStab A := A_sub.2.2.2.2
        let _ : A.Normal := normal_of_le_center hAc
        have hAcomm : IsMulCommutative A := comm_of_le_center hAc
        let B := autStab A
        let Q_grp : FiniteGrp.{0} := FiniteGrp.of (K ⧸ A)
        let V_grp : FiniteGrp.{0} := FiniteGrp.of A
        have hQcard : Nat.card Q_grp = p ^ a := by
          change Nat.card (K ⧸ A) = p ^ (f - d)
          have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup A
          rw [hK, hAd] at hmul
          have hsub : f = (f - d) + d := (Nat.sub_add_cancel hdf).symm
          rw [hsub, pow_add] at hmul
          exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul.symm
        have hVcard : Nat.card V_grp = p ^ d := hAd
        let π_Q : B →* MulAut Q_grp := quotientAut A
        let π_V : B →* MulAut V_grp := restrictAut A
        let π : B →* MulAut Q_grp × MulAut V_grp := π_Q.prod π_V
        obtain ⟨hUcomm, hUexp, hUcard, hpU⟩ :=
          stab_ker_props hp hdf hK A hAc hAd hAexp
        let S_B : Subgroup B := S.subgroupOf B
        have hSB_card : Nat.card S_B = Nat.card S :=
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe hS_stab).toEquiv
        have hpSB : IsPGroup p S_B := isPGroup_subgroupOf hpS
        let S_Q : Subgroup (MulAut Q_grp) := S_B.map π_Q
        have hpSQ : IsPGroup p S_Q := hpSB.map _
        let N : Subgroup B := S_B ⊓ π.ker
        have hSQ_N_le : Nat.card S_Q * Nat.card N ≤ Nat.card S := by
          let πQ_SB : S_B →* S_Q :=
            { toFun := fun s => ⟨π_Q s.1, ⟨s.1, s.2, rfl⟩⟩
              map_one' := by ext; simp
              map_mul' := fun x y => by ext; simp }
          have hsurj_SB : Function.Surjective πQ_SB := by
            rintro ⟨_, s, hs, rfl⟩
            exact ⟨⟨s, hs⟩, rfl⟩
          have hquot_eq : Nat.card (S_B ⧸ πQ_SB.ker) = Nat.card S_Q :=
            Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πQ_SB hsurj_SB).toEquiv
          have hN_le_ker : Nat.card N ≤ Nat.card πQ_SB.ker := by
            refine Nat.card_le_card_of_injective
              (fun x : N => (⟨⟨x.1, x.2.1⟩, Subtype.ext (congrArg Prod.fst x.2.2)⟩ : πQ_SB.ker)) ?_
            intro x y h
            exact Subtype.ext (congrArg (fun z : πQ_SB.ker => z.1.1) h)
          calc Nat.card S_Q * Nat.card N
              ≤ Nat.card (S_B ⧸ πQ_SB.ker) * Nat.card πQ_SB.ker := by
                rw [hquot_eq]
                exact Nat.mul_le_mul_left _ hN_le_ker
            _ = Nat.card S_B := (Subgroup.card_eq_card_quotient_mul_card_subgroup πQ_SB.ker).symm
            _ = Nat.card S := hSB_card
        let IrrV := {v : Fin m → MulAut V_grp //
          Group.IsSolvable (Subgroup.closure (Set.range v)) ∧
          ∀ W : Subgroup V_grp, (∀ i, W.map (v i).toMonoidHom = W) → W = ⊥ ∨ W = ⊤}
        let PairQV := ValidTuples p m Q_grp S_Q × IrrV
        have hhu_of : ∀ z : FiberA lbl,
            (∃ hu : ∀ i, z.1.1 i ∈ B,
              ∀ W : Subgroup V_grp,
                (∀ i, W.map (π_V ⟨z.1.1 i, hu i⟩).toMonoidHom = W) → W = ⊥ ∨ W = ⊤) := by
          intro z
          have h := hlabelOf z.1
          rwa [z.2] at h
        let pairOf (z : FiberA lbl) : PairQV := by
          let hu := (hhu_of z).choose
          let u_B : Fin m → B := fun i => ⟨z.1.1 i, hu i⟩
          let L_B : Subgroup B := Subgroup.closure (Set.range u_B)
          have hLB_map : L_B.map B.subtype = Subgroup.closure (Set.range z.1.1) := by
            rw [subgroup_map_closure]
            congr 1
            ext φ
            simp [u_B]
          have hLB_eq_sub : L_B = (Subgroup.closure (Set.range z.1.1)).subgroupOf B := by
            rw [← hLB_map]
            ext b
            simp [Subgroup.mem_subgroupOf, Subgroup.mem_map]
          have hLB_sol : Group.IsSolvable L_B := by
            let eLB := Subgroup.subgroupOfEquivOfLe (H := Subgroup.closure (Set.range z.1.1)) (K := B)
              (by rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact hu i)
            letI : Group.IsSolvable (Subgroup.closure (Set.range z.1.1)) := z.1.2.1
            have : Group.IsSolvable ((Subgroup.closure (Set.range z.1.1)).subgroupOf B) :=
              Group.isSolvable_of_surjective (f := eLB.symm.toMonoidHom) eLB.symm.surjective
            rwa [hLB_eq_sub]
          letI : Group.IsSolvable L_B := hLB_sol
          have hSB_le_LB : S_B ≤ L_B := by
            intro s hs
            rw [hLB_eq_sub]
            exact z.1.2.2.1 hs
          have hSB_idx : ¬ p ∣ (S_B.subgroupOf L_B).index := by
            let e1 : L_B ≃* Subgroup.closure (Set.range z.1.1) :=
              (MulEquiv.subgroupCongr hLB_eq_sub).trans
                (Subgroup.subgroupOfEquivOfLe
                  (by rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact hu i))
            have hmap_S : (S_B.subgroupOf L_B).map e1.toMonoidHom =
                S.subgroupOf (Subgroup.closure (Set.range z.1.1)) := by
              ext x
              simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, S_B]
              constructor
              · rintro ⟨y, hyS, rfl⟩
                exact hyS
              · intro hxS
                refine ⟨e1.symm x, ?_, by simp⟩
                have hval : (e1.symm x : L_B).1.1 = x.1 := rfl
                rwa [hval]
            have heq_idx : (S_B.subgroupOf L_B).index =
                (S.subgroupOf (Subgroup.closure (Set.range z.1.1))).index := by
              rw [← hmap_S]
              exact (index_eq_of_mulEquiv e1 (S_B.subgroupOf L_B)).symm
            rw [heq_idx]
            exact z.1.2.2.2
          let u_Q : Fin m → MulAut Q_grp := fun i => π_Q (u_B i)
          have hLQ_eq : Subgroup.closure (Set.range u_Q) = L_B.map π_Q := by
            rw [subgroup_map_closure]
            congr 1
            ext x
            simp [u_Q]
          have hu_Q_sol : Group.IsSolvable (Subgroup.closure (Set.range u_Q)) := by
            rw [hLQ_eq]
            let πQ_LB : L_B →* L_B.map π_Q :=
              { toFun := fun g => ⟨π_Q g.1, ⟨g.1, g.2, rfl⟩⟩
                map_one' := by ext; simp
                map_mul' := fun x y => by ext; simp }
            have hsurj : Function.Surjective πQ_LB := by
              rintro ⟨_, g, hg, rfl⟩
              exact ⟨⟨g, hg⟩, rfl⟩
            exact Group.isSolvable_of_surjective (f := πQ_LB) hsurj
          have hSQ_le : S_Q ≤ Subgroup.closure (Set.range u_Q) := by
            rw [hLQ_eq]
            exact Subgroup.map_mono hSB_le_LB
          have hSQ_idx : ¬ p ∣ (S_Q.subgroupOf (Subgroup.closure (Set.range u_Q))).index := by
            let πQ_LB : L_B →* Subgroup.closure (Set.range u_Q) :=
              { toFun := fun g => ⟨π_Q g.1, by rw [hLQ_eq]; exact ⟨g.1, g.2, rfl⟩⟩
                map_one' := by ext; simp
                map_mul' := fun x y => by ext; simp }
            have hsurj : Function.Surjective πQ_LB := by
              intro x
              have hx : x.1 ∈ L_B.map π_Q := hLQ_eq.le x.2
              obtain ⟨g, hg, hgx⟩ := hx
              exact ⟨⟨g, hg⟩, Subtype.ext hgx⟩
            have hmap_SQ : (S_B.subgroupOf L_B).map πQ_LB =
                S_Q.subgroupOf (Subgroup.closure (Set.range u_Q)) := by
              ext x
              simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, S_Q]
              constructor
              · rintro ⟨g, hgS, rfl⟩
                exact ⟨g.1, hgS, rfl⟩
              · rintro ⟨s, hsS, hsx⟩
                exact ⟨⟨s, hSB_le_LB hsS⟩, hsS, Subtype.ext hsx⟩
            rw [← hmap_SQ]
            exact not_dvd_index_map_of_surjective πQ_LB hsurj (S_B.subgroupOf L_B) hSB_idx
          let u_V : Fin m → MulAut V_grp := fun i => π_V (u_B i)
          have hLV_eq : Subgroup.closure (Set.range u_V) = L_B.map π_V := by
            rw [subgroup_map_closure]
            congr 1
            ext x
            simp [u_V]
          have hu_V_sol : Group.IsSolvable (Subgroup.closure (Set.range u_V)) := by
            rw [hLV_eq]
            let πV_LB : L_B →* L_B.map π_V :=
              { toFun := fun g => ⟨π_V g.1, ⟨g.1, g.2, rfl⟩⟩
                map_one' := by ext; simp
                map_mul' := fun x y => by ext; simp }
            have hsurj : Function.Surjective πV_LB := by
              rintro ⟨_, g, hg, rfl⟩
              exact ⟨⟨g, hg⟩, rfl⟩
            exact Group.isSolvable_of_surjective (f := πV_LB) hsurj
          exact (⟨u_Q, hu_Q_sol, hSQ_le, hSQ_idx⟩, ⟨u_V, hu_V_sol, (hhu_of z).choose_spec⟩)
        have hpair_fib : ∀ pqv : PairQV,
            Nat.card {z : FiberA lbl // pairOf z = pqv} ≤
              p ^ (d * a) * (Nat.card N) ^ m := by
          intro pqv
          let w : Fin m → MulAut Q_grp × MulAut V_grp := fun i => (pqv.1.1 i, pqv.2.1 i)
          let Lbar : Subgroup (MulAut Q_grp × MulAut V_grp) := Subgroup.closure (Set.range w)
          let LFib := {L : Subgroup B // L.map π = Lbar ∧ S_B ≤ L ∧ ¬ p ∣ (S_B.subgroupOf L).index}
          let hL_of : {z : FiberA lbl // pairOf z = pqv} → LFib := fun z => by
            let hu := (hhu_of z.1).choose
            let u_B : Fin m → B := fun i => ⟨z.1.1.1 i, hu i⟩
            let L_B : Subgroup B := Subgroup.closure (Set.range u_B)
            have hw_eq : ∀ i, π (u_B i) = w i := by
              intro i
              have hp1 : (pairOf z.1).1.1 i = pqv.1.1 i :=
                congrFun (congrArg (fun x : PairQV => x.1.1) z.2) i
              have hp2 : (pairOf z.1).2.1 i = pqv.2.1 i :=
                congrFun (congrArg (fun x : PairQV => x.2.1) z.2) i
              exact Prod.ext hp1 hp2
            have hmap_Lbar : L_B.map π = Lbar := by
              rw [subgroup_map_closure]
              congr 1
              ext x
              simp only [Set.mem_image, Set.mem_range, w]
              constructor
              · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
                exact ⟨i, (hw_eq i).symm⟩
              · rintro ⟨i, rfl⟩
                exact ⟨u_B i, ⟨i, rfl⟩, hw_eq i⟩
            have hLB_eq_sub : L_B = (Subgroup.closure (Set.range z.1.1.1)).subgroupOf B := by
              have hLB_map : L_B.map B.subtype = Subgroup.closure (Set.range z.1.1.1) := by
                rw [subgroup_map_closure]
                congr 1
                ext φ
                simp [u_B]
              rw [← hLB_map]
              ext b
              simp [Subgroup.mem_subgroupOf, Subgroup.mem_map]
            have hSB_le : S_B ≤ L_B := fun s hs => by
              rw [hLB_eq_sub]
              exact z.1.1.2.2.1 hs
            have hSB_idx : ¬ p ∣ (S_B.subgroupOf L_B).index := by
              let e1 : L_B ≃* Subgroup.closure (Set.range z.1.1.1) :=
                (MulEquiv.subgroupCongr hLB_eq_sub).trans
                  (Subgroup.subgroupOfEquivOfLe
                    (by rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact hu i))
              have hmap_S : (S_B.subgroupOf L_B).map e1.toMonoidHom =
                  S.subgroupOf (Subgroup.closure (Set.range z.1.1.1)) := by
                ext x
                simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, S_B]
                constructor
                · rintro ⟨y, hyS, rfl⟩
                  exact hyS
                · intro hxS
                  refine ⟨e1.symm x, ?_, by simp⟩
                  have hval : (e1.symm x : L_B).1.1 = x.1 := rfl
                  rwa [hval]
              have heq_idx : (S_B.subgroupOf L_B).index =
                  (S.subgroupOf (Subgroup.closure (Set.range z.1.1.1))).index := by
                rw [← hmap_S]
                exact (index_eq_of_mulEquiv e1 (S_B.subgroupOf L_B)).symm
              rw [heq_idx]
              exact z.1.1.2.2.2
            exact ⟨L_B, hmap_Lbar, hSB_le, hSB_idx⟩
          have hsub_fib : ∀ L : LFib,
              Nat.card {z : {z : FiberA lbl // pairOf z = pqv} // hL_of z = L} ≤
                (Nat.card N) ^ m := by
            intro L
            let ZSub := {z : {z : FiberA lbl // pairOf z = pqv} // hL_of z = L}
            by_cases hz0 : Nonempty ZSub
            swap
            · have hemp : IsEmpty ZSub := ⟨fun x => hz0 ⟨x⟩⟩
              rw [Nat.card_eq_zero.mpr (.inl hemp)]
              exact Nat.zero_le _
            let z₀ := Classical.choice hz0
            have hLU_N : L.1 ⊓ π.ker = N := by
              apply le_antisymm
              · intro x hx
                have hpSL : IsPGroup p (S_B.subgroupOf L.1) := isPGroup_subgroupOf hpSB
                let sylL := sylow_of_pGroup_not_dvd_index (S_B.subgroupOf L.1) hpSL L.2.2.2
                let KL : Subgroup L.1 := (L.1 ⊓ π.ker).subgroupOf L.1
                have hKL_norm : KL.Normal :=
                  ⟨fun k hk g => ⟨(g * k * g⁻¹ : L.1).2,
                    (inferInstance : π.ker.Normal).conj_mem k.1 hk.2 g.1⟩⟩
                have hpKL : IsPGroup p KL := by
                  have hpLU : IsPGroup p ↥(L.1 ⊓ π.ker) :=
                    isPGroup_of_injective
                      (Subgroup.inclusion (inf_le_right : L.1 ⊓ π.ker ≤ π.ker))
                      (Subgroup.inclusion_injective _) hpU
                  exact isPGroup_subgroupOf hpLU
                have hle_syl : KL ≤ sylL.toSubgroup := hpKL.le_sylow_of_normal sylL
                have hxKL : (⟨x, hx.1⟩ : L.1) ∈ KL := hx
                have hxS : x ∈ S_B := hle_syl hxKL
                exact ⟨hxS, hx.2⟩
              · exact inf_le_inf_right _ L.2.2.1
            let bOf (z : ZSub) (i : Fin m) : B := ⟨z.1.1.1.1 i, (hhu_of z.1.1).choose i⟩
            have hu_mem_L : ∀ (z : ZSub) (i : Fin m), bOf z i ∈ L.1 := by
              intro z i
              rw [← congrArg Subtype.val z.2]
              exact Subgroup.subset_closure ⟨i, rfl⟩
            have hπ_u_eq : ∀ (z : ZSub) (i : Fin m), π (bOf z i) = w i := by
              intro z i
              have hp1 : (pairOf z.1.1).1.1 i = pqv.1.1 i :=
                congrFun (congrArg (fun x : PairQV => x.1.1) z.1.2) i
              have hp2 : (pairOf z.1.1).2.1 i = pqv.2.1 i :=
                congrFun (congrArg (fun x : PairQV => x.2.1) z.1.2) i
              exact Prod.ext hp1 hp2
            let codeZ (z : ZSub) (i : Fin m) : N :=
              ⟨bOf z i * (bOf z₀ i)⁻¹, by
                rw [← hLU_N]
                refine ⟨L.1.mul_mem (hu_mem_L z i) (L.1.inv_mem (hu_mem_L z₀ i)), ?_⟩
                change π (bOf z i * (bOf z₀ i)⁻¹) = 1
                rw [map_mul, map_inv, hπ_u_eq z i, hπ_u_eq z₀ i, mul_inv_cancel]⟩
            have hinjZ : Function.Injective codeZ := by
              intro z₁ z₂ hc
              apply Subtype.ext
              apply Subtype.ext
              apply Subtype.ext
              apply Subtype.ext
              funext i
              have hi := congrArg (fun x : N => x.1.1) (congrFun hc i)
              change z₁.1.1.1.1 i * (z₀.1.1.1.1 i)⁻¹ = z₂.1.1.1.1 i * (z₀.1.1.1.1 i)⁻¹ at hi
              exact mul_right_cancel hi
            calc Nat.card ZSub
                ≤ Nat.card (Fin m → N) := Nat.card_le_card_of_injective codeZ hinjZ
              _ = (Nat.card N) ^ m := by simp [Nat.card_fun]
          let _ : Finite B := inferInstance
          let _ : Finite (Subgroup B) :=
            Finite.of_injective (fun L : Subgroup B => (L : Set B)) SetLike.coe_injective
          let _ : Finite LFib := Finite.of_injective Subtype.val Subtype.val_injective
          let _ : Finite (FiberA lbl) := Finite.of_injective Subtype.val Subtype.val_injective
          let _ : Finite {z : FiberA lbl // pairOf z = pqv} :=
            Finite.of_injective Subtype.val Subtype.val_injective
          calc Nat.card {z : FiberA lbl // pairOf z = pqv}
              ≤ Nat.card LFib * (Nat.card N) ^ m := card_le_mul_of_fiber_le hL_of _ hsub_fib
            _ ≤ Nat.card π.ker * (Nat.card N) ^ m :=
                Nat.mul_le_mul_right _ (subgroup_lifts_card_le hp π hUcomm hUexp hpU S_B hpSB Lbar)
            _ ≤ p ^ (d * a) * (Nat.card N) ^ m := Nat.mul_le_mul_right _ hUcard
        let _ : Finite (MulAut Q_grp) :=
          Finite.of_injective (fun φ : MulAut Q_grp => (φ : Q_grp → Q_grp)) DFunLike.coe_injective
        let _ : Finite (MulAut V_grp) :=
          Finite.of_injective (fun φ : MulAut V_grp => (φ : V_grp → V_grp)) DFunLike.coe_injective
        let _ : Finite (ValidTuples p m Q_grp S_Q) :=
          Finite.of_injective Subtype.val Subtype.val_injective
        let _ : Finite IrrV := Finite.of_injective Subtype.val Subtype.val_injective
        let _ : Finite PairQV := inferInstance
        let _ : Finite (FiberA lbl) := Finite.of_injective Subtype.val Subtype.val_injective
        have hPair_card : Nat.card PairQV ≤
            ((Nat.card S_Q) ^ m * p ^ (C₁ * a * m + (D₁ + 3) * a ^ 2)) *
              p ^ (C₁ * d * m + D₁ * d ^ 2) := by
          rw [Nat.card_prod]
          exact Nat.mul_le_mul (ih a ha_lt Q_grp S_Q hQcard hpSQ)
            (h1 d hd1 V_grp hVcard hAcomm hAexp)
        calc Nat.card (FiberA lbl)
            ≤ Nat.card PairQV * (p ^ (d * a) * (Nat.card N) ^ m) :=
              card_le_mul_of_fiber_le pairOf _ hpair_fib
          _ ≤ (((Nat.card S_Q) ^ m * p ^ (C₁ * a * m + (D₁ + 3) * a ^ 2)) *
                p ^ (C₁ * d * m + D₁ * d ^ 2)) * (p ^ (d * a) * (Nat.card N) ^ m) :=
              Nat.mul_le_mul_right _ hPair_card
          _ = (Nat.card S_Q * Nat.card N) ^ m *
                (p ^ (C₁ * a * m + (D₁ + 3) * a ^ 2) *
                  p ^ (C₁ * d * m + D₁ * d ^ 2) * p ^ (d * a)) := by
              rw [mul_pow]
              ring
          _ ≤ (Nat.card S) ^ m *
                p ^ (C₁ * f * m + ((D₁ + 3) * a ^ 2 + D₁ * d ^ 2 + d * a)) := by
              refine Nat.mul_le_mul (Nat.pow_le_pow_left hSQ_N_le m) ?_
              rw [← pow_add, ← pow_add]
              apply Nat.pow_le_pow_right hp.pos
              have hf_eq : a + d = f := Nat.sub_add_cancel hdf
              have hlin : C₁ * a * m + C₁ * d * m = C₁ * f * m := by
                calc C₁ * a * m + C₁ * d * m = C₁ * (a + d) * m := by ring
                  _ = C₁ * f * m := by rw [hf_eq]
              linarith
      let _ : Finite (Subgroup K) :=
        Finite.of_injective (fun A : Subgroup K => (A : Set K)) SetLike.coe_injective
      let _ : ∀ d : Fin f, Finite (SubCentral d) := fun _ =>
        Finite.of_injective Subtype.val Subtype.val_injective
      let _ : ∀ d : Fin f, Fintype (SubCentral d) := fun _ => Fintype.ofFinite _
      let _ : Fintype LabelA := Sigma.instFintype
      have hSub_card : ∀ d : Fin f, Nat.card (SubCentral d) ≤ p ^ (f * (d.val + 1)) := by
        intro d
        let f_sub : SubCentral d → {A : Subgroup K // Nat.card A = p ^ (d.val + 1)} :=
          fun A => ⟨A.1, A.2.1⟩
        have hinj : Function.Injective f_sub := fun x y h =>
          Subtype.ext (congrArg (Subtype.val : {A : Subgroup K // Nat.card A = p ^ (d.val + 1)} → Subgroup K) h)
        calc Nat.card (SubCentral d)
            ≤ Nat.card {A : Subgroup K // Nat.card A = p ^ (d.val + 1)} :=
              Nat.card_le_card_of_injective f_sub hinj
          _ ≤ (Nat.card K) ^ (d.val + 1) := card_subgroups_prime_pow_le K hp
          _ = p ^ (f * (d.val + 1)) := by rw [hK, ← pow_mul]
      have hd_bound : ∀ d_fin : Fin f,
          ∑ A : SubCentral d_fin, Nat.card (FiberA ⟨d_fin, A⟩) ≤
            (Nat.card S) ^ m * p ^ (C₁ * f * m + ((D₁ + 3) * f ^ 2 - f)) := by
        intro d_fin
        let d := d_fin.val + 1
        have hd1 : 1 ≤ d := by omega
        have hdf : d ≤ f := by omega
        let a := f - d
        have hf_eq : a + d = f := Nat.sub_add_cancel hdf
        have hexp_le : (D₁ + 3) * a ^ 2 + D₁ * d ^ 2 + d * a + f * d ≤
            (D₁ + 3) * f ^ 2 - f := by
          have had : a ≤ a * d := Nat.le_mul_of_pos_right a hd1
          have hdd : d ≤ d ^ 2 := by nlinarith
          have hmain : (D₁ + 3) * a ^ 2 + D₁ * d ^ 2 + d * a + (a + d) * d + (a + d) ≤
              (D₁ + 3) * (a + d) ^ 2 := by nlinarith
          rw [hf_eq] at hmain
          omega
        calc ∑ A : SubCentral d_fin, Nat.card (FiberA ⟨d_fin, A⟩)
            ≤ ∑ _A : SubCentral d_fin,
                (Nat.card S) ^ m *
                  p ^ (C₁ * f * m + ((D₁ + 3) * a ^ 2 + D₁ * d ^ 2 + d * a)) :=
              Finset.sum_le_sum fun A _ => hcard_AFib ⟨d_fin, A⟩
          _ = Nat.card (SubCentral d_fin) *
                ((Nat.card S) ^ m *
                  p ^ (C₁ * f * m + ((D₁ + 3) * a ^ 2 + D₁ * d ^ 2 + d * a))) := by
              rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
          _ ≤ p ^ (f * d) *
                ((Nat.card S) ^ m *
                  p ^ (C₁ * f * m + ((D₁ + 3) * a ^ 2 + D₁ * d ^ 2 + d * a))) :=
              Nat.mul_le_mul_right _ (hSub_card d_fin)
          _ = (Nat.card S) ^ m *
                p ^ (C₁ * f * m + ((D₁ + 3) * a ^ 2 + D₁ * d ^ 2 + d * a + f * d)) := by
              rw [← mul_assoc, mul_comm (p ^ (f * d)), mul_assoc, ← pow_add]
              ring_nf
          _ ≤ (Nat.card S) ^ m * p ^ (C₁ * f * m + ((D₁ + 3) * f ^ 2 - f)) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos (by omega))
      have hf_le_3f2 : f ≤ (D₁ + 3) * f ^ 2 := by nlinarith
      calc Nat.card (ValidTuples p m K S)
          = ∑ lbl : LabelA, Nat.card (FiberA lbl) := card_eq_sum_fibers labelOf
        _ = ∑ d_fin : Fin f, ∑ A : SubCentral d_fin, Nat.card (FiberA ⟨d_fin, A⟩) :=
            Fintype.sum_sigma (f := fun lbl : LabelA => Nat.card (FiberA lbl))
        _ ≤ ∑ _d_fin : Fin f,
              (Nat.card S) ^ m * p ^ (C₁ * f * m + ((D₁ + 3) * f ^ 2 - f)) :=
            Finset.sum_le_sum fun d_fin _ => hd_bound d_fin
        _ = f * ((Nat.card S) ^ m * p ^ (C₁ * f * m + ((D₁ + 3) * f ^ 2 - f))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ p ^ f * ((Nat.card S) ^ m * p ^ (C₁ * f * m + ((D₁ + 3) * f ^ 2 - f))) :=
            Nat.mul_le_mul_right _ (f_le_pow_prime f p hp)
        _ = (Nat.card S) ^ m * p ^ (f + (C₁ * f * m + ((D₁ + 3) * f ^ 2 - f))) := by
            rw [← mul_assoc, mul_comm (p ^ f), mul_assoc, ← pow_add]
        _ = (Nat.card S) ^ m * p ^ (C₁ * f * m + (D₁ + 3) * f ^ 2) := by
            congr 2
            omega

end OMA.PGroupAutTuple

lemma step_H2 :
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨C₁, D₁, h1⟩
  refine ⟨C₁ + 1, D₁ + 3, fun p f e m hp hfe hm K S hK hSdvd => ?_⟩
  obtain ⟨s_exp, _, hs_card⟩ := (Nat.dvd_prime_pow hp).mp hSdvd
  have hpS : IsPGroup p S := IsPGroup.of_card hs_card
  have hS_le : Nat.card S ≤ p ^ e := Nat.le_of_dvd (Nat.pow_pos hp.pos) hSdvd
  have hind := OMA.PGroupAutTuple.aut_tuples_bound_ind hp hm
    (fun d hd => h1 p d m hp hd hm) f K S hK hpS
  calc Nat.card (OMA.PGroupAutTuple.ValidTuples p m K S)
      ≤ (Nat.card S) ^ m * p ^ (C₁ * f * m + (D₁ + 3) * f ^ 2) := hind
    _ ≤ (p ^ e) ^ m * p ^ (C₁ * e * m + (D₁ + 3) * e ^ 2) := by
        refine Nat.mul_le_mul (Nat.pow_le_pow_left hS_le m) (Nat.pow_le_pow_right hp.pos ?_)
        have hfm : C₁ * f * m ≤ C₁ * e * m :=
          Nat.mul_le_mul_right m (Nat.mul_le_mul_left C₁ hfe)
        have hf2 : (D₁ + 3) * f ^ 2 ≤ (D₁ + 3) * e ^ 2 :=
          Nat.mul_le_mul_left (D₁ + 3) (Nat.pow_le_pow_left hfe 2)
        omega
    _ = p ^ ((C₁ + 1) * e * m + (D₁ + 3) * e ^ 2) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        ring
end Child2

section Child3

/-
Proof of `Erdos1160.erdos_1160.variants.sum.R3.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3`:
Assuming the `p`-group automorphism tuple bound (`H2`), we prove Pyber's prescribed-Sylow
enumeration bound for `(μ(n) + 1)`-generated finite solvable groups of order `n` admitting a
self-centralizing normal nilpotent subgroup `F`.
-/

open scoped BigOperators Pointwise
open Finset Erdos1160 CategoryTheory

namespace OMA.SolvableNilpotentAssembly

section Cohomology

variable {Q M : Type*} [Group Q] [AddCommGroup M] [DistribMulAction Q M]

private def d₁ (b : Q → Q → M) (x y z : Q) : M := b y z - b x z + b x y

private def d₂ (c : Q → Q → Q → M) (w x y z : Q) : M :=
  c x y z - c w y z + c w x z - c w x y

private theorem extend_primitive (P : Subgroup Q) (c : Q → Q → Q → M)
    (equiv_c : ∀ g x y z, c (g * x) (g * y) (g * z) = g • c x y z)
    (closed : ∀ w x y z, d₂ c w x y z = 0)
    (b : P → P → M)
    (equiv_b : ∀ (g x y : P), b (g * x) (g * y) = (g : Q) • b x y)
    (primitive : ∀ x y z : P, d₁ b x y z = c x y z) :
    ∃ B : Q → Q → M,
      (∀ (g : P) (x y : Q), B (g * x) (g * y) = (g : Q) • B x y) ∧
      (∀ x y z, d₁ B x y z = c x y z) := by
  classical
  let r (x : Q) : P := ⟨x * (QuotientGroup.mk x⁻¹ : Q ⧸ P).out, by
    have h := (QuotientGroup.out_eq' (QuotientGroup.mk x⁻¹ : Q ⧸ P)).symm
    simpa only [inv_inv] using QuotientGroup.eq.mp h⟩
  have equiv_r (g : P) (x : Q) : r ((g : Q) * x) = g * r x := by
    apply Subtype.ext
    have hq : (QuotientGroup.mk ((g : Q) * x)⁻¹ : Q ⧸ P) = QuotientGroup.mk x⁻¹ := by
      apply QuotientGroup.eq.mpr
      simp [mul_assoc, g.property]
    change ((g : Q) * x) * (QuotientGroup.mk ((g : Q) * x)⁻¹ : Q ⧸ P).out =
      (g : Q) * (x * (QuotientGroup.mk x⁻¹ : Q ⧸ P).out)
    rw [hq, mul_assoc]
  let B (x y : Q) := b (r x) (r y) + c (r x) x y - c (r x) (r y) y
  refine ⟨B, ?_, ?_⟩
  · intro g x y
    simp only [B, equiv_r, equiv_b, Subgroup.coe_mul, equiv_c, smul_add, smul_sub]
  · intro x y z
    have h₁ := closed (r x) x y z
    have h₂ := closed (r x) (r y) y z
    have h₃ := closed (r x) (r y) (r z) z
    have h₄ := primitive (r x) (r y) (r z)
    unfold d₂ at h₁ h₂ h₃
    unfold d₁ at h₄ ⊢
    change B y z - B x z + B x y = _
    calc
      _ = (b (r y) (r z) - b (r x) (r z) + b (r x) (r y)) +
          (c x y z - c (r x) (r y) (r z)) -
          (c x y z - c (r x) y z + c (r x) x z - c (r x) x y) +
          (c (r y) y z - c (r x) y z + c (r x) (r y) z - c (r x) (r y) y) -
          (c (r y) (r z) z - c (r x) (r z) z + c (r x) (r y) z -
            c (r x) (r y) (r z)) := by dsimp [B]; abel
      _ = _ := by rw [h₁, h₂, h₃, h₄]; abel

private theorem average_primitive (P : Subgroup Q) [Fintype (Q ⧸ P)] (c : Q → Q → Q → M)
    (equiv_c : ∀ g x y z, c (g * x) (g * y) (g * z) = g • c x y z)
    (b : Q → Q → M)
    (equiv_b : ∀ (g : P) (x y : Q), b (g * x) (g * y) = (g : Q) • b x y)
    (primitive : ∀ x y z, d₁ b x y z = c x y z) :
    ∃ B : Q → Q → M,
      (∀ (g x y : Q), B (g * x) (g * y) = g • B x y) ∧
      (∀ x y z, d₁ B x y z = Fintype.card (Q ⧸ P) • c x y z) := by
  classical
  let t (g x y : Q) := g • b (g⁻¹ * x) (g⁻¹ * y)
  let f (q : Q ⧸ P) (x y : Q) := t q.out x y
  have ht (g h x y : Q) : t (g * h) (g * x) (g * y) = g • t h x y := by
    simp [t, mul_smul, mul_assoc]
  have hf (g x y : Q) : f (QuotientGroup.mk g) x y = t g x y := by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (s := P) g
    change t (QuotientGroup.mk g : Q ⧸ P).out x y = _
    rw [hh]
    simp only [t, mul_inv_rev, mul_assoc, mul_smul]
    exact congrArg (g • ·) (by
      have h' := equiv_b h⁻¹ (g⁻¹ * x) (g⁻¹ * y)
      change b ((h : Q)⁻¹ * (g⁻¹ * x)) ((h : Q)⁻¹ * (g⁻¹ * y)) =
        (h : Q)⁻¹ • b (g⁻¹ * x) (g⁻¹ * y) at h'
      rw [h']
      simp)
  let B (x y : Q) := ∑ q : Q ⧸ P, f q x y
  refine ⟨B, ?_, ?_⟩
  · intro g x y
    have transport (q : Q ⧸ P) : f (g • q) (g * x) (g * y) = g • f q x y := by
      induction q using Quotient.inductionOn' with
      | _ h =>
        change f (QuotientGroup.mk (g * h)) (g * x) (g * y) = g • f (QuotientGroup.mk h) x y
        rw [hf, hf, ht]
    calc
      B (g * x) (g * y) = ∑ q : Q ⧸ P, f (g • q) (g * x) (g * y) :=
        (Equiv.sum_comp (MulAction.toPerm g : (Q ⧸ P) ≃ (Q ⧸ P))
          (fun q => f q (g * x) (g * y))).symm
      _ = g • B x y := by simp only [transport, B, Finset.smul_sum]
  · intro x y z
    unfold d₁
    change (∑ q : Q ⧸ P, f q y z) - (∑ q : Q ⧸ P, f q x z) +
      (∑ q : Q ⧸ P, f q x y) = _
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have local_eq (q : Q ⧸ P) : f q y z - f q x z + f q x y = c x y z := by
      change t q.out y z - t q.out x z + t q.out x y = _
      simp only [t, ← smul_sub, ← smul_add]
      rw [← d₁, primitive, ← equiv_c]
      simp
    simp [local_eq]

private theorem primitive_of_restriction (P : Subgroup Q) [Fintype (Q ⧸ P)]
    (index_invertible : Function.Bijective (fun z : M => Fintype.card (Q ⧸ P) • z))
    (c : Q → Q → Q → M)
    (equiv_c : ∀ g x y z, c (g * x) (g * y) (g * z) = g • c x y z)
    (closed : ∀ w x y z, d₂ c w x y z = 0)
    (b : P → P → M)
    (equiv_b : ∀ (g x y : P), b (g * x) (g * y) = (g : Q) • b x y)
    (primitive : ∀ x y z : P, d₁ b x y z = c x y z) :
    ∃ B : Q → Q → M,
      (∀ (g x y : Q), B (g * x) (g * y) = g • B x y) ∧
      (∀ x y z, d₁ B x y z = c x y z) := by
  classical
  let k := Fintype.card (Q ⧸ P)
  obtain ⟨B₀, eq₀, pr₀⟩ := extend_primitive P c equiv_c closed b equiv_b primitive
  obtain ⟨B, equiv_B, primitive_B⟩ := average_primitive P c equiv_c B₀ eq₀ pr₀
  have preimage (x y : Q) : ∃ m : M, k • m = B x y := index_invertible.2 (B x y)
  choose A hA using preimage
  refine ⟨A, ?_, ?_⟩
  · intro g x y
    apply index_invertible.1
    change k • A (g * x) (g * y) = k • (g • A x y)
    rw [hA, smul_comm k g, hA, equiv_B]
  · intro x y z
    apply index_invertible.1
    change k • (A y z - A x z + A x y) = k • c x y z
    rw [nsmul_add, nsmul_sub, hA, hA, hA]
    exact primitive_B x y z

theorem two_cocycles_equiv_of_restriction (P : Subgroup Q) [Fintype (Q ⧸ P)]
    (index_invertible : Function.Bijective (fun z : M => Fintype.card (Q ⧸ P) • z))
    (c₁ c₂ : Q → Q → M)
    (closed₁ : ∀ x y z, x • c₁ y z - c₁ (x * y) z + c₁ x (y * z) - c₁ x y = 0)
    (closed₂ : ∀ x y z, x • c₂ y z - c₂ (x * y) z + c₂ x (y * z) - c₂ x y = 0)
    (b : P → M)
    (same : ∀ x y : P, (x : Q) • b y - b (x * y) + b x = c₁ x y - c₂ x y) :
    ∃ B : Q → M, ∀ x y, x • B y - B (x * y) + B x = c₁ x y - c₂ x y := by
  let c (x y : Q) := c₁ x y - c₂ x y
  have cocycle : ∀ x y z, x • c y z - c (x * y) z + c x (y * z) - c x y = 0 := by
    intro x y z
    simp only [c, smul_sub]
    calc
      _ = (x • c₁ y z - c₁ (x * y) z + c₁ x (y * z) - c₁ x y) -
          (x • c₂ y z - c₂ (x * y) z + c₂ x (y * z) - c₂ x y) := by abel
      _ = 0 := by rw [closed₁, closed₂, sub_zero]
  let C (x y z : Q) := x • c (x⁻¹ * y) (y⁻¹ * z)
  let bP (x y : P) := (x : Q) • b (x⁻¹ * y)
  have equiv_C (g x y z : Q) : C (g * x) (g * y) (g * z) = g • C x y z := by
    simp [C, mul_assoc, mul_smul]
  have closed_C (w x y z : Q) : d₂ C w x y z = 0 := by
    have h := congrArg (w • ·) (cocycle (w⁻¹ * x) (x⁻¹ * y) (y⁻¹ * z))
    simpa [d₂, C, smul_sub, smul_add, ← mul_smul, mul_assoc] using h
  have equiv_bP (g x y : P) : bP (g * x) (g * y) = (g : Q) • bP x y := by
    simp [bP, Subgroup.coe_mul, mul_assoc, mul_smul]
  have primitive_bP (x y z : P) : d₁ bP x y z = C x y z := by
    have h := congrArg ((x : Q) • ·) (same (x⁻¹ * y) (y⁻¹ * z))
    simpa [d₁, C, c, bP, Subgroup.coe_mul, smul_sub, smul_add, ← mul_smul, mul_assoc] using h
  obtain ⟨B, equiv_B, hB⟩ := primitive_of_restriction P index_invertible C equiv_C closed_C
    bP equiv_bP primitive_bP
  refine ⟨B 1, fun x y => ?_⟩
  have h := hB 1 x (x * y)
  have hxy : B x (x * y) = x • B 1 y := by simpa using equiv_B x 1 y
  simpa [d₁, C, c, hxy] using h

omit [DistribMulAction Q M] in
def normalForm {X : Type*} [Group X] (S : GroupExtension (Multiplicative M) X Q)
    (σ : S.Section) (a : M × Q) : X :=
  S.inl (Multiplicative.ofAdd a.1) * σ a.2

omit [DistribMulAction Q M] in
theorem normalForm_bijective {X : Type*} [Group X] (S : GroupExtension (Multiplicative M) X Q)
    (σ : S.Section) : Function.Bijective (normalForm S σ) := by
  constructor
  · rintro ⟨a, g⟩ ⟨b, h⟩ eq
    have eq' := congrArg S.rightHom eq
    have hg : g = h := by simpa [normalForm] using eq'
    subst h
    have ab : S.inl (Multiplicative.ofAdd a) = S.inl (Multiplicative.ofAdd b) :=
      mul_right_cancel eq
    exact Prod.ext (congrArg Multiplicative.toAdd (S.inl_injective ab)) rfl
  · intro x
    have mem : x * (σ (S.rightHom x))⁻¹ ∈ S.inl.range := by
      simp [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
    obtain ⟨a, ha⟩ := mem
    exact ⟨(a.toAdd, S.rightHom x), by simp [normalForm, ha]⟩

omit [DistribMulAction Q M] in
lemma exists_normalForm_eq_of_rightHom {X : Type*} [Group X]
    (S : GroupExtension (Multiplicative M) X Q) (σ : S.Section)
    (x : X) (q : Q) (hq : S.rightHom x = q) :
    ∃ d : M, x = normalForm S σ (d, q) := by
  obtain ⟨⟨d, q'⟩, hd⟩ := (normalForm_bijective S σ).2 x
  have hq' : q' = q := by
    have h := congrArg S.rightHom hd
    simpa [normalForm, hq] using h
  subst hq'
  exact ⟨d, hd.symm⟩

omit [DistribMulAction Q M] in
noncomputable def factorSet {X : Type*} [Group X] (S : GroupExtension (Multiplicative M) X Q)
    (σ : S.Section) (g h : Q) : M :=
  (Classical.choose (σ.mul_mul_mul_inv_mem_range_inl g h)).toAdd

omit [DistribMulAction Q M] in
theorem factorSet_spec {X : Type*} [Group X] (S : GroupExtension (Multiplicative M) X Q)
    (σ : S.Section) (g h : Q) :
    S.inl (Multiplicative.ofAdd (factorSet S σ g h)) * σ (g * h) = σ g * σ h := by
  have h₀ := Classical.choose_spec (σ.mul_mul_mul_inv_mem_range_inl g h)
  change S.inl (Multiplicative.ofAdd (factorSet S σ g h)) = _ at h₀
  simp [h₀]

theorem normalForm_mul {X : Type*} [Group X] (S : GroupExtension (Multiplicative M) X Q)
    (σ : S.Section)
    (action : ∀ g a, σ g * S.inl (Multiplicative.ofAdd a) =
      S.inl (Multiplicative.ofAdd (g • a)) * σ g)
    (a b : M) (g h : Q) :
    normalForm S σ (a, g) * normalForm S σ (b, h) =
      normalForm S σ (a + g • b + factorSet S σ g h, g * h) := by
  change (S.inl (Multiplicative.ofAdd a) * σ g) *
    (S.inl (Multiplicative.ofAdd b) * σ h) = _
  calc
    _ = S.inl (Multiplicative.ofAdd a) * (σ g * S.inl (Multiplicative.ofAdd b)) * σ h := by
      simp [mul_assoc]
    _ = (S.inl (Multiplicative.ofAdd a) * S.inl (Multiplicative.ofAdd (g • b))) *
        (σ g * σ h) := by rw [action]; simp [mul_assoc]
    _ = _ := by
      rw [← factorSet_spec S σ]
      unfold normalForm
      rw [← mul_assoc (S.inl (Multiplicative.ofAdd a) *
        S.inl (Multiplicative.ofAdd (g • b))), ← map_mul, ← map_mul]
      rfl

theorem factorSet_cocycle {X : Type*} [Group X] (S : GroupExtension (Multiplicative M) X Q)
    (σ : S.Section)
    (action : ∀ g a, σ g * S.inl (Multiplicative.ofAdd a) =
      S.inl (Multiplicative.ofAdd (g • a)) * σ g) (x y z : Q) :
    x • factorSet S σ y z - factorSet S σ (x * y) z +
      factorSet S σ x (y * z) - factorSet S σ x y = 0 := by
  have eq := mul_assoc (normalForm S σ (0, x)) (normalForm S σ (0, y)) (normalForm S σ (0, z))
  simp only [normalForm_mul S σ action, smul_zero, zero_add, add_zero] at eq
  have h := congrArg Prod.fst ((normalForm_bijective S σ).1 eq)
  calc
    _ = (x • factorSet S σ y z + factorSet S σ x (y * z)) -
        (factorSet S σ x y + factorSet S σ (x * y) z) := by abel
    _ = 0 := sub_eq_zero.mpr h.symm

theorem mulEquiv_of_global_coboundary {X Y : Type*} [Group X] [Group Y]
    (S : GroupExtension (Multiplicative M) X Q) (σ : S.Section)
    (T : GroupExtension (Multiplicative M) Y Q) (τ : T.Section)
    (actionS : ∀ g a, σ g * S.inl (Multiplicative.ofAdd a) =
      S.inl (Multiplicative.ofAdd (g • a)) * σ g)
    (actionT : ∀ g a, τ g * T.inl (Multiplicative.ofAdd a) =
      T.inl (Multiplicative.ofAdd (g • a)) * τ g)
    (B : Q → M)
    (hB : ∀ g h, g • B h - B (g * h) + B g = factorSet S σ g h - factorSet T τ g h) :
    Nonempty (X ≃* Y) := by
  let coordX := (Equiv.ofBijective (normalForm S σ) (normalForm_bijective S σ)).symm
  let coordY := (Equiv.ofBijective (normalForm T τ) (normalForm_bijective T τ)).symm
  have mulX : ∀ x y : X, coordX (x * y) =
      ((coordX x).1 + (coordX x).2 • (coordX y).1 + factorSet S σ (coordX x).2 (coordX y).2,
        (coordX x).2 * (coordX y).2) := by
    intro x y
    apply coordX.symm.injective
    rw [Equiv.symm_apply_apply]
    change x * y = normalForm S σ _
    rw [← normalForm_mul S σ actionS]
    exact congrArg₂ (· * ·) (coordX.symm_apply_apply x).symm (coordX.symm_apply_apply y).symm
  have mulY : ∀ x y : Y, coordY (x * y) =
      ((coordY x).1 + (coordY x).2 • (coordY y).1 + factorSet T τ (coordY x).2 (coordY y).2,
        (coordY x).2 * (coordY y).2) := by
    intro x y
    apply coordY.symm.injective
    rw [Equiv.symm_apply_apply]
    change x * y = normalForm T τ _
    rw [← normalForm_mul T τ actionT]
    exact congrArg₂ (· * ·) (coordY.symm_apply_apply x).symm (coordY.symm_apply_apply y).symm
  let shift : (M × Q) ≃ (M × Q) :=
    { toFun := fun x => (x.1 + B x.2, x.2)
      invFun := fun x => (x.1 - B x.2, x.2)
      left_inv := fun ⟨_, _⟩ => by simp
      right_inv := fun ⟨_, _⟩ => by simp }
  let e := coordX.trans (shift.trans coordY.symm)
  refine ⟨{ toEquiv := e, map_mul' := ?_ }⟩
  intro x y
  apply coordY.injective
  change coordY (e (x * y)) = coordY (e x * e y)
  rw [mulY]
  simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply, mulX, shift, Equiv.coe_fn_mk]
  congr 1
  rw [smul_add]
  have h := hB (coordX x).2 (coordX y).2
  have hc : factorSet S σ (coordX x).2 (coordX y).2 =
      (coordX x).2 • B (coordX y).2 - B ((coordX x).2 * (coordX y).2) +
        B (coordX x).2 + factorSet T τ (coordX x).2 (coordX y).2 := by
    rw [h, sub_add_cancel]
  rw [hc]
  abel

end Cohomology

/-- Multiplication by `k` on a finite additive group `M` is bijective when `Coprime k |M|`. -/
lemma coprime_nsmul_bijective {M : Type*} [AddCommGroup M] [Finite M] {k : ℕ}
    (hcop : Nat.Coprime k (Nat.card M)) :
    Function.Bijective (fun z : M => k • z) := by
  let _ : Fintype M := Fintype.ofFinite M
  refine Finite.injective_iff_bijective.mp ?_
  intro z₁ z₂ heq
  have heq' : k • z₁ = k • z₂ := heq
  let d : M := z₁ - z₂
  have hd0 : k • d = 0 := by
    dsimp [d]
    rw [nsmul_sub, heq', sub_self]
  let u : Multiplicative M := Multiplicative.ofAdd d
  have hpow : u ^ k = 1 := by
    change Multiplicative.ofAdd (k • d) = Multiplicative.ofAdd 0
    rw [hd0]
  have hdvd_k : orderOf u ∣ k := orderOf_dvd_of_pow_eq_one hpow
  have hdvd_card : orderOf u ∣ Nat.card M := by
    have h := orderOf_dvd_natCard u
    rwa [Nat.card_congr Multiplicative.toAdd] at h
  have hdvd1 : orderOf u ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd_k hdvd_card
  have hu1 : u = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd1)
  have hd_zero : d = 0 := congrArg Multiplicative.toAdd hu1
  exact sub_eq_zero.mp hd_zero

lemma subgroup_map_closure {G H : Type*} [Group G] [Group H] (f : G →* H) (s : Set G) :
    (Subgroup.closure s).map f = Subgroup.closure (f '' s) := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    intro x hx
    exact Subgroup.subset_closure ⟨x, hx, rfl⟩
  · rw [Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, Subgroup.subset_closure hx, rfl⟩

lemma subgroup_map_top {G H : Type*} [Group G] [Group H] (f : G →* H) :
    (⊤ : Subgroup G).map f = f.range :=
  (MonoidHom.range_eq_map f).symm

lemma prod_pow_univ {ι : Type*} [Fintype ι] (f : ι → ℕ) (k : ℕ) :
    (∏ i : ι, f i ^ k) = (∏ i : ι, f i) ^ k :=
  Finset.prod_pow Finset.univ k f

lemma card_le_mul_of_fiber_le {α β : Type*} [Finite α] [Finite β] (f : α → β) (B : ℕ)
    (hf : ∀ b : β, Nat.card {a : α // f a = b} ≤ B) :
    Nat.card α ≤ Nat.card β * B := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  let _ : ∀ b : β, Finite {a : α // f a = b} := fun _ =>
    Finite.of_injective Subtype.val Subtype.val_injective
  let iso : α ≃ Σ b : β, {a : α // f a = b} :=
    { toFun := fun a => ⟨f a, a, rfl⟩
      invFun := fun s => s.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _, rfl⟩ => rfl }
  calc Nat.card α
      = ∑ b : β, Nat.card {a : α // f a = b} := (Nat.card_congr iso).trans Nat.card_sigma
    _ ≤ ∑ _b : β, B := Finset.sum_le_sum fun b _ => hf b
    _ = Nat.card β * B := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]

lemma exists_gen_prime_pow_aux {P : Type*} [Group P] [Finite P] {p : ℕ} (hp : p.Prime) :
    ∀ (b : ℕ) (K : Subgroup P), K.index ∣ p ^ b → ∀ m : ℕ, b ≤ m →
      ∃ gen : Fin m → P, K ⊔ Subgroup.closure (Set.range gen) = ⊤ := by
  intro b
  induction b with
  | zero =>
    intro K hK m _
    have hK1 : K.index = 1 := Nat.dvd_one.mp (by simpa using hK)
    have hKt : K = ⊤ := Subgroup.index_eq_one.mp hK1
    exact ⟨fun _ => 1, by rw [hKt]; exact top_sup_eq _⟩
  | succ b ih =>
    intro K hK m hm
    by_cases hKt : K = ⊤
    · exact ⟨fun _ => 1, by rw [hKt]; exact top_sup_eq _⟩
    · obtain ⟨x, hx⟩ : ∃ x, x ∉ K := by
        by_contra h
        exact hKt (eq_top_iff.mpr fun y _ => by_contra fun hy => h ⟨y, hy⟩)
      set K' : Subgroup P := K ⊔ Subgroup.zpowers x
      have hmul : K.relIndex K' * K'.index = K.index := Subgroup.relIndex_mul_index le_sup_left
      have hrel_ne1 : K.relIndex K' ≠ 1 := by
        rw [Ne, Subgroup.relIndex_eq_one]
        intro hle
        exact hx (hle (le_sup_right (a := K) (Subgroup.mem_zpowers x)))
      let q := (K.relIndex K').minFac
      have hq : q.Prime := Nat.minFac_prime hrel_ne1
      have hq_dvd_pb : q ∣ p ^ (b + 1) :=
        (Nat.minFac_dvd _).trans ((Dvd.intro K'.index hmul).trans hK)
      have hqp : q = p :=
        (Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hq_dvd_pb) |>.resolve_left hq.ne_one
      obtain ⟨d, hd⟩ : p ∣ K.relIndex K' := hqp ▸ Nat.minFac_dvd _
      have hdvd' : K'.index ∣ p ^ b := by
        have h1 : p * (d * K'.index) ∣ p * p ^ b := by
          have heq1 : p * (d * K'.index) = K.index := by
            calc p * (d * K'.index) = (p * d) * K'.index := (mul_assoc p d _).symm
              _ = K.relIndex K' * K'.index := by rw [← hd]
              _ = K.index := hmul
          rw [heq1, ← pow_succ' p b]
          exact hK
        exact (Dvd.intro_left d rfl).trans (Nat.dvd_of_mul_dvd_mul_left hp.pos h1)
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨gen', hgen'⟩ := ih K' hdvd' m' (by omega)
      refine ⟨Fin.cons x gen', ?_⟩
      rw [eq_top_iff, ← hgen']
      refine sup_le (sup_le le_sup_left ?_) ?_
      · rw [Subgroup.zpowers_le]
        exact le_sup_right (a := K) (Subgroup.subset_closure ⟨0, rfl⟩)
      · refine le_sup_of_le_right (Subgroup.closure_mono ?_)
        rintro _ ⟨i, rfl⟩
        exact ⟨i.succ, rfl⟩

lemma exists_gen_prime_pow {P : Type*} [Group P] [Finite P] {p b m : ℕ} (hp : p.Prime)
    (hcard : Nat.card P = p ^ b) (hm : b ≤ m) :
    ∃ gen : Fin m → P, Subgroup.closure (Set.range gen) = ⊤ := by
  obtain ⟨gen, hgen⟩ := exists_gen_prime_pow_aux hp b (⊥ : Subgroup P)
    (by rw [Subgroup.index_bot, hcard]) m hm
  exact ⟨gen, by simpa using hgen⟩

/-- Every subgroup of `P` (where `|P| = p^e` and `e ≤ μ`) is generated by `μ` elements,
so `P` has at most `|P|^μ` normal subgroups. -/
lemma card_normal_subgroups_le {P : Type*} [Group P] [Finite P] {p e μ : ℕ}
    (hp : p.Prime) (hP : Nat.card P = p ^ e) (he : e ≤ μ) :
    Nat.card {K : Subgroup P // K.Normal} ≤ (Nat.card P) ^ μ := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hpP : IsPGroup p P := IsPGroup.of_card hP
  let T := {K : Subgroup P // K.Normal}
  have hex : ∀ K : T, ∃ v : Fin μ → P, Subgroup.closure (Set.range v) = K.1 := by
    intro K
    obtain ⟨f, hKf⟩ := (hpP.to_subgroup K.1).exists_card_eq
    have hfe : f ≤ e := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
      (hKf ▸ hP ▸ K.1.card_subgroup_dvd_card)
    obtain ⟨gen, hgen⟩ := exists_gen_prime_pow hp hKf (hfe.trans he)
    refine ⟨fun i => (gen i : P), ?_⟩
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact (gen i).2
    · intro x hx
      have hx' : (⟨x, hx⟩ : K.1) ∈ (⊤ : Subgroup K.1) := Subgroup.mem_top _
      rw [← hgen] at hx'
      have hmap := Subgroup.mem_map_of_mem K.1.subtype hx'
      rw [subgroup_map_closure] at hmap
      refine Subgroup.closure_mono ?_ hmap
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  choose code hcode using hex
  have hinj : Function.Injective code := by
    intro A B h
    apply Subtype.ext
    rw [← hcode A, ← hcode B, h]
  calc Nat.card T
      ≤ Nat.card (Fin μ → P) := Nat.card_le_card_of_injective code hinj
    _ = (Nat.card P) ^ μ := by simp [Nat.card_fun]

/-- Number of homomorphisms `H →* R` from a `p`-group `H` of order dividing `p^e` (`e ≤ μ`)
into a finite group `R` is at most `|R|^μ`. -/
lemma card_hom_from_pGroup_le {H R : Type*} [Group H] [Finite H] [Group R] [Finite R]
    {p e μ : ℕ} (hp : p.Prime) (hdvd : Nat.card H ∣ p ^ e) (he : e ≤ μ) :
    Nat.card (H →* R) ≤ (Nat.card R) ^ μ := by
  obtain ⟨f, hfe, hHf⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  obtain ⟨gen, hgen⟩ := exists_gen_prime_pow hp hHf (hfe.trans he)
  let code (φ : H →* R) (i : Fin μ) : R := φ (gen i)
  have hinj : Function.Injective code := by
    intro φ₁ φ₂ h
    apply MonoidHom.eq_of_eqOn_dense hgen
    rintro _ ⟨i, rfl⟩
    exact congrFun h i
  calc Nat.card (H →* R)
      ≤ Nat.card (Fin μ → R) := Nat.card_le_card_of_injective code hinj
    _ = (Nat.card R) ^ μ := by simp [Nat.card_fun]

/-- Surjective image of a subgroup of `p'`-index also has `p'`-index. -/
lemma not_dvd_index_map_of_surjective {G Q : Type*} [Group G] [Finite G] [Group Q] [Finite Q]
    {p : ℕ} (f : G →* Q) (hsurj : Function.Surjective f) (S : Subgroup G)
    (hidx : ¬ p ∣ S.index) :
    ¬ p ∣ (S.map f).index := by
  intro hdvd
  apply hidx
  have hle : S ≤ (S.map f).comap f := Subgroup.le_comap_map f S
  have hmul : S.relIndex ((S.map f).comap f) * ((S.map f).comap f).index = S.index :=
    Subgroup.relIndex_mul_index hle
  have hcomap_idx : ((S.map f).comap f).index = (S.map f).index :=
    Subgroup.index_comap_of_surjective (S.map f) hsurj
  rw [hcomap_idx] at hmul
  exact hdvd.trans ⟨S.relIndex ((S.map f).comap f), by rw [mul_comm]; exact hmul.symm⟩

abbrev IsoClass := Quotient (isIsomorphicSetoid FiniteGrp.{0})

def cls (G : FiniteGrp.{0}) : IsoClass := Quotient.mk _ G

def orderClasses (n : ℕ) : Set IsoClass := cls '' {G : FiniteGrp.{0} | Nat.card G = n}

lemma cls_eq_of_mulEquiv {X Y : FiniteGrp.{0}} (e : X ≃* Y) : cls X = cls Y :=
  Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) e.toGrpIso⟩

lemma orderClasses_finite (n : ℕ) : (orderClasses n).Finite := by
  classical
  let T := {m : Fin n → Fin n → Fin n // ∃ s : Group (Fin n), s.mul = m}
  let model (t : T) := @FiniteGrp.of (Fin n) t.property.choose inferInstance
  let c (t : T) := cls (model t)
  have cover : orderClasses n ⊆ Set.range c := by
    rintro _ ⟨G, hG, rfl⟩
    let e : Fin n ≃ G := ((Nat.equivFinOfCardPos (α := G) Nat.card_pos.ne').trans
      (finCongr hG)).symm
    let law : Group (Fin n) := e.group
    let t : T := ⟨law.mul, law, rfl⟩
    refine ⟨t, cls_eq_of_mulEquiv ?_⟩
    exact
      { toEquiv := e
        map_mul' := fun a b =>
          (congrArg e (congrFun (congrFun t.property.choose_spec a) b)).trans
            (e.apply_symm_apply (e a * e b)) }
  exact (Set.finite_range c).subset cover

lemma g_one_eq_one : g 1 = 1 := by
  let G0 : FiniteGrp.{0} := FiniteGrp.of PUnit.{1}
  have hmem : cls G0 ∈ orderClasses 1 := ⟨G0, by change Nat.card PUnit.{1} = 1; simp, rfl⟩
  have hsub : (orderClasses 1).Subsingleton := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    let _ : Subsingleton A := (Nat.card_eq_one_iff_unique.mp hA).1
    let _ : Subsingleton B := (Nat.card_eq_one_iff_unique.mp hB).1
    let e : A ≃* B := MulEquiv.ofBijective (1 : A →* B)
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun z => ⟨1, Subsingleton.elim _ z⟩⟩
    exact cls_eq_of_mulEquiv e
  have heq : orderClasses 1 = {cls G0} := Set.Subsingleton.eq_singleton_of_mem hsub hmem
  change (orderClasses 1).ncard = 1
  rw [heq, Set.ncard_singleton]

/-- Transporting conjugation on a normal subgroup `N ≤ G` across an isomorphism `μ : K ≃* N`. -/
def conjViaIso {G K : Type*} [Group G] [Group K] (N : Subgroup G) [N.Normal]
    (μ : K ≃* N) : G →* MulAut K where
  toFun g := μ.trans (((@MulAut.conjNormal G _ N _) g).trans μ.symm)
  map_one' := by
    ext k
    change μ.symm ((@MulAut.conjNormal G _ N _) 1 (μ k)) = k
    rw [map_one]
    exact μ.symm_apply_apply k
  map_mul' g₁ g₂ := by
    ext k
    change μ.symm ((@MulAut.conjNormal G _ N _) (g₁ * g₂) (μ k)) =
      μ.symm ((@MulAut.conjNormal G _ N _) g₁
        (μ (μ.symm ((@MulAut.conjNormal G _ N _) g₂ (μ k)))))
    rw [μ.apply_symm_apply, map_mul]
    rfl

lemma conjViaIso_apply {G K : Type*} [Group G] [Group K] (N : Subgroup G) [N.Normal]
    (μ : K ≃* N) (g : G) (k : K) :
    (μ (conjViaIso N μ g k) : G) = g * (μ k : G) * g⁻¹ := by
  have h1 : conjViaIso N μ g k = μ.symm ((@MulAut.conjNormal G _ N _) g (μ k)) := rfl
  rw [h1, μ.apply_symm_apply]
  rfl

/-- Nilpotent normal Sylow decomposition inside a finite group `G` of order `n`. -/
lemma nilpotent_sylow_decomp {G : Type*} [Group G] [Finite G] {n : ℕ} (hG : Nat.card G = n)
    (F : Subgroup G) [_hFn : F.Normal] [hFnil : Group.IsNilpotent F] :
    ∃ N_G : ∀ _p : n.primeFactors, Subgroup G,
      (∀ p, N_G p ≤ F) ∧
      (∀ p, (N_G p).Normal) ∧
      (∀ p : n.primeFactors, IsPGroup (p : ℕ) (N_G p)) ∧
      (∀ (p : n.primeFactors) (Q : Subgroup F),
        IsPGroup (p : ℕ) Q → Q.map F.subtype ≤ N_G p) ∧
      (⨆ p : n.primeFactors, N_G p) = F ∧
      (∀ p q : n.primeFactors, p ≠ q → ∀ x ∈ N_G p, ∀ y ∈ N_G q, x * y = y * x) := by
  classical
  let J := n.primeFactors
  have hnorm_cond : NormalizerCondition F := Group.normalizerCondition_of_isNilpotent
  let sylF (p : J) : Sylow (p : ℕ) F := by
    haveI : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    exact default
  have hsyl_norm : ∀ p : J, (sylF p : Subgroup F).Normal := by
    intro p
    have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    exact Sylow.normal_of_normalizerCondition hnorm_cond (sylF p)
  have hsyl_char : ∀ p : J, (sylF p : Subgroup F).Characteristic := by
    intro p
    have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    exact Sylow.characteristic_of_normal (sylF p) (hsyl_norm p)
  let N_G (p : J) : Subgroup G := (sylF p : Subgroup F).map F.subtype
  have hN_le : ∀ p : J, N_G p ≤ F := by
    rintro p _ ⟨x, _, rfl⟩
    exact x.2
  have hN_norm : ∀ p : J, (N_G p).Normal := by
    intro p
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx
    let φ : MulAut F := MulAut.conjNormal g
    have hmap : (sylF p : Subgroup F).map φ.toMonoidHom = (sylF p : Subgroup F) :=
      Subgroup.characteristic_iff_map_eq.mp (hsyl_char p) φ
    have hφy : φ y ∈ (sylF p : Subgroup F) := by
      rw [← hmap]
      exact ⟨y, hy, rfl⟩
    exact ⟨φ y, hφy, rfl⟩
  have hN_pg : ∀ p : J, IsPGroup (p : ℕ) (N_G p) := by
    intro p
    have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    let f_sub : (sylF p : Subgroup F) →* N_G p :=
      { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hsurj : Function.Surjective f_sub := by
      rintro ⟨_, y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
    intro z
    obtain ⟨x, rfl⟩ := hsurj z
    obtain ⟨k, hk⟩ := (sylF p).isPGroup' x
    exact ⟨k, by rw [← map_pow, hk, map_one]⟩
  have hN_max : ∀ (p : J) (Q : Subgroup F), IsPGroup (p : ℕ) Q → Q.map F.subtype ≤ N_G p := by
    intro p Q hpQ
    have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    obtain ⟨S_Q, hle_SQ⟩ := hpQ.exists_le_sylow
    let _ : Unique (Sylow (p : ℕ) F) := Sylow.unique_of_normal (sylF p) (hsyl_norm p)
    have hSQ_eq : S_Q = sylF p := Subsingleton.elim S_Q (sylF p)
    rw [hSQ_eq] at hle_SQ
    exact Subgroup.map_mono hle_SQ
  have hH_top : (⨆ p : J, (sylF p : Subgroup F)) = ⊤ := by
    let H_sup : Subgroup F := ⨆ p : J, (sylF p : Subgroup F)
    suffices hidx1 : H_sup.index = 1 from Subgroup.index_eq_one.mp hidx1
    by_contra hne1
    let q := H_sup.index.minFac
    have hq : q.Prime := Nat.minFac_prime hne1
    have hq_idx : q ∣ H_sup.index := Nat.minFac_dvd _
    have hq_F : q ∣ Nat.card F :=
      hq_idx.trans ⟨Nat.card H_sup, (Subgroup.index_mul_card H_sup).symm⟩
    have hq_n : q ∣ n := hG ▸ hq_F.trans F.card_subgroup_dvd_card
    have hn0 : n ≠ 0 := by
      rw [← hG]
      exact (Nat.card_pos (α := G)).ne'
    let j : J := ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hq_n, hn0⟩⟩
    have : Fact (j : ℕ).Prime := ⟨hq⟩
    have hle_j : (sylF j : Subgroup F) ≤ H_sup := le_iSup (fun p : J => (sylF p : Subgroup F)) j
    have hmul_j : (sylF j : Subgroup F).relIndex H_sup * H_sup.index =
        (sylF j : Subgroup F).index := Subgroup.relIndex_mul_index hle_j
    have hq_syl : (j : ℕ) ∣ (sylF j : Subgroup F).index :=
      hq_idx.trans ⟨(sylF j : Subgroup F).relIndex H_sup, by rw [mul_comm]; exact hmul_j.symm⟩
    exact (sylF j).not_dvd_index hq_syl
  have hsup_F : (⨆ p : J, N_G p) = F := by
    apply le_antisymm (iSup_le hN_le)
    intro x hx
    have hx_top : (⟨x, hx⟩ : F) ∈ (⨆ p : J, (sylF p : Subgroup F)) :=
      hH_top.ge (Subgroup.mem_top _)
    have hmap_le : ((⨆ p : J, (sylF p : Subgroup F)).map F.subtype) ≤ (⨆ p : J, N_G p) := by
      rw [Subgroup.map_le_iff_le_comap]
      refine iSup_le fun p => ?_
      rw [← Subgroup.map_le_iff_le_comap]
      exact le_iSup N_G p
    exact hmap_le ⟨⟨x, hx⟩, hx_top, rfl⟩
  have hcomm_pq : ∀ p q : J, p ≠ q → ∀ x ∈ N_G p, ∀ y ∈ N_G q, x * y = y * x := by
    intro p q hpq x hx y hy
    let _ : (N_G p).Normal := hN_norm p
    let _ : (N_G q).Normal := hN_norm q
    have hne_val : (p : ℕ) ≠ (q : ℕ) := fun h => hpq (Subtype.ext h)
    have hp_pr : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
    have hq_pr : (q : ℕ).Prime := Nat.prime_of_mem_primeFactors q.2
    have : Fact (p : ℕ).Prime := ⟨hp_pr⟩
    have : Fact (q : ℕ).Prime := ⟨hq_pr⟩
    have hdisj : N_G p ⊓ N_G q = ⊥ := by
      obtain ⟨a, ha⟩ := (hN_pg p).exists_card_eq
      obtain ⟨b, hb⟩ := (hN_pg q).exists_card_eq
      have hcop : Nat.Coprime (Nat.card (N_G p)) (Nat.card (N_G q)) := by
        rw [ha, hb]
        exact Nat.coprime_pow_primes a b hp_pr hq_pr hne_val
      have hd1 : Nat.card ↥(N_G p ⊓ N_G q) ∣ Nat.card (N_G p) :=
        Subgroup.card_dvd_of_le (inf_le_left : N_G p ⊓ N_G q ≤ N_G p)
      have hd2 : Nat.card ↥(N_G p ⊓ N_G q) ∣ Nat.card (N_G q) :=
        Subgroup.card_dvd_of_le (inf_le_right : N_G p ⊓ N_G q ≤ N_G q)
      have h1 : Nat.card ↥(N_G p ⊓ N_G q) ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2
      exact Subgroup.eq_bot_of_card_eq _ (Nat.dvd_one.mp h1)
    have hcomm_mem : x * y * x⁻¹ * y⁻¹ ∈ N_G p ⊓ N_G q := by
      refine ⟨?_, ?_⟩
      · have hyx : y * x⁻¹ * y⁻¹ ∈ N_G p := (hN_norm p).conj_mem x⁻¹ ((N_G p).inv_mem hx) y
        simpa [mul_assoc] using (N_G p).mul_mem hx hyx
      · have hxy : x * y * x⁻¹ ∈ N_G q := (hN_norm q).conj_mem y hy x
        exact (N_G q).mul_mem hxy ((N_G q).inv_mem hy)
    rw [hdisj, Subgroup.mem_bot] at hcomm_mem
    calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = 1 * (y * x) := by rw [hcomm_mem]
      _ = y * x := one_mul _
  exact ⟨N_G, hN_le, hN_norm, hN_pg, hN_max, hsup_F, hcomm_pq⟩

instance instCommGroupCenter {K : Type*} [Group K] : CommGroup ↥(Subgroup.center K) :=
  { (inferInstance : Group ↥(Subgroup.center K)) with
    mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.2 a.1) }

/-- Action of `MulAut K` on `Additive ↥(Subgroup.center K)`. -/
def autCenterDistribMulAction {K : Type*} [Group K] :
    DistribMulAction (MulAut K) (Additive ↥(Subgroup.center K)) where
  smul φ a := Additive.ofMul (⟨φ (Additive.toMul a).1, by
    rw [Subgroup.mem_center_iff]
    intro k
    calc k * φ (Additive.toMul a).1
        = φ (φ.symm k * (Additive.toMul a).1) := by simp
      _ = φ ((Additive.toMul a).1 * φ.symm k) := by
          rw [(Subgroup.mem_center_iff.mp (Additive.toMul a).2) (φ.symm k)]
      _ = φ (Additive.toMul a).1 * k := by simp⟩ : ↥(Subgroup.center K))
  one_smul a := Additive.toMul.injective (Subtype.ext rfl)
  mul_smul _ _ _ := Additive.toMul.injective (Subtype.ext rfl)
  smul_zero φ := Additive.toMul.injective (Subtype.ext (map_one φ))
  smul_add φ a b := Additive.toMul.injective (Subtype.ext (map_mul φ _ _))

/-- Coordinate `p` action of `Q ≤ ∀ p, MulAut (K_grp p)` on `Additive ↥(Subgroup.center (K_grp p))`. -/
def coordCenterAction {J : Type*} {K_grp : J → Type*} [∀ p, Group (K_grp p)]
    (Q : Subgroup (∀ p : J, MulAut (K_grp p))) (p : J) :
    DistribMulAction Q (Additive ↥(Subgroup.center (K_grp p))) where
  smul q a := @SMul.smul (MulAut (K_grp p)) _ autCenterDistribMulAction.toSMul (q.1 p) a
  one_smul a := autCenterDistribMulAction.one_smul a
  mul_smul q₁ q₂ a := autCenterDistribMulAction.mul_smul (q₁.1 p) (q₂.1 p) a
  smul_zero q := autCenterDistribMulAction.smul_zero (q.1 p)
  smul_add q a b := autCenterDistribMulAction.smul_add (q.1 p) a b

/-- Product action of `Q ≤ ∀ p, MulAut (K_grp p)` on `∀ p, Additive ↥(Subgroup.center (K_grp p))`. -/
def piCenterAction {J : Type*} {K_grp : J → Type*} [∀ p, Group (K_grp p)]
    (Q : Subgroup (∀ p : J, MulAut (K_grp p))) :
    DistribMulAction Q (∀ p : J, Additive ↥(Subgroup.center (K_grp p))) where
  smul q f p := @SMul.smul Q _ (coordCenterAction Q p).toSMul q (f p)
  one_smul f := funext fun p => (coordCenterAction Q p).one_smul (f p)
  mul_smul q₁ q₂ f := funext fun p => (coordCenterAction Q p).mul_smul q₁ q₂ (f p)
  smul_zero q := funext fun p => (coordCenterAction Q p).smul_zero q
  smul_add q f₁ f₂ := funext fun p => (coordCenterAction Q p).smul_add q (f₁ p) (f₂ p)

/-- Standalone construction of `1 → ∀ p, Z(K_p) → G → Q → 1` for a group `G` of order `n` with
self-centralizing normal nilpotent subgroup `F`. -/
lemma build_group_extension {n m : ℕ} (hn : 0 < n)
    (K_grp : ∀ _p : n.primeFactors, FiniteGrp.{0})
    (hK_pg : ∀ p : n.primeFactors, IsPGroup (p : ℕ) (K_grp p))
    (w_prod : Fin m → ∀ p : n.primeFactors, MulAut (K_grp p))
    {G : Type*} [Group G] [Finite G] (hG : Nat.card G = n)
    (v : Fin m → G) (hv : Subgroup.closure (Set.range v) = ⊤)
    (F : Subgroup G) (hCF : Subgroup.centralizer (F : Set G) ≤ F)
    (N_G : ∀ _p : n.primeFactors, Subgroup G)
    (hN_leF : ∀ p, N_G p ≤ F)
    (hN_norm : ∀ p, (N_G p).Normal)
    (hN_max : ∀ (p : n.primeFactors) (Q_sub : Subgroup F),
      IsPGroup (p : ℕ) Q_sub → Q_sub.map F.subtype ≤ N_G p)
    (hN_sup : (⨆ p : n.primeFactors, N_G p) = F)
    (hN_comm : ∀ p q : n.primeFactors, p ≠ q → ∀ x ∈ N_G p, ∀ y ∈ N_G q, x * y = y * x)
    (μ_iso : ∀ p : n.primeFactors, K_grp p ≃* N_G p)
    (hα_v : ∀ (i : Fin m) (p : n.primeFactors),
      @conjViaIso G (K_grp p) _ _ (N_G p) (hN_norm p) (μ_iso p) (v i) = w_prod i p) :
    let J := n.primeFactors
    let Q : Subgroup (∀ p : J, MulAut (K_grp p)) := Subgroup.closure (Set.range w_prod)
    let M := ∀ p : J, Additive ↥(Subgroup.center (K_grp p))
    ∃ ext : GroupExtension (Multiplicative M) G Q,
      (∀ g : G, (ext.rightHom g).1 =
        fun p => @conjViaIso G (K_grp p) _ _ (N_G p) (hN_norm p) (μ_iso p) g) ∧
      (∀ (σ : ext.Section) (q : Q) (a : M),
        σ q * ext.inl (Multiplicative.ofAdd a) =
          ext.inl (Multiplicative.ofAdd (@SMul.smul Q M (piCenterAction Q).toSMul q a)) * σ q) := by
  classical
  intro J Q M
  let C_F := Subgroup.centralizer (F : Set G)
  let _ : CommGroup C_F :=
    { (inferInstance : Group C_F) with
      mul_comm := fun a b => Subtype.ext (b.2 a.1 (hCF a.2)) }
  let α_p (p : J) : G →* MulAut (K_grp p) :=
    @conjViaIso G (K_grp p) _ _ (N_G p) (hN_norm p) (μ_iso p)
  let α_all : G →* (∀ p : J, MulAut (K_grp p)) := MonoidHom.pi α_p
  have hα_v_all : ∀ i : Fin m, α_all (v i) = w_prod i := fun i => funext fun p => hα_v i p
  have hα_range : α_all.range = Q := by
    have h := subgroup_map_closure α_all (Set.range v)
    rw [hv, subgroup_map_top] at h
    rw [h]
    congr 1
    ext x
    simp [hα_v_all]
  let rightH : G →* Q :=
    { toFun := fun g => ⟨α_all g, hα_range.le ⟨g, rfl⟩⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp }
  have hright_surj : Function.Surjective rightH := by
    intro q
    obtain ⟨g, hg⟩ := hα_range.ge q.2
    exact ⟨g, Subtype.ext hg⟩
  have hker_eq : rightH.ker = C_F := by
    ext g
    constructor
    · intro hg
      rw [Subgroup.mem_centralizer_iff]
      intro f hf
      let Fix_g : Subgroup F :=
        { carrier := {y : F | y.1 * g = g * y.1}
          one_mem' := by simp
          mul_mem' := fun {a b} ha hb => by
            calc (a.1 * b.1) * g = a.1 * (b.1 * g) := mul_assoc _ _ _
              _ = a.1 * (g * b.1) := by rw [hb]
              _ = (a.1 * g) * b.1 := (mul_assoc _ _ _).symm
              _ = (g * a.1) * b.1 := by rw [ha]
              _ = g * (a.1 * b.1) := mul_assoc _ _ _
          inv_mem' := fun {a} ha => by
            calc a.1⁻¹ * g = a.1⁻¹ * (g * a.1) * a.1⁻¹ := by group
              _ = a.1⁻¹ * (a.1 * g) * a.1⁻¹ := by rw [ha]
              _ = g * a.1⁻¹ := by group }
      have hFix_top : Fix_g = ⊤ := by
        rw [eq_top_iff]
        intro y _
        have hyF : y.1 ∈ (⨆ p : J, N_G p) := hN_sup.ge y.2
        let Fix_G : Subgroup G := Fix_g.map F.subtype
        have hle_Fix : (⨆ p : J, N_G p) ≤ Fix_G := by
          refine iSup_le fun p x hx => ?_
          obtain ⟨k, hk⟩ := (μ_iso p).surjective ⟨x, hx⟩
          have hα1 : α_p p g = 1 := congrFun (congrArg Subtype.val hg) p
          have hgk : α_p p g k = k := by rw [hα1]; rfl
          letI : (N_G p).Normal := hN_norm p
          have hc := conjViaIso_apply (N_G p) (μ_iso p) g k
          change (μ_iso p (α_p p g k) : G) = g * (μ_iso p k : G) * g⁻¹ at hc
          rw [hgk, hk] at hc
          change x = g * x * g⁻¹ at hc
          refine ⟨⟨x, hN_leF p hx⟩, ?_, rfl⟩
          calc x * g = (g * x * g⁻¹) * g := by rw [← hc]
            _ = g * x := by group
        obtain ⟨y', hy', hy_eq⟩ := hle_Fix hyF
        have hyeq : y' = y := Subtype.ext hy_eq
        exact hyeq ▸ hy'
      have hf_mem : (⟨f, hf⟩ : F) ∈ Fix_g := hFix_top.ge (Subgroup.mem_top _)
      exact hf_mem
    · intro hg
      apply Subtype.ext
      funext p
      ext k
      letI : (N_G p).Normal := hN_norm p
      apply (μ_iso p).injective
      apply Subtype.ext
      change (μ_iso p (conjViaIso (N_G p) (μ_iso p) g k) : G) = (μ_iso p k : G)
      rw [conjViaIso_apply]
      have hmemF : (μ_iso p k : G) ∈ F := hN_leF p (μ_iso p k).2
      have hcomm := hg (μ_iso p k : G) hmemF
      calc g * (μ_iso p k : G) * g⁻¹
          = ((μ_iso p k : G) * g) * g⁻¹ := by rw [hcomm]
        _ = (μ_iso p k : G) := by group
  let A_p (p : J) := Subgroup.center (K_grp p)
  let A := ∀ p : J, ↥(A_p p)
  let ι_p (p : J) : ↥(A_p p) →* C_F :=
    { toFun := fun c => ⟨(μ_iso p c.1 : G), by
        rw [Subgroup.mem_centralizer_iff]
        intro f hf
        let cG : G := (μ_iso p c.1 : G)
        let Comm_c : Subgroup G :=
          { carrier := {x : G | x * cG = cG * x}
            one_mem' := by simp
            mul_mem' := fun {x y} hx hy => by
              calc (x * y) * cG = x * (y * cG) := mul_assoc _ _ _
                _ = x * (cG * y) := by rw [hy]
                _ = (x * cG) * y := (mul_assoc _ _ _).symm
                _ = (cG * x) * y := by rw [hx]
                _ = cG * (x * y) := mul_assoc _ _ _
            inv_mem' := fun {x} hx => by
              change x⁻¹ * cG = cG * x⁻¹
              have hx' : x * cG = cG * x := hx
              calc x⁻¹ * cG = x⁻¹ * (cG * x) * x⁻¹ := by group
                _ = x⁻¹ * (x * cG) * x⁻¹ := by rw [hx']
                _ = cG * x⁻¹ := by group }
        have hF_le : F ≤ Comm_c := by
          rw [← hN_sup]
          refine iSup_le fun q x hx => ?_
          by_cases hpq : p = q
          · subst hpq
            obtain ⟨k, hk⟩ := (μ_iso p).surjective ⟨x, hx⟩
            have hkc : k * c.1 = c.1 * k := (Subgroup.mem_center_iff.mp c.2) k
            have hm := congrArg (fun t => (μ_iso p t : G)) hkc
            simp only [map_mul, Subgroup.coe_mul] at hm
            have hkx : (μ_iso p k : G) = x := congrArg Subtype.val hk
            rwa [hkx] at hm
          · exact (hN_comm p q hpq _ (μ_iso p c.1).2 x hx).symm
        exact hF_le hf⟩
      map_one' := Subtype.ext (by
        change (μ_iso p 1 : G) = 1
        rw [map_one]
        rfl)
      map_mul' := fun a b => Subtype.ext (by
        change (μ_iso p (a.1 * b.1) : G) = (μ_iso p a.1 : G) * (μ_iso p b.1 : G)
        rw [map_mul]
        rfl) }
  let ι_CF : A →* C_F :=
    { toFun := fun a => ∏ p : J, ι_p p (a p)
      map_one' := Finset.prod_eq_one fun p _ => map_one (ι_p p)
      map_mul' := fun a b => by
        change (∏ p : J, ι_p p (a p * b p)) = _
        simp only [map_mul, Finset.prod_mul_distrib] }
  have hι_inj : Function.Injective ι_CF := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro a ha
    rw [Subgroup.mem_bot]
    funext p₀
    have hprod1 : (∏ p : J, ι_p p (a p)) = 1 := ha
    have hsplit := Finset.mul_prod_erase Finset.univ (fun p : J => ι_p p (a p))
      (Finset.mem_univ p₀)
    rw [hprod1] at hsplit
    let rest := ∏ p ∈ Finset.univ.erase p₀, ι_p p (a p)
    have heq_inv : ι_p p₀ (a p₀) = rest⁻¹ := eq_inv_of_mul_eq_one_left hsplit
    have hp₀_pr : (p₀ : ℕ).Prime := Nat.prime_of_mem_primeFactors p₀.2
    obtain ⟨k₀, hk₀⟩ := ((hK_pg p₀).to_subgroup (A_p p₀)) (a p₀)
    have hpow_p₀ : (ι_p p₀ (a p₀)) ^ ((p₀ : ℕ) ^ k₀) = 1 := by
      rw [← map_pow, hk₀, map_one]
    let M_cop : ℕ := ∏ p ∈ Finset.univ.erase p₀, Nat.card (K_grp p)
    have hcop_M : Nat.Coprime ((p₀ : ℕ) ^ k₀) M_cop := by
      apply Nat.Coprime.prod_right
      intro p hp_er
      have hp_ne : p ≠ p₀ := (Finset.mem_erase.mp hp_er).1
      have hp_pr : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
      have : Fact (p : ℕ).Prime := ⟨hp_pr⟩
      obtain ⟨f_p, hf_p⟩ := (hK_pg p).exists_card_eq
      rw [hf_p]
      exact Nat.coprime_pow_primes k₀ f_p hp₀_pr hp_pr
        (Ne.symm (fun h => hp_ne (Subtype.ext h)))
    have hrest_pow : rest ^ M_cop = 1 := by
      dsimp [rest, M_cop]
      have h_each : ∀ p ∈ Finset.univ.erase p₀,
          (ι_p p (a p)) ^ (∏ q ∈ Finset.univ.erase p₀, Nat.card (K_grp q)) = 1 := by
        intro p hp_er
        let _ : Fintype ↥(A_p p) := Fintype.ofFinite _
        obtain ⟨d_q, hd_q⟩ : Fintype.card ↥(A_p p) ∣
            ∏ q ∈ Finset.univ.erase p₀, Nat.card (K_grp q) := by
          rw [← Nat.card_eq_fintype_card]
          exact dvd_trans (A_p p).card_subgroup_dvd_card (Finset.dvd_prod_of_mem _ hp_er)
        rw [hd_q, pow_mul, ← map_pow, pow_card_eq_one, map_one, one_pow]
      rw [← Finset.prod_pow]
      exact Finset.prod_eq_one h_each
    have hinv_pow : (ι_p p₀ (a p₀)) ^ M_cop = 1 := by
      rw [heq_inv, inv_pow, hrest_pow, inv_one]
    have hd1 : orderOf (ι_p p₀ (a p₀)) ∣ (p₀ : ℕ) ^ k₀ := orderOf_dvd_of_pow_eq_one hpow_p₀
    have hd2 : orderOf (ι_p p₀ (a p₀)) ∣ M_cop := orderOf_dvd_of_pow_eq_one hinv_pow
    have hord1 : orderOf (ι_p p₀ (a p₀)) = 1 :=
      Nat.dvd_one.mp (hcop_M.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
    have h_one : ι_p p₀ (a p₀) = 1 := orderOf_eq_one_iff.mp hord1
    have hμ1 : μ_iso p₀ (a p₀).1 = 1 := Subtype.ext (congrArg (Subtype.val : C_F → G) h_one)
    exact Subtype.ext ((μ_iso p₀).injective (hμ1.trans (map_one _).symm))
  have hι_bij : Function.Bijective ι_CF := by
    let _ : Fintype A := Fintype.ofFinite A
    let _ : Fintype C_F := Fintype.ofFinite C_F
    refine (Fintype.bijective_iff_injective_and_card ι_CF).mpr ⟨hι_inj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    have hA_card : Nat.card A = ∏ p : J, Nat.card ↥(A_p p) := Nat.card_pi
    rw [hA_card]
    have hAp_syl : ∀ p : J,
        Nat.card ↥(A_p p) = (p : ℕ) ^ (Nat.card C_F).factorization (p : ℕ) := by
      intro p
      have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
      let Z_p : Subgroup C_F := (N_G p).subgroupOf C_F
      have hZp_equiv : ↥(A_p p) ≃* Z_p :=
        { toFun := fun c => ⟨ι_p p c, (μ_iso p c.1).2⟩
          invFun := fun y => ⟨(μ_iso p).symm ⟨y.1.1, y.2⟩, by
            rw [Subgroup.mem_center_iff]
            intro k
            apply (μ_iso p).injective
            apply Subtype.ext
            simp only [map_mul, MulEquiv.apply_symm_apply]
            exact y.1.2 (μ_iso p k).1 (hN_leF p (μ_iso p k).2)⟩
          left_inv := fun c => Subtype.ext ((μ_iso p).symm_apply_apply c.1)
          right_inv := fun y => Subtype.ext (Subtype.ext (by
            change (μ_iso p ((μ_iso p).symm ⟨y.1.1, y.2⟩) : G) = y.1.1
            rw [MulEquiv.apply_symm_apply]))
          map_mul' := fun a b => Subtype.ext (map_mul (ι_p p) a b) }
      let sylCF : Sylow (p : ℕ) C_F := default
      have hZp_pg : IsPGroup (p : ℕ) Z_p :=
        ((hK_pg p).to_subgroup (A_p p)).of_equiv hZp_equiv
      have hsyl_le_Zp : (sylCF : Subgroup C_F) ≤ Z_p := by
        intro y hy
        let inc_CF_F : C_F →* F :=
          { toFun := fun w => ⟨w.1, hCF w.2⟩
            map_one' := rfl
            map_mul' := fun _ _ => rfl }
        let Q_F : Subgroup F := (sylCF : Subgroup C_F).map inc_CF_F
        have hpQF : IsPGroup (p : ℕ) Q_F := by
          intro z
          obtain ⟨w, hw, hzw⟩ := z.2
          obtain ⟨r, hr⟩ := sylCF.isPGroup' ⟨w, hw⟩
          refine ⟨r, Subtype.ext ?_⟩
          change z.1 ^ (p : ℕ) ^ r = 1
          rw [← hzw, ← map_pow]
          have hw1 : w ^ (p : ℕ) ^ r = 1 := congrArg Subtype.val hr
          rw [hw1, map_one]
        have hle := hN_max p Q_F hpQF
        exact hle ⟨inc_CF_F y, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨Zp_syl, hZp_le⟩ := hZp_pg.exists_le_sylow
      have hcard_eq : Nat.card Z_p = Nat.card (sylCF : Subgroup C_F) := by
        apply le_antisymm
        · calc Nat.card Z_p ≤ Nat.card (Zp_syl : Subgroup C_F) := Subgroup.card_le_of_le hZp_le
            _ = (p : ℕ) ^ (Nat.card C_F).factorization (p : ℕ) := Sylow.card_eq_multiplicity Zp_syl
            _ = Nat.card (sylCF : Subgroup C_F) := (Sylow.card_eq_multiplicity sylCF).symm
        · exact Subgroup.card_le_of_le hsyl_le_Zp
      rw [Nat.card_congr hZp_equiv.toEquiv, hcard_eq, Sylow.card_eq_multiplicity]
    calc (∏ p : J, Nat.card ↥(A_p p))
        = ∏ p : J, (p : ℕ) ^ (Nat.card C_F).factorization (p : ℕ) :=
          Finset.prod_congr rfl fun p _ => hAp_syl p
      _ = ∏ p ∈ n.primeFactors, p ^ (Nat.card C_F).factorization p :=
          Finset.prod_coe_sort n.primeFactors (fun p => p ^ (Nat.card C_F).factorization p)
      _ = ∏ p ∈ (Nat.card C_F).primeFactors, p ^ (Nat.card C_F).factorization p := by
          symm
          refine Finset.prod_subset (fun p hp => ?_) (fun p _ hpnot => ?_)
          · have hp_pr := (Nat.mem_primeFactors.mp hp).1
            have hp_dvd := ((Nat.mem_primeFactors.mp hp).2.1).trans
              (hG ▸ C_F.card_subgroup_dvd_card)
            exact Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, hn.ne'⟩
          · have h0 : (Nat.card C_F).factorization p = 0 :=
              Finsupp.notMem_support_iff.mp hpnot
            rw [h0, pow_zero]
      _ = Nat.card C_F := Nat.prod_factorization_pow_eq_self (Nat.card_pos (α := C_F)).ne'
  let mulM_to_A : Multiplicative M ≃* A :=
    { toFun := fun x p => Additive.toMul ((Multiplicative.toAdd x) p)
      invFun := fun a => Multiplicative.ofAdd (fun p => Additive.ofMul (a p))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  let ι_M : Multiplicative M →* C_F := ι_CF.comp mulM_to_A.toMonoidHom
  have hιM_bij : Function.Bijective ι_M := hι_bij.comp mulM_to_A.bijective
  let inlG : Multiplicative M →* G := C_F.subtype.comp ι_M
  let ext : GroupExtension (Multiplicative M) G Q :=
    { inl := inlG
      rightHom := rightH
      inl_injective := Subtype.val_injective.comp hιM_bij.1
      rightHom_surjective := hright_surj
      range_inl_eq_ker_rightHom := by
        rw [hker_eq]
        ext x
        simp only [inlG, MonoidHom.mem_range, MonoidHom.comp_apply, Subgroup.coe_subtype]
        exact ⟨fun ⟨m_el, hm⟩ => hm ▸ (ι_M m_el).2,
          fun hx => ⟨(Equiv.ofBijective ι_M hιM_bij).symm ⟨x, hx⟩,
            congrArg Subtype.val
              ((Equiv.ofBijective ι_M hιM_bij).apply_symm_apply ⟨x, hx⟩)⟩⟩ }
  refine ⟨ext, fun _ => rfl, ?_⟩
  intro σ q a
  let qa : M := @SMul.smul Q M (piCenterAction Q).toSMul q a
  have hsec_q : rightH (σ q) = q := σ.rightHom_section q
  have hα_σ : ∀ p : J, α_p p (σ q) = q.1 p :=
    fun p => congrFun (congrArg Subtype.val hsec_q) p
  have hCF_norm : C_F.Normal := hker_eq ▸ rightH.normal_ker
  let conj_CF : C_F →* C_F := (@MulAut.conjNormal G _ C_F hCF_norm (σ q)).toMonoidHom
  have hterm_CF : ∀ p : J,
      conj_CF (ι_p p (Additive.toMul (a p))) = ι_p p (Additive.toMul (qa p)) := by
    intro p
    apply Subtype.ext
    let _ : (N_G p).Normal := hN_norm p
    change σ q * (μ_iso p (Additive.toMul (a p)).1 : G) * (σ q)⁻¹ =
      (μ_iso p ((q.1 p) (Additive.toMul (a p)).1) : G)
    rw [← hα_σ p, ← conjViaIso_apply]
  have hconj_CF : conj_CF (∏ p : J, ι_p p (Additive.toMul (a p))) =
      ∏ p : J, ι_p p (Additive.toMul (qa p)) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun p _ => hterm_CF p
  have hconj_prod : σ q * ext.inl (Multiplicative.ofAdd a) * (σ q)⁻¹ =
      ext.inl (Multiplicative.ofAdd qa) :=
    congrArg (Subtype.val : C_F → G) hconj_CF
  calc σ q * ext.inl (Multiplicative.ofAdd a)
      = (σ q * ext.inl (Multiplicative.ofAdd a) * (σ q)⁻¹) * σ q := by group
    _ = ext.inl (Multiplicative.ofAdd qa) * σ q := by rw [hconj_prod]

lemma sigma_ker_apply_eq {P R A : Type*} [Group P] [Group R] [Group A]
    {s₁ s₂ : Σ ψ : P →* R, (ψ.ker →* A)} (h : s₁ = s₂)
    (x : P) (hx₁ : x ∈ s₁.1.ker) (hx₂ : x ∈ s₂.1.ker) :
    s₁.2 ⟨x, hx₁⟩ = s₂.2 ⟨x, hx₂⟩ := by
  cases h
  rfl

lemma coboundary_sub_cancel {M₀ : Type*} [AddCommGroup M₀]
    (u d1_rs d2_rs d1_r d2_r rd1_s rd2_s c1 c2 : M₀)
    (h1 : u + d1_rs = d1_r + rd1_s + c1)
    (h2 : u + d2_rs = d2_r + rd2_s + c2) :
    (rd2_s - rd1_s) - (d2_rs - d1_rs) + (d2_r - d1_r) = c1 - c2 := by
  have hsub : (u + d1_rs) - (u + d2_rs) = (d1_r + rd1_s + c1) - (d2_r + rd2_s + c2) :=
    congrArg₂ (· - ·) h1 h2
  calc (rd2_s - rd1_s) - (d2_rs - d1_rs) + (d2_r - d1_r)
      = (c1 - c2) - (((d1_r + rd1_s + c1) - (d2_r + rd2_s + c2)) -
          ((u + d1_rs) - (u + d2_rs))) := by abel
    _ = c1 - c2 := by rw [hsub, sub_self, sub_zero]

/-- Two extensions `1 → ∀ p, Z(K_p) → G_i → Q → 1` with identical Sylow-restriction codes
`(ψ_p, inc_p)` are isomorphic as groups. -/
lemma iso_of_same_local_code {n : ℕ}
    (P : ∀ _p : n.primeFactors, FiniteGrp.{0})
    (K_grp : ∀ _p : n.primeFactors, FiniteGrp.{0})
    (hK_pg : ∀ p : n.primeFactors, IsPGroup (p : ℕ) (K_grp p))
    (Q : Subgroup (∀ p : n.primeFactors, MulAut (K_grp p)))
    [Finite Q]
    (R_syl : ∀ p : n.primeFactors, Sylow (p : ℕ) Q)
    {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (ext₁ : GroupExtension
      (Multiplicative (∀ p : n.primeFactors, Additive ↥(Subgroup.center (K_grp p)))) G₁ Q)
    (ext₂ : GroupExtension
      (Multiplicative (∀ p : n.primeFactors, Additive ↥(Subgroup.center (K_grp p)))) G₂ Q)
    (hext₁ : ∀ (σ : ext₁.Section) (q : Q)
      (a : ∀ p : n.primeFactors, Additive ↥(Subgroup.center (K_grp p))),
        σ q * ext₁.inl (Multiplicative.ofAdd a) =
          ext₁.inl (Multiplicative.ofAdd (@SMul.smul Q _ (piCenterAction Q).toSMul q a)) * σ q)
    (hext₂ : ∀ (σ : ext₂.Section) (q : Q)
      (a : ∀ p : n.primeFactors, Additive ↥(Subgroup.center (K_grp p))),
        σ q * ext₂.inl (Multiplicative.ofAdd a) =
          ext₂.inl (Multiplicative.ofAdd (@SMul.smul Q _ (piCenterAction Q).toSMul q a)) * σ q)
    (m₁ : ∀ p : n.primeFactors, P p →* G₁)
    (m₂ : ∀ p : n.primeFactors, P p →* G₂)
    (ψ₁ : ∀ p : n.primeFactors, P p →* ↥(R_syl p : Subgroup Q))
    (ψ₂ : ∀ p : n.primeFactors, P p →* ↥(R_syl p : Subgroup Q))
    (hψ₁_surj : ∀ p, Function.Surjective (ψ₁ p))
    (hψ₁_val : ∀ p x, (ψ₁ p x).1 = ext₁.rightHom (m₁ p x))
    (hψ₂_val : ∀ p x, (ψ₂ p x).1 = ext₂.rightHom (m₂ p x))
    (inc₁ : ∀ p : n.primeFactors, (ψ₁ p).ker →* ↥(Subgroup.center (K_grp p)))
    (inc₂ : ∀ p : n.primeFactors, (ψ₂ p).ker →* ↥(Subgroup.center (K_grp p)))
    (hinc₁ : ∀ (p : n.primeFactors) (k : (ψ₁ p).ker),
      m₁ p k.1 = ext₁.inl (Multiplicative.ofAdd
        (Function.update (0 : ∀ q : n.primeFactors, Additive ↥(Subgroup.center (K_grp q)))
          p (Additive.ofMul (inc₁ p k)))))
    (hinc₂ : ∀ (p : n.primeFactors) (k : (ψ₂ p).ker),
      m₂ p k.1 = ext₂.inl (Multiplicative.ofAdd
        (Function.update (0 : ∀ q : n.primeFactors, Additive ↥(Subgroup.center (K_grp q)))
          p (Additive.ofMul (inc₂ p k)))))
    (hcode_eq : ∀ p : n.primeFactors,
      (⟨ψ₁ p, inc₁ p⟩ : Σ ψ : P p →* ↥(R_syl p : Subgroup Q),
        (ψ.ker →* ↥(Subgroup.center (K_grp p)))) = ⟨ψ₂ p, inc₂ p⟩) :
    Nonempty (G₁ ≃* G₂) := by
  classical
  let J := n.primeFactors
  let A_p (p : J) := Subgroup.center (K_grp p)
  let M_p (p : J) := Additive ↥(A_p p)
  let M := ∀ p : J, M_p p
  letI : DistribMulAction Q M := piCenterAction Q
  let σ₁ := ext₁.surjInvRightHom
  let σ₂ := ext₂.surjInvRightHom
  let c₁ := factorSet (M := M) ext₁ σ₁
  let c₂ := factorSet (M := M) ext₂ σ₂
  have hact₁ := hext₁ σ₁
  have hact₂ := hext₂ σ₂
  have hcoc₁ := factorSet_cocycle (M := M) ext₁ σ₁ hact₁
  have hcoc₂ := factorSet_cocycle (M := M) ext₂ σ₂ hact₂
  have hex_Bp : ∀ p : J, ∃ Bp : Q → M_p p, ∀ x y : Q,
      @SMul.smul Q (M_p p) (coordCenterAction Q p).toSMul x (Bp y) - Bp (x * y) + Bp x =
        c₁ x y p - c₂ x y p := by
    intro p
    letI : DistribMulAction Q (M_p p) := coordCenterAction Q p
    have hp_pr := Nat.prime_of_mem_primeFactors p.2
    have : Fact (p : ℕ).Prime := ⟨hp_pr⟩
    let R_p : Subgroup Q := (R_syl p : Subgroup Q)
    let _ : Fintype (Q ⧸ R_p) := Fintype.ofFinite _
    have hinv_p : Function.Bijective (fun z : M_p p => Fintype.card (Q ⧸ R_p) • z) := by
      apply coprime_nsmul_bijective
      have hnot_dvd : ¬ (p : ℕ) ∣ Fintype.card (Q ⧸ R_p) := by
        rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
        exact (R_syl p).not_dvd_index
      obtain ⟨z_exp, hz_card⟩ := ((hK_pg p).to_subgroup (A_p p)).exists_card_eq
      have hM_card : Nat.card (M_p p) = (p : ℕ) ^ z_exp :=
        (Nat.card_congr Additive.toMul).trans hz_card
      rw [hM_card]
      exact ((hp_pr.coprime_iff_not_dvd.mpr hnot_dvd).symm).pow_right z_exp
    let c₁_p (x y : Q) : M_p p := c₁ x y p
    let c₂_p (x y : Q) : M_p p := c₂ x y p
    have hcl₁_p : ∀ x y z : Q, x • c₁_p y z - c₁_p (x * y) z + c₁_p x (y * z) - c₁_p x y = 0 :=
      fun x y z => congrFun (hcoc₁ x y z) p
    have hcl₂_p : ∀ x y z : Q, x • c₂_p y z - c₂_p (x * y) z + c₂_p x (y * z) - c₂_p x y = 0 :=
      fun x y z => congrFun (hcoc₂ x y z) p
    have hloc_p := hcode_eq p
    have hψ_eq : ψ₁ p = ψ₂ p := congrArg Sigma.fst hloc_p
    choose y_r hy_r using fun r : R_p => hψ₁_surj p r
    have hy_r2 : ∀ r : R_p, ψ₂ p (y_r r) = r := fun r => by
      rw [← hψ_eq]
      exact hy_r r
    choose d₁_r hnf₁ using fun r : R_p =>
      exists_normalForm_eq_of_rightHom (M := M) ext₁ σ₁ (m₁ p (y_r r)) r.1
        ((hψ₁_val p (y_r r)).symm.trans (congrArg Subtype.val (hy_r r)))
    choose d₂_r hnf₂ using fun r : R_p =>
      exists_normalForm_eq_of_rightHom (M := M) ext₂ σ₂ (m₂ p (y_r r)) r.1
        ((hψ₂_val p (y_r r)).symm.trans (congrArg Subtype.val (hy_r2 r)))
    have hk_mem₁ : ∀ r s : R_p, (y_r r * y_r s) * (y_r (r * s))⁻¹ ∈ (ψ₁ p).ker := by
      intro r s
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hy_r r, hy_r s, hy_r (r * s),
        mul_inv_cancel]
    have hk_mem₂ : ∀ r s : R_p, (y_r r * y_r s) * (y_r (r * s))⁻¹ ∈ (ψ₂ p).ker := by
      intro r s
      rw [← hψ_eq]
      exact hk_mem₁ r s
    have hinc_apply_eq : ∀ r s : R_p,
        inc₁ p ⟨_, hk_mem₁ r s⟩ = inc₂ p ⟨_, hk_mem₂ r s⟩ :=
      fun r s => sigma_ker_apply_eq hloc_p _ (hk_mem₁ r s) (hk_mem₂ r s)
    let b_p (r : R_p) : M_p p := d₂_r r p - d₁_r r p
    have hlocal : ∀ r s : R_p, (r : Q) • b_p s - b_p (r * s) + b_p r = c₁_p r s - c₂_p r s := by
      intro r s
      let k_elem := (y_r r * y_r s) * (y_r (r * s))⁻¹
      have hy_mul : y_r r * y_r s = k_elem * y_r (r * s) := by dsimp [k_elem]; group
      have eq₁ : normalForm (M := M) ext₁ σ₁
          (Function.update (0 : M) p (Additive.ofMul (inc₁ p ⟨k_elem, hk_mem₁ r s⟩)) +
            d₁_r (r * s), (r * s).1) =
          normalForm (M := M) ext₁ σ₁
            (d₁_r r + @SMul.smul Q M (piCenterAction Q).toSMul r.1 (d₁_r s) + c₁ r.1 s.1,
              r.1 * s.1) := by
        have lhs₁ : m₁ p (y_r r) * m₁ p (y_r s) =
            normalForm (M := M) ext₁ σ₁
              (Function.update (0 : M) p (Additive.ofMul (inc₁ p ⟨k_elem, hk_mem₁ r s⟩)) +
                d₁_r (r * s), (r * s).1) := by
          rw [← map_mul, hy_mul, map_mul, hinc₁ p ⟨k_elem, hk_mem₁ r s⟩, hnf₁ (r * s)]
          unfold normalForm
          rw [← mul_assoc, ← map_mul]
          rfl
        have rhs₁ : m₁ p (y_r r) * m₁ p (y_r s) =
            normalForm (M := M) ext₁ σ₁
              (d₁_r r + @SMul.smul Q M (piCenterAction Q).toSMul r.1 (d₁_r s) + c₁ r.1 s.1,
                r.1 * s.1) := by
          rw [hnf₁ r, hnf₁ s]
          exact normalForm_mul (M := M) ext₁ σ₁ hact₁ _ _ _ _
        exact lhs₁.symm.trans rhs₁
      have eq₂ : normalForm (M := M) ext₂ σ₂
          (Function.update (0 : M) p (Additive.ofMul (inc₂ p ⟨k_elem, hk_mem₂ r s⟩)) +
            d₂_r (r * s), (r * s).1) =
          normalForm (M := M) ext₂ σ₂
            (d₂_r r + @SMul.smul Q M (piCenterAction Q).toSMul r.1 (d₂_r s) + c₂ r.1 s.1,
              r.1 * s.1) := by
        have lhs₂ : m₂ p (y_r r) * m₂ p (y_r s) =
            normalForm (M := M) ext₂ σ₂
              (Function.update (0 : M) p (Additive.ofMul (inc₂ p ⟨k_elem, hk_mem₂ r s⟩)) +
                d₂_r (r * s), (r * s).1) := by
          rw [← map_mul, hy_mul, map_mul, hinc₂ p ⟨k_elem, hk_mem₂ r s⟩, hnf₂ (r * s)]
          unfold normalForm
          rw [← mul_assoc, ← map_mul]
          rfl
        have rhs₂ : m₂ p (y_r r) * m₂ p (y_r s) =
            normalForm (M := M) ext₂ σ₂
              (d₂_r r + @SMul.smul Q M (piCenterAction Q).toSMul r.1 (d₂_r s) + c₂ r.1 s.1,
                r.1 * s.1) := by
          rw [hnf₂ r, hnf₂ s]
          exact normalForm_mul (M := M) ext₂ σ₂ hact₂ _ _ _ _
        exact lhs₂.symm.trans rhs₂
      have hp₁ := congrFun (congrArg Prod.fst ((normalForm_bijective (M := M) ext₁ σ₁).1 eq₁)) p
      have hp₂ := congrFun (congrArg Prod.fst ((normalForm_bijective (M := M) ext₂ σ₂).1 eq₂)) p
      change Function.update (0 : M) p (Additive.ofMul (inc₁ p ⟨k_elem, hk_mem₁ r s⟩)) p +
          d₁_r (r * s) p =
        d₁_r r p + (r : Q) • d₁_r s p + c₁_p r s at hp₁
      change Function.update (0 : M) p (Additive.ofMul (inc₂ p ⟨k_elem, hk_mem₂ r s⟩)) p +
          d₂_r (r * s) p =
        d₂_r r p + (r : Q) • d₂_r s p + c₂_p r s at hp₂
      rw [Function.update_self] at hp₁ hp₂
      rw [hinc_apply_eq r s] at hp₁
      dsimp only [b_p]
      rw [smul_sub]
      exact coboundary_sub_cancel _ _ _ _ _ _ _ _ _ hp₁ hp₂
    exact two_cocycles_equiv_of_restriction R_p hinv_p c₁_p c₂_p hcl₁_p hcl₂_p b_p hlocal
  choose Bp hBp using hex_Bp
  let B_glob (q : Q) : M := fun p => Bp p q
  have hB_glob : ∀ x y : Q,
      @SMul.smul Q M (piCenterAction Q).toSMul x (B_glob y) - B_glob (x * y) + B_glob x =
        c₁ x y - c₂ x y :=
    fun x y => funext fun p => hBp p x y
  exact mulEquiv_of_global_coboundary (M := M) ext₁ σ₁ ext₂ σ₂ hact₁ hact₂ B_glob hB_glob

/-- Standalone Sylow-restriction cohomology coding bound: for fixed `(P_p, K_p, Q)`, at most
`n^(2 * μ)` pairwise non-isomorphic extensions `1 → ∀ p, Z(K_p) → G → Q → 1` of order `n`
can realize the Sylow profile `(P_p)`. -/
lemma local_sylow_code_bound {n μ : ℕ} (hn : 0 < n)
    (hμ_ge : ∀ p : n.primeFactors, n.factorization (p : ℕ) ≤ μ)
    (hprod_n : (∏ p : n.primeFactors, (p : ℕ) ^ n.factorization (p : ℕ)) = n)
    (P : ∀ _p : n.primeFactors, FiniteGrp.{0})
    (hP_card : ∀ p : n.primeFactors, Nat.card (P p) = (p : ℕ) ^ n.factorization (p : ℕ))
    (K_grp : ∀ _p : n.primeFactors, FiniteGrp.{0})
    (hK_pg : ∀ p : n.primeFactors, IsPGroup (p : ℕ) (K_grp p))
    (hK_le : ∀ p : n.primeFactors, Nat.card (K_grp p) ≤ (p : ℕ) ^ n.factorization (p : ℕ))
    (Q : Subgroup (∀ p : n.primeFactors, MulAut (K_grp p)))
    {ι : Type*} [Finite ι] [Nonempty ι]
    (G_i : ι → FiniteGrp.{0})
    (hG_card : ∀ i : ι, Nat.card (G_i i) = n)
    (syl_i : ∀ (i : ι) (p : n.primeFactors), Sylow (p : ℕ) (G_i i))
    (mark_i : ∀ (i : ι) (p : n.primeFactors), P p →* G_i i)
    (_hmark_inj : ∀ (i : ι) (p : n.primeFactors), Function.Injective (mark_i i p))
    (hmark_range : ∀ (i : ι) (p : n.primeFactors), (mark_i i p).range = (syl_i i p : Subgroup (G_i i)))
    (ext_i : ∀ i : ι,
      GroupExtension (Multiplicative (∀ p : n.primeFactors, Additive ↥(Subgroup.center (K_grp p))))
        (G_i i) Q)
    (hext_act : ∀ (i : ι) (σ : (ext_i i).Section) (q : Q)
      (a : ∀ p : n.primeFactors, Additive ↥(Subgroup.center (K_grp p))),
        σ q * (ext_i i).inl (Multiplicative.ofAdd a) =
          (ext_i i).inl (Multiplicative.ofAdd (@SMul.smul Q _ (piCenterAction Q).toSMul q a)) * σ q) :
    ∃ (Code : Type) (_ : Finite Code) (encode : ι → Code),
      Nat.card Code ≤ n ^ (2 * μ) ∧
      ∀ i₁ i₂ : ι, encode i₁ = encode i₂ → Nonempty (G_i i₁ ≃* G_i i₂) := by
  classical
  let J := n.primeFactors
  let A_p (p : J) := Subgroup.center (K_grp p)
  let M_p (p : J) := Additive ↥(A_p p)
  let M := ∀ p : J, M_p p
  letI : ∀ p : J, Finite (MulAut (K_grp p)) := fun _ =>
    Finite.of_injective (fun φ => (φ : _ → _)) DFunLike.coe_injective
  letI : Finite (∀ p : J, MulAut (K_grp p)) := Pi.finite
  letI : Finite Q := Subtype.finite
  let R_syl (p : J) : Sylow (p : ℕ) Q := by
    haveI : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    exact default
  let i_ref : ι := Classical.arbitrary ι
  have hQ_dvd_n : Nat.card Q ∣ n := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (ext_i i_ref).rightHom.ker
    have hquot : Nat.card (G_i i_ref ⧸ (ext_i i_ref).rightHom.ker) = Nat.card Q :=
      Nat.card_congr
        (QuotientGroup.quotientKerEquivOfSurjective (ext_i i_ref).rightHom
          (ext_i i_ref).rightHom_surjective).toEquiv
    rw [hG_card i_ref, hquot] at hmul
    exact ⟨Nat.card (ext_i i_ref).rightHom.ker, hmul⟩
  have hRsyl_card_le : ∀ p : J,
      Nat.card ↥(R_syl p : Subgroup Q) ≤ (p : ℕ) ^ n.factorization (p : ℕ) := by
    intro p
    have hp := Nat.prime_of_mem_primeFactors p.2
    have : Fact (p : ℕ).Prime := ⟨hp⟩
    rw [Sylow.card_eq_multiplicity]
    apply Nat.pow_le_pow_right hp.pos
    exact (Nat.factorization_le_iff_dvd (Nat.card_pos (α := Q)).ne' hn.ne').mpr hQ_dvd_n _
  have hex_m' : ∀ (i : ι) (p : J),
      ∃ m' : P p →* G_i i,
        ((ext_i i).rightHom.comp m').range = (R_syl p : Subgroup Q) := by
    intro i p
    have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    let S_img : Sylow (p : ℕ) Q := (syl_i i p).mapSurjective (ext_i i).rightHom_surjective
    obtain ⟨q_c, hq_c⟩ := MulAction.exists_smul_eq Q S_img (R_syl p)
    obtain ⟨g_c, hg_c⟩ := (ext_i i).rightHom_surjective q_c
    let m' : P p →* G_i i := (MulAut.conj g_c).toMonoidHom.comp (mark_i i p)
    refine ⟨m', ?_⟩
    have hS_range : (S_img : Subgroup Q) = ((ext_i i).rightHom.comp (mark_i i p)).range := by
      change (syl_i i p : Subgroup (G_i i)).map (ext_i i).rightHom = _
      rw [← hmark_range i p, MonoidHom.range_comp]
    have hsmul_def : (q_c • S_img : Sylow (p : ℕ) Q).toSubgroup =
        (S_img : Subgroup Q).map (MulAut.conj q_c).toMonoidHom := by
      ext x
      change x ∈ (MulAut.conj q_c • (S_img : Subgroup Q) : Subgroup Q) ↔ _
      rw [Subgroup.pointwise_smul_def]
      rfl
    rw [← hq_c, hsmul_def, hS_range]
    ext x
    simp only [m', MonoidHom.mem_range, Subgroup.mem_map, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← hg_c, map_mul, map_inv]
    exact ⟨fun ⟨y, hy⟩ => ⟨(ext_i i).rightHom (mark_i i p y), ⟨y, rfl⟩, hy⟩,
      fun ⟨_, ⟨y, rfl⟩, hy⟩ => ⟨y, hy⟩⟩
  choose m'Of hm'_range using hex_m'
  let LocalCode := ∀ p : J, Σ ψ : P p →* ↥(R_syl p : Subgroup Q), (ψ.ker →* ↥(A_p p))
  let _ : ∀ p : J, Finite (P p →* ↥(R_syl p : Subgroup Q)) := fun _ =>
    Finite.of_injective (fun f => (f : _ → _)) DFunLike.coe_injective
  let _ : ∀ (p : J) (ψ : P p →* ↥(R_syl p : Subgroup Q)), Finite (ψ.ker →* ↥(A_p p)) :=
    fun _ _ => Finite.of_injective (fun f => (f : _ → _)) DFunLike.coe_injective
  let _ : ∀ p : J, Finite (Σ ψ : P p →* ↥(R_syl p : Subgroup Q), (ψ.ker →* ↥(A_p p))) :=
    fun _ => Finite.instSigma
  let finCode : Finite LocalCode := Pi.finite
  let ψOf (i : ι) (p : J) : P p →* ↥(R_syl p : Subgroup Q) :=
    { toFun := fun x => ⟨(ext_i i).rightHom (m'Of i p x), (hm'_range i p).le ⟨x, rfl⟩⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
  have hψ_surj : ∀ (i : ι) (p : J), Function.Surjective (ψOf i p) := by
    intro i p r
    obtain ⟨x, hx⟩ := (hm'_range i p).ge r.2
    exact ⟨x, Subtype.ext hx⟩
  let proj_A (q : J) : Multiplicative M →* ↥(A_p q) :=
    { toFun := fun x => Additive.toMul ((Multiplicative.toAdd x) q)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hex_inc : ∀ (i : ι) (p : J),
      ∃ inc : (ψOf i p).ker →* ↥(A_p p),
        ∀ k : (ψOf i p).ker,
          m'Of i p k.1 =
            (ext_i i).inl (Multiplicative.ofAdd (Function.update (0 : M) p (Additive.ofMul (inc k)))) := by
    intro i p
    let inl_equiv : Multiplicative M ≃* (ext_i i).inl.range :=
      MonoidHom.ofInjective (ext_i i).inl_injective
    let liftM : (ψOf i p).ker →* Multiplicative M :=
      { toFun := fun k => inl_equiv.symm ⟨m'Of i p k.1, by
          rw [(ext_i i).range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
          exact congrArg Subtype.val k.2⟩
        map_one' := by
          apply inl_equiv.injective
          apply Subtype.ext
          simp
        map_mul' := fun x y => by
          apply inl_equiv.injective
          apply Subtype.ext
          simp }
    have hvanish : ∀ (k : (ψOf i p).ker) (q : J), q ≠ p → (Multiplicative.toAdd (liftM k)) q = 0 := by
      intro k q hqp
      have hp_pr := Nat.prime_of_mem_primeFactors p.2
      have hq_pr := Nat.prime_of_mem_primeFactors q.2
      have hp_ker : IsPGroup (p : ℕ) (ψOf i p).ker :=
        (IsPGroup.of_card (hP_card p)).to_subgroup _
      obtain ⟨r₁, hr₁⟩ := hp_ker k
      let c_q : ↥(A_p q) := proj_A q (liftM k)
      obtain ⟨r₂, hr₂⟩ := ((hK_pg q).to_subgroup (A_p q)) c_q
      have hpow1 : c_q ^ ((p : ℕ) ^ r₁) = 1 := by
        change (proj_A q (liftM k)) ^ ((p : ℕ) ^ r₁) = 1
        rw [← map_pow, ← map_pow, hr₁, map_one, map_one]
      have hcop : Nat.Coprime ((p : ℕ) ^ r₁) ((q : ℕ) ^ r₂) :=
        Nat.coprime_pow_primes r₁ r₂ hp_pr hq_pr (fun h => hqp (Subtype.ext h.symm))
      have hd1 : orderOf c_q ∣ (p : ℕ) ^ r₁ := orderOf_dvd_of_pow_eq_one hpow1
      have hd2 : orderOf c_q ∣ (q : ℕ) ^ r₂ := orderOf_dvd_of_pow_eq_one hr₂
      have hc1 : c_q = 1 :=
        orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2))
      exact congrArg Additive.ofMul hc1
    let inc : (ψOf i p).ker →* ↥(A_p p) := (proj_A p).comp liftM
    refine ⟨inc, fun k => ?_⟩
    have hupd : Multiplicative.ofAdd (Function.update (0 : M) p (Additive.ofMul (inc k))) = liftM k := by
      apply Multiplicative.toAdd.injective
      funext q
      by_cases hqp : q = p
      · subst hqp
        change Function.update (0 : M) q (Additive.ofMul (inc k)) q =
          (Multiplicative.toAdd (liftM k)) q
        rw [Function.update_self]
        rfl
      · change Function.update (0 : M) p (Additive.ofMul (inc k)) q =
          (Multiplicative.toAdd (liftM k)) q
        rw [Function.update_of_ne hqp, Pi.zero_apply, hvanish k q hqp]
    rw [hupd]
    have h := inl_equiv.apply_symm_apply ⟨m'Of i p k.1, by
      rw [(ext_i i).range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
      exact congrArg Subtype.val k.2⟩
    exact (congrArg Subtype.val h).symm
  choose incOf hincOf using hex_inc
  let encode (i : ι) : LocalCode := fun p => ⟨ψOf i p, incOf i p⟩
  have hcard_code : Nat.card LocalCode ≤ n ^ (2 * μ) := by
    rw [Nat.card_pi]
    calc (∏ p : J, Nat.card (Σ ψ : P p →* ↥(R_syl p : Subgroup Q), (ψ.ker →* ↥(A_p p))))
        ≤ ∏ p : J, (((p : ℕ) ^ n.factorization (p : ℕ)) ^ μ *
            ((p : ℕ) ^ n.factorization (p : ℕ)) ^ μ) := by
          apply Finset.prod_le_prod'
          intro p _
          have hp_pr := Nat.prime_of_mem_primeFactors p.2
          have hfib_ψ : ∀ ψ : P p →* ↥(R_syl p : Subgroup Q),
              Nat.card (ψ.ker →* ↥(A_p p)) ≤ ((p : ℕ) ^ n.factorization (p : ℕ)) ^ μ := by
            intro ψ
            have hdvd_ker : Nat.card ψ.ker ∣ (p : ℕ) ^ n.factorization (p : ℕ) :=
              hP_card p ▸ ψ.ker.card_subgroup_dvd_card
            have hAp_le : Nat.card ↥(A_p p) ≤ (p : ℕ) ^ n.factorization (p : ℕ) :=
              (Subgroup.card_le_of_le le_top).trans
                (Subgroup.card_top.trans_le (hK_le p))
            exact (card_hom_from_pGroup_le hp_pr hdvd_ker (hμ_ge p)).trans
              (Nat.pow_le_pow_left hAp_le μ)
          have hψ_card : Nat.card (P p →* ↥(R_syl p : Subgroup Q)) ≤
              ((p : ℕ) ^ n.factorization (p : ℕ)) ^ μ :=
            (card_hom_from_pGroup_le hp_pr (dvd_of_eq (hP_card p)) (hμ_ge p)).trans
              (Nat.pow_le_pow_left (hRsyl_card_le p) μ)
          calc Nat.card (Σ ψ : P p →* ↥(R_syl p : Subgroup Q), (ψ.ker →* ↥(A_p p)))
              ≤ Nat.card (P p →* ↥(R_syl p : Subgroup Q)) *
                  ((p : ℕ) ^ n.factorization (p : ℕ)) ^ μ :=
                card_le_mul_of_fiber_le Sigma.fst _ (fun ψ => by
                  let eqv : {s : Σ ψ' : P p →* ↥(R_syl p : Subgroup Q), (ψ'.ker →* ↥(A_p p)) //
                      s.1 = ψ} ≃ (ψ.ker →* ↥(A_p p)) :=
                    { toFun := fun s => s.2 ▸ s.1.2
                      invFun := fun f => ⟨⟨ψ, f⟩, rfl⟩
                      left_inv := fun ⟨⟨_, _⟩, rfl⟩ => rfl
                      right_inv := fun _ => rfl }
                  exact (Nat.card_congr eqv).trans_le (hfib_ψ ψ))
            _ ≤ ((p : ℕ) ^ n.factorization (p : ℕ)) ^ μ *
                  ((p : ℕ) ^ n.factorization (p : ℕ)) ^ μ :=
                Nat.mul_le_mul_right _ hψ_card
      _ = ∏ p : J, ((p : ℕ) ^ n.factorization (p : ℕ)) ^ (2 * μ) := by
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [← pow_add, two_mul]
      _ = (∏ p : J, (p : ℕ) ^ n.factorization (p : ℕ)) ^ (2 * μ) := prod_pow_univ _ _
      _ = n ^ (2 * μ) := by rw [hprod_n]
  refine ⟨LocalCode, finCode, encode, hcard_code, fun i₁ i₂ hloc => ?_⟩
  exact iso_of_same_local_code P K_grp hK_pg Q R_syl (ext_i i₁) (ext_i i₂)
    (hext_act i₁) (hext_act i₂) (m'Of i₁) (m'Of i₂) (ψOf i₁) (ψOf i₂)
    (hψ_surj i₁) (fun _ _ => rfl) (fun _ _ => rfl) (incOf i₁) (incOf i₂)
    (hincOf i₁) (hincOf i₂) (fun p => congrFun hloc p)

end OMA.SolvableNilpotentAssembly

lemma step_H3 :
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  classical
  rintro ⟨C₂, D₂, hAutBound⟩
  refine ⟨C₂ + D₂ + 3, C₂, fun n hn => ?_⟩
  let TargetSet : Set FiniteGrp.{0} :=
    {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsSolvable G ∧
      (∃ v : Fin (n.primeFactors.sup n.factorization + 1) → G,
        Subgroup.closure (Set.range v) = ⊤) ∧
      ∃ F : Subgroup G, F.Normal ∧ Group.IsNilpotent F ∧
        Subgroup.centralizer (F : Set G) ≤ F}
  have hsub_order : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' TargetSet ⊆
      OMA.SolvableNilpotentAssembly.orderClasses n := by
    rintro _ ⟨G, hG, rfl⟩
    exact ⟨G, hG.1, rfl⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn_gt1
  · have hle1 : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' TargetSet).ncard ≤ 1 := by
      calc (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' TargetSet).ncard
          ≤ (OMA.SolvableNilpotentAssembly.orderClasses 1).ncard :=
            Set.ncard_le_ncard hsub_order (OMA.SolvableNilpotentAssembly.orderClasses_finite 1)
        _ = g 1 := rfl
        _ = 1 := OMA.SolvableNilpotentAssembly.g_one_eq_one
    have hrhs1 : 1 ≤ 1 ^ ((C₂ + D₂ + 3) * ((1 : ℕ).primeFactors.sup (1 : ℕ).factorization) + C₂) *
        ∏ p ∈ (1 : ℕ).primeFactors, g (p ^ (1 : ℕ).factorization p) := by simp
    exact hle1.trans hrhs1
  · let J := n.primeFactors
    let μ := n.primeFactors.sup n.factorization
    let m := μ + 1
    have hm1 : 1 ≤ m := Nat.le_add_left 1 μ
    have hμ_ge : ∀ p : J, n.factorization (p : ℕ) ≤ μ :=
      fun p => Finset.le_sup (f := n.factorization) p.2
    have hprod_n : (∏ p : J, (p : ℕ) ^ n.factorization (p : ℕ)) = n := by
      rw [Finset.prod_coe_sort n.primeFactors (fun p => p ^ n.factorization p)]
      exact Nat.prod_factorization_pow_eq_self hn.ne'
    let ClassesT := ↥(Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' TargetSet)
    have hfin_order : (OMA.SolvableNilpotentAssembly.orderClasses n).Finite :=
      OMA.SolvableNilpotentAssembly.orderClasses_finite n
    have hfin_T : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' TargetSet).Finite :=
      hfin_order.subset hsub_order
    let _ : Finite ClassesT := hfin_T.to_subtype
    let Profile := ∀ p : J,
      ↥(OMA.SolvableNilpotentAssembly.orderClasses ((p : ℕ) ^ n.factorization (p : ℕ)))
    let _ : ∀ p : J,
        Finite ↥(OMA.SolvableNilpotentAssembly.orderClasses ((p : ℕ) ^ n.factorization (p : ℕ))) :=
      fun _ => (OMA.SolvableNilpotentAssembly.orderClasses_finite _).to_subtype
    let _ : Finite Profile := Pi.finite
    have hProfile_card : Nat.card Profile = ∏ p ∈ n.primeFactors, g (p ^ n.factorization p) := by
      rw [Nat.card_pi, Finset.prod_coe_sort n.primeFactors
        (fun p => Nat.card ↥(OMA.SolvableNilpotentAssembly.orderClasses (p ^ n.factorization p)))]
      exact Finset.prod_congr rfl fun _ _ => Nat.card_coe_set_eq _
    let repG (z : ClassesT) : FiniteGrp.{0} := z.2.choose
    have hrep_mem : ∀ z : ClassesT, repG z ∈ TargetSet := fun z => z.2.choose_spec.1
    have hrep_cls : ∀ z : ClassesT, OMA.SolvableNilpotentAssembly.cls (repG z) = z.1 :=
      fun z => z.2.choose_spec.2
    let sylRep (z : ClassesT) (p : J) : Sylow (p : ℕ) (repG z) := by
      haveI : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
      exact default
    let profileOf (z : ClassesT) : Profile := fun p =>
      ⟨OMA.SolvableNilpotentAssembly.cls (FiniteGrp.of ↥(sylRep z p : Subgroup (repG z))), by
        have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
        refine ⟨FiniteGrp.of ↥(sylRep z p : Subgroup (repG z)), ?_, rfl⟩
        change Nat.card ↥(sylRep z p : Subgroup (repG z)) = (p : ℕ) ^ n.factorization (p : ℕ)
        rw [Sylow.card_eq_multiplicity, (hrep_mem z).1]⟩
    have hProf_fiber : ∀ prof : Profile,
        Nat.card {z : ClassesT // profileOf z = prof} ≤
          n ^ ((C₂ + D₂ + 3) * μ + C₂) := by
      intro prof
      let P (p : J) : FiniteGrp.{0} := (prof p).2.choose
      have hP_card : ∀ p : J, Nat.card (P p) = (p : ℕ) ^ n.factorization (p : ℕ) :=
        fun p => (prof p).2.choose_spec.1
      have hP_cls : ∀ p : J, OMA.SolvableNilpotentAssembly.cls (P p) = (prof p).1 :=
        fun p => (prof p).2.choose_spec.2
      let ZProf := {z : ClassesT // profileOf z = prof}
      let _ : Finite ZProf := Finite.of_injective Subtype.val Subtype.val_injective
      have hex_mark : ∀ (z : ZProf) (p : J),
          ∃ mk_p : P p →* repG z.1, Function.Injective mk_p ∧
            mk_p.range = (sylRep z.1 p : Subgroup (repG z.1)) := by
        intro z p
        have hcls_eq : OMA.SolvableNilpotentAssembly.cls (P p) =
            OMA.SolvableNilpotentAssembly.cls (FiniteGrp.of ↥(sylRep z.1 p : Subgroup (repG z.1))) :=
          (hP_cls p).trans (congrArg Subtype.val (congrFun z.2 p)).symm
        let iso_p : P p ≃* ↥(sylRep z.1 p : Subgroup (repG z.1)) :=
          ((inducedFunctor FiniteGrp.toGrp).mapIso
            (Classical.choice (Quotient.exact hcls_eq))).groupIsoToMulEquiv
        let mk_p : P p →* repG z.1 :=
          (sylRep z.1 p : Subgroup (repG z.1)).subtype.comp iso_p.toMonoidHom
        refine ⟨mk_p, Subtype.val_injective.comp iso_p.injective, ?_⟩
        ext x
        simp only [mk_p, MonoidHom.mem_range, MonoidHom.comp_apply, Subgroup.coe_subtype]
        exact ⟨fun ⟨y, hy⟩ => hy ▸ (iso_p y).2, fun hx => ⟨iso_p.symm ⟨x, hx⟩, by simp⟩⟩
      choose markZ hmarkZ_inj hmarkZ_range using hex_mark
      let vZ (z : ZProf) : Fin m → repG z.1 := (hrep_mem z.1).2.2.1.choose
      have hvZ_gen : ∀ z : ZProf, Subgroup.closure (Set.range (vZ z)) = ⊤ :=
        fun z => (hrep_mem z.1).2.2.1.choose_spec
      let FZ (z : ZProf) : Subgroup (repG z.1) := (hrep_mem z.1).2.2.2.choose
      have hFZ_spec : ∀ z : ZProf, (FZ z).Normal ∧ Group.IsNilpotent (FZ z) ∧
          Subgroup.centralizer (FZ z : Set (repG z.1)) ≤ FZ z :=
        fun z => (hrep_mem z.1).2.2.2.choose_spec
      have hdecompZ : ∀ z : ZProf,
          ∃ N_G : ∀ _p : J, Subgroup (repG z.1),
            (∀ p, N_G p ≤ FZ z) ∧ (∀ p, (N_G p).Normal) ∧
            (∀ p : J, IsPGroup (p : ℕ) (N_G p)) ∧
            (∀ (p : J) (Q : Subgroup (FZ z)),
              IsPGroup (p : ℕ) Q → Q.map (FZ z).subtype ≤ N_G p) ∧
            (⨆ p : J, N_G p) = FZ z ∧
            (∀ p q : J, p ≠ q → ∀ x ∈ N_G p, ∀ y ∈ N_G q, x * y = y * x) := by
        intro z
        let _ : (FZ z).Normal := (hFZ_spec z).1
        let _ : Group.IsNilpotent (FZ z) := (hFZ_spec z).2.1
        exact OMA.SolvableNilpotentAssembly.nilpotent_sylow_decomp (hrep_mem z.1).1 (FZ z)
      choose NZ hNZ_leF hNZ_norm hNZ_pg hNZ_max hNZ_sup hNZ_comm using hdecompZ
      have hNZ_le_mark : ∀ (z : ZProf) (p : J), NZ z p ≤ (markZ z p).range := by
        intro z p
        have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
        let _ : (NZ z p).Normal := hNZ_norm z p
        rw [hmarkZ_range z p]
        exact (hNZ_pg z p).le_sylow_of_normal (sylRep z.1 p)
      let KType := ∀ p : J, {K : Subgroup (P p) // K.Normal}
      let _ : ∀ p : J, Finite (Subgroup (P p)) := fun p =>
        Finite.of_injective (fun K : Subgroup (P p) => (K : Set (P p))) SetLike.coe_injective
      let _ : ∀ p : J, Finite {K : Subgroup (P p) // K.Normal} := fun _ =>
        Finite.of_injective Subtype.val Subtype.val_injective
      let _ : Finite KType := Pi.finite
      let kOf (z : ZProf) : KType := fun p =>
        ⟨(NZ z p).comap (markZ z p), ⟨fun x hx g => by
          change markZ z p (g * x * g⁻¹) ∈ NZ z p
          rw [map_mul, map_mul, map_inv]
          exact (hNZ_norm z p).conj_mem _ hx _⟩⟩
      have hKType_card : Nat.card KType ≤ n ^ μ := by
        rw [Nat.card_pi]
        calc (∏ p : J, Nat.card {K : Subgroup (P p) // K.Normal})
            ≤ ∏ p : J, (Nat.card (P p)) ^ μ :=
              Finset.prod_le_prod' fun p _ =>
                OMA.SolvableNilpotentAssembly.card_normal_subgroups_le
                  (Nat.prime_of_mem_primeFactors p.2) (hP_card p) (hμ_ge p)
          _ = ∏ p : J, ((p : ℕ) ^ n.factorization (p : ℕ)) ^ μ :=
              Finset.prod_congr rfl fun p _ => by rw [hP_card p]
          _ = (∏ p : J, (p : ℕ) ^ n.factorization (p : ℕ)) ^ μ :=
              OMA.SolvableNilpotentAssembly.prod_pow_univ _ _
          _ = n ^ μ := by rw [hprod_n]
      have hK_fiber : ∀ K : KType,
          Nat.card {z : ZProf // kOf z = K} ≤ n ^ ((C₂ + D₂ + 2) * μ + C₂) := by
        intro K
        let ZK := {z : ZProf // kOf z = K}
        let _ : Finite ZK := Finite.of_injective Subtype.val Subtype.val_injective
        let K_grp (p : J) : FiniteGrp.{0} := FiniteGrp.of ↥(K p).1
        let S_K (p : J) : Subgroup (MulAut (K_grp p)) :=
          (@MulAut.conjNormal (P p) _ (K p).1 (K p).2).range
        have hKgrp_pg : ∀ p : J, IsPGroup (p : ℕ) (K_grp p) :=
          fun p => (IsPGroup.of_card (hP_card p)).to_subgroup (K p).1
        have hKgrp_le : ∀ p : J, Nat.card (K_grp p) ≤ (p : ℕ) ^ n.factorization (p : ℕ) :=
          fun p => (Subgroup.card_le_of_le (le_top : (K p).1 ≤ ⊤)).trans_eq
            (Subgroup.card_top.trans (hP_card p))
        have hex_μ : ∀ (z : ZK) (p : J),
            ∃ μ_p : K_grp p ≃* NZ z.1 p,
              ∀ k : K_grp p, (μ_p k : repG z.1.1) = markZ z.1 p k.1 := by
          intro z p
          have hk_eq : (NZ z.1 p).comap (markZ z.1 p) = (K p).1 :=
            congrArg Subtype.val (congrFun z.2 p)
          let f_μ : K_grp p →* NZ z.1 p :=
            { toFun := fun k => ⟨markZ z.1 p k.1, hk_eq.ge k.2⟩
              map_one' := Subtype.ext (map_one _)
              map_mul' := fun a b => Subtype.ext (map_mul _ a.1 b.1) }
          have hbij : Function.Bijective f_μ := by
            constructor
            · intro a b h
              exact Subtype.ext (hmarkZ_inj z.1 p (congrArg Subtype.val h))
            · intro y
              obtain ⟨x, hx⟩ := hNZ_le_mark z.1 p y.2
              have hx_mem : x ∈ (K p).1 := by
                rw [← hk_eq]
                change markZ z.1 p x ∈ NZ z.1 p
                rw [hx]
                exact y.2
              exact ⟨⟨x, hx_mem⟩, Subtype.ext hx⟩
          exact ⟨MulEquiv.ofBijective f_μ hbij, fun _ => rfl⟩
        choose μZ hμZ using hex_μ
        let ValidAut (p : J) :=
          {u : Fin m → MulAut (K_grp p) //
            Group.IsSolvable (Subgroup.closure (Set.range u)) ∧
            S_K p ≤ Subgroup.closure (Set.range u) ∧
            ¬ (p : ℕ) ∣ ((S_K p).subgroupOf (Subgroup.closure (Set.range u))).index}
        let UType := ∀ p : J, ValidAut p
        let _ : ∀ p : J, Finite (MulAut (K_grp p)) := fun _ =>
          Finite.of_injective (fun φ => (φ : _ → _)) DFunLike.coe_injective
        let _ : ∀ p : J, Finite (ValidAut p) := fun _ =>
          Finite.of_injective Subtype.val Subtype.val_injective
        let _ : Finite UType := Pi.finite
        let αZ (z : ZK) (p : J) : repG z.1.1 →* MulAut (K_grp p) :=
          @OMA.SolvableNilpotentAssembly.conjViaIso (repG z.1.1) (K_grp p) _ _
            (NZ z.1 p) (hNZ_norm z.1 p) (μZ z p)
        have hα_mark : ∀ (z : ZK) (p : J),
            (αZ z p).comp (markZ z.1 p) = @MulAut.conjNormal (P p) _ (K p).1 (K p).2 := by
          intro z p
          let _ : (NZ z.1 p).Normal := hNZ_norm z.1 p
          ext x k
          apply Subtype.ext
          apply hmarkZ_inj z.1 p
          have h1 := OMA.SolvableNilpotentAssembly.conjViaIso_apply (NZ z.1 p) (μZ z p)
            (markZ z.1 p x) k
          rw [hμZ z p, hμZ z p] at h1
          exact h1.trans (by
            change _ = markZ z.1 p (x * k.1 * x⁻¹)
            simp [map_mul, map_inv])
        let uOf (z : ZK) : UType := fun p => by
          let u : Fin m → MulAut (K_grp p) := fun i => αZ z p (vZ z.1 i)
          have hcl_eq : Subgroup.closure (Set.range u) = (αZ z p).range := by
            have h := OMA.SolvableNilpotentAssembly.subgroup_map_closure (αZ z p) (Set.range (vZ z.1))
            rw [hvZ_gen z.1, OMA.SolvableNilpotentAssembly.subgroup_map_top] at h
            rw [h]
            congr 1
            ext φ
            simp [u]
          have hsol : Group.IsSolvable (Subgroup.closure (Set.range u)) := by
            rw [hcl_eq]
            let _ : Group.IsSolvable (repG z.1.1) := (hrep_mem z.1.1).2.1
            exact Group.isSolvable_of_surjective (f := (αZ z p).rangeRestrict)
              (αZ z p).rangeRestrict_surjective
          have hSK_eq : S_K p = ((markZ z.1 p).range).map (αZ z p) := by
            ext φ
            simp only [S_K, MonoidHom.mem_range, Subgroup.mem_map, ← hα_mark z p]
            exact ⟨fun ⟨x, hx⟩ => ⟨markZ z.1 p x, ⟨x, rfl⟩, hx⟩,
              fun ⟨_, ⟨x, rfl⟩, hx⟩ => ⟨x, hx⟩⟩
          have hSK_le : S_K p ≤ Subgroup.closure (Set.range u) := by
            rw [hcl_eq, hSK_eq]
            rintro _ ⟨x, _, rfl⟩
            exact ⟨x, rfl⟩
          have hSK_idx : ¬ (p : ℕ) ∣ ((S_K p).subgroupOf (Subgroup.closure (Set.range u))).index := by
            have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
            let π_u : repG z.1.1 →* Subgroup.closure (Set.range u) :=
              { toFun := fun g => ⟨αZ z p g, hcl_eq.ge ⟨g, rfl⟩⟩
                map_one' := by ext; simp
                map_mul' := fun a b => by ext; simp }
            have hsurj_u : Function.Surjective π_u := by
              intro y
              obtain ⟨g, hgy⟩ := hcl_eq.le y.2
              exact ⟨g, Subtype.ext hgy⟩
            have hmap_syl : ((sylRep z.1.1 p : Subgroup (repG z.1.1)).map π_u) =
                (S_K p).subgroupOf (Subgroup.closure (Set.range u)) := by
              rw [← hmarkZ_range z.1 p, hSK_eq]
              ext y
              simp only [π_u, Subgroup.mem_map, Subgroup.mem_subgroupOf, MonoidHom.mem_range,
                Subtype.ext_iff]
              exact ⟨fun ⟨_, ⟨x, rfl⟩, h⟩ => ⟨markZ z.1 p x, ⟨x, rfl⟩, h⟩,
                fun ⟨_, ⟨x, rfl⟩, h⟩ => ⟨markZ z.1 p x, ⟨x, rfl⟩, h⟩⟩
            rw [← hmap_syl]
            exact OMA.SolvableNilpotentAssembly.not_dvd_index_map_of_surjective
              π_u hsurj_u _ (sylRep z.1.1 p).not_dvd_index
          exact ⟨u, hsol, hSK_le, hSK_idx⟩
        have hUType_card : Nat.card UType ≤ n ^ ((C₂ + D₂) * μ + C₂) := by
          rw [Nat.card_pi]
          calc (∏ p : J, Nat.card (ValidAut p))
              ≤ ∏ p : J, ((p : ℕ) ^ n.factorization (p : ℕ)) ^ ((C₂ + D₂) * μ + C₂) := by
                apply Finset.prod_le_prod'
                intro p _
                have hp := Nat.prime_of_mem_primeFactors p.2
                have : Fact (p : ℕ).Prime := ⟨hp⟩
                obtain ⟨f_p, hf_p⟩ := (hKgrp_pg p).exists_card_eq
                have hfe : f_p ≤ n.factorization (p : ℕ) :=
                  (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
                    (hf_p ▸ hP_card p ▸ (K p).1.card_subgroup_dvd_card)
                have hSdvd : Nat.card (S_K p) ∣ (p : ℕ) ^ n.factorization (p : ℕ) := by
                  rw [← hP_card p]
                  let f_conj := @MulAut.conjNormal (P p) _ (K p).1 (K p).2
                  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup f_conj.ker
                  have hquot : Nat.card (P p ⧸ f_conj.ker) = Nat.card (S_K p) :=
                    Nat.card_congr (QuotientGroup.quotientKerEquivRange f_conj).toEquiv
                  rw [hquot] at hmul
                  exact ⟨Nat.card f_conj.ker, hmul⟩
                have hb := hAutBound (p : ℕ) f_p (n.factorization (p : ℕ)) m hp hfe hm1
                  (K_grp p) (S_K p) hf_p hSdvd
                refine hb.trans ?_
                rw [← pow_mul]
                apply Nat.pow_le_pow_right hp.pos
                have he_μ : n.factorization (p : ℕ) ≤ μ := hμ_ge p
                have h1 : D₂ * n.factorization (p : ℕ) ≤ D₂ * μ := Nat.mul_le_mul_left D₂ he_μ
                dsimp [m]
                nlinarith
            _ = (∏ p : J, (p : ℕ) ^ n.factorization (p : ℕ)) ^ ((C₂ + D₂) * μ + C₂) :=
                OMA.SolvableNilpotentAssembly.prod_pow_univ _ _
            _ = n ^ ((C₂ + D₂) * μ + C₂) := by rw [hprod_n]
        have hU_fiber : ∀ u : UType, Nat.card {z : ZK // uOf z = u} ≤ n ^ (2 * μ) := by
          intro u
          let ZU := {z : ZK // uOf z = u}
          let _ : Finite ZU := Finite.of_injective Subtype.val Subtype.val_injective
          by_cases hneU : Nonempty ZU
          swap
          · have hemp : IsEmpty ZU := ⟨fun x => hneU ⟨x⟩⟩
            rw [Nat.card_eq_zero.mpr (.inl hemp)]
            exact Nat.zero_le _
          let w_prod : Fin m → ∀ p : J, MulAut (K_grp p) := fun i p => (u p).1 i
          let Q : Subgroup (∀ p : J, MulAut (K_grp p)) := Subgroup.closure (Set.range w_prod)
          have hextZ : ∀ z : ZU,
              ∃ ext : GroupExtension
                  (Multiplicative (∀ p : J, Additive ↥(Subgroup.center (K_grp p))))
                  (repG z.1.1.1) Q,
                ∀ (σ : ext.Section) (q : Q)
                  (a : ∀ p : J, Additive ↥(Subgroup.center (K_grp p))),
                    σ q * ext.inl (Multiplicative.ofAdd a) =
                      ext.inl (Multiplicative.ofAdd
                        (@SMul.smul Q _ (OMA.SolvableNilpotentAssembly.piCenterAction Q).toSMul q a)) *
                        σ q := by
            intro z
            obtain ⟨ext, _, hact⟩ := OMA.SolvableNilpotentAssembly.build_group_extension
              hn K_grp hKgrp_pg w_prod (hrep_mem z.1.1.1).1 (vZ z.1.1) (hvZ_gen z.1.1)
              (FZ z.1.1) (hFZ_spec z.1.1).2.2 (NZ z.1.1) (hNZ_leF z.1.1) (hNZ_norm z.1.1)
              (hNZ_max z.1.1) (hNZ_sup z.1.1) (hNZ_comm z.1.1) (μZ z.1)
              (fun i p => congrFun (congrArg Subtype.val (congrFun z.2 p)) i)
            exact ⟨ext, hact⟩
          choose extZ hextZ_act using hextZ
          obtain ⟨Code, _, encode, hCode_card, hCode_iso⟩ :=
            @OMA.SolvableNilpotentAssembly.local_sylow_code_bound
              n μ hn hμ_ge hprod_n P hP_card K_grp hKgrp_pg hKgrp_le Q ZU _ hneU
              (fun z => repG z.1.1.1) (fun z => (hrep_mem z.1.1.1).1)
              (fun z p => sylRep z.1.1.1 p) (fun z p => markZ z.1.1 p)
              (fun z p => hmarkZ_inj z.1.1 p) (fun z p => hmarkZ_range z.1.1 p)
              extZ hextZ_act
          have henc_inj : Function.Injective encode := by
            intro z₁ z₂ heq
            obtain ⟨e_iso⟩ := hCode_iso z₁ z₂ heq
            have hcls12 : z₁.1.1.1 = z₂.1.1.1 := by
              apply Subtype.ext
              rw [← hrep_cls z₁.1.1.1, ← hrep_cls z₂.1.1.1]
              exact OMA.SolvableNilpotentAssembly.cls_eq_of_mulEquiv e_iso
            exact Subtype.ext (Subtype.ext (Subtype.ext hcls12))
          exact (Nat.card_le_card_of_injective encode henc_inj).trans hCode_card
        calc Nat.card ZK
            ≤ Nat.card UType * n ^ (2 * μ) :=
              OMA.SolvableNilpotentAssembly.card_le_mul_of_fiber_le uOf _ hU_fiber
          _ ≤ n ^ ((C₂ + D₂) * μ + C₂) * n ^ (2 * μ) :=
              Nat.mul_le_mul_right _ hUType_card
          _ = n ^ ((C₂ + D₂ + 2) * μ + C₂) := by
              rw [← pow_add]
              congr 1
              ring
      calc Nat.card ZProf
          ≤ Nat.card KType * n ^ ((C₂ + D₂ + 2) * μ + C₂) :=
            OMA.SolvableNilpotentAssembly.card_le_mul_of_fiber_le kOf _ hK_fiber
        _ ≤ n ^ μ * n ^ ((C₂ + D₂ + 2) * μ + C₂) :=
            Nat.mul_le_mul_right _ hKType_card
        _ = n ^ ((C₂ + D₂ + 3) * μ + C₂) := by
            rw [← pow_add]
            congr 1
            ring
    calc (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' TargetSet).ncard
        = Nat.card ClassesT := (Nat.card_coe_set_eq _).symm
      _ ≤ Nat.card Profile * n ^ ((C₂ + D₂ + 3) * μ + C₂) :=
          OMA.SolvableNilpotentAssembly.card_le_mul_of_fiber_le profileOf _ hProf_fiber
      _ = n ^ ((C₂ + D₂ + 3) * μ + C₂) * ∏ p ∈ n.primeFactors, g (p ^ n.factorization p) := by
          rw [hProfile_card, mul_comm]
end Child3

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 :=
  OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.main step_H1 step_H2 step_H3
