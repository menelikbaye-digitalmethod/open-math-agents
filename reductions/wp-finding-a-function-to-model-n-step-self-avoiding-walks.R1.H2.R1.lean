import OMAReductions.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1
import Mathlib

/-!
Reduction wp-finding-a-function-to-model-n-step-self-avoiding-walks.R1.H2.R1 of the Nienhuis
`11 / 32` critical-exponent upper bound for square-lattice self-avoiding walks.

Proved unconditionally here:
1. Pure-East walk injectivity (`1 ≤ walkCount n` for all `n : ℕ`), establishing `BddBelow` (`0 ≤ x`)
   for the connective-constant infimum `L = sInf {log (walkCount k) / k | 0 < k}`.
2. Non-backtracking upper bound (`walkCount (n + 1) ≤ 4 * 3 ^ n` for all `n : ℕ`): adjacent steps of
   any self-avoiding walk satisfy `step (w i.castSucc) + step (w i.succ) ≠ 0`, bounding fibers over
   prefixes by `3` at each step, and implying the connective-constant bound `L ≤ Real.log 3`.
3. Flory `ν = 3 / 4` endpoint-displacement partition and multiplicative `rpow`/`exp` reduction:
   partitioning `n`-step self-avoiding walks at the Flory displacement scale
   `(|x_n| + |y_n|) ^ 4 ≤ n ^ 3` (`H1`, compact/sub-Flory walks) versus
   `n ^ 3 < (|x_n| + |y_n|) ^ 4` (`H2`, stretched/super-Flory walks) and absorbing the factor of `2`
   into `ε / 2 + ε / 2 = ε` on logarithmic scale.
-/

namespace OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H2_R1

open Filter
open OMA.S_wp_finding_a_function_to_model_n_step_self_avoiding_walks

private lemma vertex_succ_eq {n : ℕ} (w : Fin n → Fin 4) (i : Fin n) :
    vertex w i.succ = vertex w i.castSucc + step (w i) := by
  unfold vertex
  have hset : Finset.univ.filter (fun t : Fin n => t.val < i.succ.val) =
      insert i (Finset.univ.filter (fun t : Fin n => t.val < i.castSucc.val)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  have hnotmem : i ∉ Finset.univ.filter (fun t : Fin n => t.val < i.castSucc.val) := by
    simp
  rw [hset, Finset.sum_insert hnotmem, add_comm]

private lemma one_le_walkCount (n : ℕ) : 1 ≤ walkCount n := by
  classical
  let w₀ : Fin n → Fin 4 := fun _ => 0
  have hfst : ∀ (m : ℕ) (hm : m < n + 1), (vertex w₀ ⟨m, hm⟩).1 = (m : ℤ) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hempty : Finset.univ.filter (fun t : Fin n => t.val < (⟨0, hm⟩ : Fin (n + 1)).val) =
          ∅ := by
        ext t
        simp
      unfold vertex
      rw [hempty, Finset.sum_empty]
      rfl
    | succ m ih =>
      intro hm
      let i : Fin n := ⟨m, by omega⟩
      have hsucc : i.succ = ⟨m + 1, hm⟩ := rfl
      rw [← hsucc, vertex_succ_eq w₀ i]
      have hcast : (vertex w₀ i.castSucc).1 = (m : ℤ) := ih (by omega)
      have hstep0 : (step (w₀ i)).1 = 1 := rfl
      calc
        (vertex w₀ i.castSucc + step (w₀ i)).1
          = (vertex w₀ i.castSucc).1 + (step (w₀ i)).1 := rfl
        _ = (m : ℤ) + 1 := by rw [hcast, hstep0]
        _ = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
  have hinj : Function.Injective (vertex w₀) := by
    intro j₁ j₂ h
    have h1 : (j₁.val : ℤ) = (j₂.val : ℤ) := by
      rw [← hfst j₁.val j₁.isLt, ← hfst j₂.val j₂.isLt, h]
    exact Fin.ext (Int.ofNat.inj h1)
  unfold walkCount
  exact Finset.card_pos.mpr ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hinj⟩⟩

private lemma no_immediate_backtrack {n : ℕ} {w : Fin (n + 1) → Fin 4}
    (hw : Function.Injective (vertex w)) (i : Fin n) :
    step (w i.castSucc) + step (w i.succ) ≠ 0 := by
  intro hsum
  have h1 := vertex_succ_eq w i.castSucc
  have h2 := vertex_succ_eq w i.succ
  have hmid : i.castSucc.succ = i.succ.castSucc := Fin.ext (by simp)
  rw [hmid] at h1
  have heq : vertex w i.succ.succ = vertex w i.castSucc.castSucc := by
    rw [h2, h1, add_assoc, hsum, add_zero]
  have hij := congrArg Fin.val (hw heq)
  simp only [Fin.val_succ, Fin.val_castSucc] at hij
  omega

private lemma valid_next_steps_card (a : Fin 4) :
    (Finset.univ.filter (fun b : Fin 4 => step a + step b ≠ 0)).card = 3 := by
  fin_cases a <;> decide

private lemma non_backtracking_card_le :
    ∀ n : ℕ,
      (Finset.univ.filter (fun w : Fin (n + 1) → Fin 4 =>
        ∀ i : Fin n, step (w i.castSucc) + step (w i.succ) ≠ 0)).card ≤ 4 * 3 ^ n
  | 0 => (Finset.card_filter_le _ _).trans (by simp)
  | n + 1 => by
    let NB_prev := Finset.univ.filter (fun w' : Fin (n + 1) → Fin 4 =>
      ∀ i : Fin n, step (w' i.castSucc) + step (w' i.succ) ≠ 0)
    let NB_curr := Finset.univ.filter (fun w : Fin (n + 2) → Fin 4 =>
      ∀ i : Fin (n + 1), step (w i.castSucc) + step (w i.succ) ≠ 0)
    let F : (Fin (n + 1) → Fin 4) → Finset ((Fin (n + 1) → Fin 4) × Fin 4) := fun w' =>
      (Finset.univ.filter (fun b : Fin 4 => step (w' (Fin.last n)) + step b ≠ 0)).image
        (fun b => (w', b))
    let π : (Fin (n + 2) → Fin 4) → (Fin (n + 1) → Fin 4) × Fin 4 :=
      fun w => (fun j => w j.castSucc, w (Fin.last (n + 1)))
    have hπ_inj : Function.Injective π := by
      intro w₁ w₂ h
      have h1 := (Prod.mk.inj h).1
      have h2 := (Prod.mk.inj h).2
      funext k
      by_cases hk : k.val < n + 1
      · let j : Fin (n + 1) := ⟨k.val, hk⟩
        have hjk : j.castSucc = k := Fin.ext rfl
        rw [← hjk]
        exact congrFun h1 j
      · have hkl : k = Fin.last (n + 1) := by
          apply Fin.ext
          have := k.isLt
          simp only [Fin.val_last]
          omega
        rw [hkl]
        exact h2
    have hsub : NB_curr.image π ⊆ NB_prev.biUnion F := by
      intro p hp
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
      have hw_nb := (Finset.mem_filter.mp hw).2
      refine Finset.mem_biUnion.mpr ⟨fun j => w j.castSucc, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
        have hi := hw_nb i.castSucc
        have hsucc : i.castSucc.succ = i.succ.castSucc := Fin.ext (by simp)
        rwa [hsucc] at hi
      · refine Finset.mem_image.mpr ⟨w (Fin.last (n + 1)), ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hlast := hw_nb (Fin.last n)
        have hsucc_last : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext (by simp)
        rwa [hsucc_last] at hlast
    have hdisj : Set.PairwiseDisjoint (NB_prev : Set (Fin (n + 1) → Fin 4)) F := by
      intro u₁ _ u₂ _ hne
      exact Finset.disjoint_left.mpr fun z hz₁ hz₂ => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz₁
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hz₂
        exact hne (Prod.mk.inj heq).1.symm
    have hF_card : ∀ w' ∈ NB_prev, (F w').card = 3 := by
      intro w' _
      rw [Finset.card_image_of_injective _ (fun b₁ b₂ h => (Prod.mk.inj h).2)]
      exact valid_next_steps_card (w' (Fin.last n))
    have hbiUnion_card : (NB_prev.biUnion F).card = 3 * NB_prev.card := by
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hF_card,
        Finset.sum_const, smul_eq_mul, mul_comm]
    calc
      NB_curr.card = (NB_curr.image π).card := (Finset.card_image_of_injective _ hπ_inj).symm
      _ ≤ (NB_prev.biUnion F).card := Finset.card_le_card hsub
      _ = 3 * NB_prev.card := hbiUnion_card
      _ ≤ 3 * (4 * 3 ^ n) := Nat.mul_le_mul_left 3 (non_backtracking_card_le n)
      _ = 4 * 3 ^ (n + 1) := by ring

private lemma walkCount_succ_le (n : ℕ) : walkCount (n + 1) ≤ 4 * 3 ^ n := by
  classical
  unfold walkCount
  refine (Finset.card_le_card ?_).trans (non_backtracking_card_le n)
  intro w hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ w,
    fun i => no_immediate_backtrack (Finset.mem_filter.mp hw).2 i⟩

private lemma connective_const_le_log_three :
    sInf { x : ℝ | ∃ k : ℕ, 0 < k ∧ x = Real.log (walkCount k : ℝ) / (k : ℝ) } ≤
      Real.log 3 := by
  let S : Set ℝ := { x : ℝ | ∃ k : ℕ, 0 < k ∧ x = Real.log (walkCount k : ℝ) / (k : ℝ) }
  have hbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro x ⟨k, hk, rfl⟩
    have h1 : (1 : ℝ) ≤ (walkCount k : ℝ) := by exact_mod_cast one_le_walkCount k
    exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg k)
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.log 4 / δ)
  let k : ℕ := m + 1
  have hk_pos : 0 < k := Nat.succ_pos m
  have hkr_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hmem : Real.log (walkCount k : ℝ) / (k : ℝ) ∈ S := ⟨k, hk_pos, rfl⟩
  have hinf_le : sInf S ≤ Real.log (walkCount k : ℝ) / (k : ℝ) := csInf_le hbdd hmem
  have hwc_pos : (0 : ℝ) < (walkCount k : ℝ) := by
    have h1 : 1 ≤ walkCount k := one_le_walkCount k
    exact_mod_cast (show 0 < walkCount k by omega)
  have hwc_le : (walkCount k : ℝ) ≤ (4 : ℝ) * (3 : ℝ) ^ m := by
    exact_mod_cast walkCount_succ_le m
  have hlog_le : Real.log (walkCount k : ℝ) ≤ Real.log 4 + (m : ℝ) * Real.log 3 := by
    calc
      Real.log (walkCount k : ℝ) ≤ Real.log ((4 : ℝ) * (3 : ℝ) ^ m) :=
        Real.log_le_log hwc_pos hwc_le
      _ = Real.log 4 + Real.log ((3 : ℝ) ^ m) :=
        Real.log_mul (by norm_num) (pow_ne_zero m (by norm_num))
      _ = Real.log 4 + (m : ℝ) * Real.log 3 := by rw [Real.log_pow]
  have hm_le_k : (m : ℝ) ≤ (k : ℝ) := by
    dsimp [k]
    push_cast
    linarith
  have hlog3_nonneg : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hdiv_le : Real.log (walkCount k : ℝ) / (k : ℝ) ≤ Real.log 4 / (k : ℝ) + Real.log 3 := by
    calc
      Real.log (walkCount k : ℝ) / (k : ℝ)
        ≤ (Real.log 4 + (m : ℝ) * Real.log 3) / (k : ℝ) :=
          div_le_div_of_nonneg_right hlog_le hkr_pos.le
      _ ≤ (Real.log 4 + (k : ℝ) * Real.log 3) / (k : ℝ) :=
          div_le_div_of_nonneg_right
            (add_le_add_right (mul_le_mul_of_nonneg_right hm_le_k hlog3_nonneg) _) hkr_pos.le
      _ = Real.log 4 / (k : ℝ) + Real.log 3 := by
          rw [add_div, mul_div_cancel_left₀ _ hkr_pos.ne']
  have hlog4_lt : Real.log 4 / (k : ℝ) ≤ δ := by
    have hmk : Real.log 4 / δ < (k : ℝ) := lt_of_lt_of_le hm hm_le_k
    have h1 : Real.log 4 ≤ (k : ℝ) * δ := ((div_lt_iff₀ hδ).mp hmk).le
    exact (div_le_iff₀ hkr_pos).mpr (by linarith)
  linarith

private lemma walkCount_eq_flory_partition (n : ℕ) :
    walkCount n =
      (Finset.univ.filter fun w : Fin n → Fin 4 =>
          Function.Injective (vertex w) ∧
          ((vertex w (Fin.last n)).1.natAbs + (vertex w (Fin.last n)).2.natAbs) ^ 4 ≤
            n ^ 3).card +
      (Finset.univ.filter fun w : Fin n → Fin 4 =>
          Function.Injective (vertex w) ∧
          n ^ 3 <
            ((vertex w (Fin.last n)).1.natAbs + (vertex w (Fin.last n)).2.natAbs) ^ 4).card := by
  let S₁ := Finset.univ.filter fun w : Fin n → Fin 4 =>
    Function.Injective (vertex w) ∧
    ((vertex w (Fin.last n)).1.natAbs + (vertex w (Fin.last n)).2.natAbs) ^ 4 ≤ n ^ 3
  let S₂ := Finset.univ.filter fun w : Fin n → Fin 4 =>
    Function.Injective (vertex w) ∧
    n ^ 3 < ((vertex w (Fin.last n)).1.natAbs + (vertex w (Fin.last n)).2.natAbs) ^ 4
  have hdisj : Disjoint S₁ S₂ := by
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ => ?_
    have h1 := (Finset.mem_filter.mp hw₁).2.2
    have h2 := (Finset.mem_filter.mp hw₂).2.2
    omega
  have hunion : (S₁ ∪ S₂).card = walkCount n := by
    classical
    unfold walkCount
    congr 1
    ext w
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    · intro hw
      rcases le_or_gt
        (((vertex w (Fin.last n)).1.natAbs + (vertex w (Fin.last n)).2.natAbs) ^ 4) (n ^ 3) with
          hle | hgt
      · exact Or.inl ⟨hw, hle⟩
      · exact Or.inr ⟨hw, hgt⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

/-- Sub-Flory / compact self-avoiding walks (`(|x_n| + |y_n|) ^ 4 ≤ n ^ 3`):
asymptotic `n ^ (11 / 32 + ε) * exp (n * L)` upper bound on walks confined within the Flory
`ν = 3 / 4` end-to-end scale. -/
def H1 : Prop :=
  sInf { x : ℝ | ∃ k : ℕ, 0 < k ∧ x = Real.log (walkCount k : ℝ) / (k : ℝ) } ≤ Real.log 3 →
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in Filter.atTop,
      ((Finset.univ.filter fun w : Fin n → Fin 4 =>
          Function.Injective (vertex w) ∧
          ((vertex w (Fin.last n)).1.natAbs + (vertex w (Fin.last n)).2.natAbs) ^ 4 ≤
            n ^ 3).card : ℝ) ≤
        (n : ℝ) ^ ((11 / 32 : ℝ) + ε) *
          Real.exp ((n : ℝ) *
            sInf { x : ℝ | ∃ k : ℕ, 0 < k ∧ x = Real.log (walkCount k : ℝ) / (k : ℝ) })

/-- Super-Flory / stretched self-avoiding walks (`n ^ 3 < (|x_n| + |y_n|) ^ 4`):
asymptotic `n ^ (11 / 32 + ε) * exp (n * L)` upper bound on walks exceeding the Flory
`ν = 3 / 4` end-to-end scale. -/
def H2 : Prop :=
  sInf { x : ℝ | ∃ k : ℕ, 0 < k ∧ x = Real.log (walkCount k : ℝ) / (k : ℝ) } ≤ Real.log 3 →
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in Filter.atTop,
      ((Finset.univ.filter fun w : Fin n → Fin 4 =>
          Function.Injective (vertex w) ∧
          n ^ 3 <
            ((vertex w (Fin.last n)).1.natAbs + (vertex w (Fin.last n)).2.natAbs) ^ 4).card : ℝ) ≤
        (n : ℝ) ^ ((11 / 32 : ℝ) + ε) *
          Real.exp ((n : ℝ) *
            sInf { x : ℝ | ∃ k : ℕ, 0 < k ∧ x = Real.log (walkCount k : ℝ) / (k : ℝ) })

theorem main : H1 → H2 →
    OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1.H2 := by
  intro h1 h2 ε hε
  let L : ℝ := sInf { x : ℝ | ∃ k : ℕ, 0 < k ∧ x = Real.log (walkCount k : ℝ) / (k : ℝ) }
  have hL : L ≤ Real.log 3 := connective_const_le_log_three
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.exp (Real.log 2 / (ε / 2)))
  filter_upwards [h1 hL (ε / 2) hε2, h2 hL (ε / 2) hε2,
    eventually_ge_atTop (max 3 N₀)] with n hb1 hb2 hn
  have hn3 : 3 ≤ n := (le_max_left 3 N₀).trans hn
  have hnN₀ : N₀ ≤ n := (le_max_right 3 N₀).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hlog2_div : Real.log 2 / Real.log (n : ℝ) ≤ ε / 2 := by
    have hexp_lt : Real.exp (Real.log 2 / (ε / 2)) ≤ (n : ℝ) :=
      hN₀.le.trans (by exact_mod_cast hnN₀)
    have h1 : Real.log 2 / (ε / 2) ≤ Real.log (n : ℝ) := by
      rw [← Real.log_exp (Real.log 2 / (ε / 2))]
      exact Real.log_le_log (Real.exp_pos _) hexp_lt
    have h2 : Real.log 2 ≤ (ε / 2) * Real.log (n : ℝ) := by
      have := (div_le_iff₀ hε2).mp h1
      linarith
    exact (div_le_iff₀ hlogn_pos).mpr h2
  have hpart : (walkCount n : ℝ) ≤
      2 * ((n : ℝ) ^ ((11 / 32 : ℝ) + ε / 2) * Real.exp ((n : ℝ) * L)) := by
    rw [walkCount_eq_flory_partition n]
    push_cast
    linarith
  have hwc_pos : (0 : ℝ) < (walkCount n : ℝ) := by
    have h1 : 1 ≤ walkCount n := one_le_walkCount n
    exact_mod_cast (show 0 < walkCount n by omega)
  have hrpow_pos : 0 < (n : ℝ) ^ ((11 / 32 : ℝ) + ε / 2) :=
    Real.rpow_pos_of_pos hn_pos _
  have hexp_pos : 0 < Real.exp ((n : ℝ) * L) := Real.exp_pos _
  have hlog_wc : Real.log (walkCount n : ℝ) ≤
      Real.log 2 + ((11 / 32 : ℝ) + ε / 2) * Real.log (n : ℝ) + (n : ℝ) * L := by
    calc
      Real.log (walkCount n : ℝ)
        ≤ Real.log (2 * ((n : ℝ) ^ ((11 / 32 : ℝ) + ε / 2) * Real.exp ((n : ℝ) * L))) :=
          Real.log_le_log hwc_pos hpart
      _ = Real.log 2 + Real.log ((n : ℝ) ^ ((11 / 32 : ℝ) + ε / 2) * Real.exp ((n : ℝ) * L)) :=
          Real.log_mul (by norm_num) (mul_pos hrpow_pos hexp_pos).ne'
      _ = Real.log 2 + (Real.log ((n : ℝ) ^ ((11 / 32 : ℝ) + ε / 2)) +
            Real.log (Real.exp ((n : ℝ) * L))) := by
          rw [Real.log_mul hrpow_pos.ne' hexp_pos.ne']
      _ = Real.log 2 + ((11 / 32 : ℝ) + ε / 2) * Real.log (n : ℝ) + (n : ℝ) * L := by
          rw [Real.log_rpow hn_pos, Real.log_exp]
          ring
  have hsub : Real.log (walkCount n : ℝ) - (n : ℝ) * L ≤
      Real.log 2 + ((11 / 32 : ℝ) + ε / 2) * Real.log (n : ℝ) := by linarith
  calc
    (Real.log (walkCount n : ℝ) - (n : ℝ) * L) / Real.log (n : ℝ)
      ≤ (Real.log 2 + ((11 / 32 : ℝ) + ε / 2) * Real.log (n : ℝ)) / Real.log (n : ℝ) :=
        div_le_div_of_nonneg_right hsub hlogn_pos.le
    _ = Real.log 2 / Real.log (n : ℝ) + ((11 / 32 : ℝ) + ε / 2) := by
        rw [add_div, mul_div_cancel_right₀ _ hlogn_pos.ne']
    _ ≤ ε / 2 + ((11 / 32 : ℝ) + ε / 2) := by linarith
    _ = (11 / 32 : ℝ) + ε := by ring

end OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H2_R1
