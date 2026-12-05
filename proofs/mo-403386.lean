import OMAStatements.S_mo_403386
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.NumberTheory.Bernoulli
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace MO403386

open Finset BigOperators PowerSeries

/-! ## Part 1: Matrix definition and the even-size case -/

def sunMat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun j k : Fin n => (2 * ((j : ℤ) + 1) - ((k : ℤ) + 1)) / (n : ℤ)

lemma permanent_eq_sum_row (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) :
    M.permanent = ∑ σ : Equiv.Perm (Fin n), ∏ j : Fin n, M j (σ j) := by
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  rfl

lemma sunMat_even_permanent (m : ℕ) (hm : 1 ≤ m) :
    (sunMat (2 * m)).permanent = 0 := by
  rw [permanent_eq_sum_row]
  refine Finset.sum_eq_zero fun σ _ => ?_
  let j0 : Fin (2 * m) := ⟨m - 1, by omega⟩
  refine Finset.prod_eq_zero (Finset.mem_univ j0) ?_
  dsimp only [sunMat, Matrix.of_apply, j0]
  have hk := (σ ⟨m - 1, by omega⟩).isLt
  have hlo : (0 : ℤ) ≤ 2 * (((m - 1 : ℕ) : ℤ) + 1) - (((σ ⟨m - 1, by omega⟩).val : ℤ) + 1) := by
    omega
  have hhi : 2 * (((m - 1 : ℕ) : ℤ) + 1) - (((σ ⟨m - 1, by omega⟩).val : ℤ) + 1) < ((2 * m : ℕ) : ℤ) := by
    omega
  exact Int.ediv_eq_zero_of_lt hlo hhi

/-! ## Part 2: Odd-size permanent as signed count of valid permutations -/

def ValidPerm (m : ℕ) (σ : Equiv.Perm (Fin (2 * m + 1))) : Prop :=
  (∀ j : Fin (2 * m + 1), j.val < m → 2 * j.val + 2 ≤ (σ j).val) ∧
  (∀ j : Fin (2 * m + 1), m ≤ j.val → (σ j).val ≤ 2 * (j.val - m))

instance (m : ℕ) : DecidablePred (ValidPerm m) := by
  intro σ; unfold ValidPerm; infer_instance

lemma sunMat_odd_entry_lt {m : ℕ} (j k : Fin (2 * m + 1)) (hj : j.val < m) :
    sunMat (2 * m + 1) j k = if 2 * j.val + 2 ≤ k.val then -1 else 0 := by
  dsimp only [sunMat, Matrix.of_apply]
  have hk := k.isLt
  split_ifs with h
  · have h1 : -((2 * m + 1 : ℕ) : ℤ) ≤ 2 * ((j.val : ℤ) + 1) - ((k.val : ℤ) + 1) := by omega
    have h2 : 2 * ((j.val : ℤ) + 1) - ((k.val : ℤ) + 1) < 0 := by omega
    have h3 : (2 * ((j.val : ℤ) + 1) - ((k.val : ℤ) + 1)) + ((2 * m + 1 : ℕ) : ℤ) < ((2 * m + 1 : ℕ) : ℤ) := by omega
    have h4 : (0 : ℤ) ≤ (2 * ((j.val : ℤ) + 1) - ((k.val : ℤ) + 1)) + ((2 * m + 1 : ℕ) : ℤ) := by omega
    have hdiv := Int.ediv_eq_zero_of_lt h4 h3
    rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self (by positivity)] at hdiv
    omega
  · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

lemma sunMat_odd_entry_ge {m : ℕ} (j k : Fin (2 * m + 1)) (hj : m ≤ j.val) :
    sunMat (2 * m + 1) j k = if k.val ≤ 2 * (j.val - m) then 1 else 0 := by
  dsimp only [sunMat, Matrix.of_apply]
  have hjlt := j.isLt
  have hk := k.isLt
  split_ifs with h
  · have h0 : (0 : ℤ) ≤ (2 * ((j.val : ℤ) + 1) - ((k.val : ℤ) + 1)) - ((2 * m + 1 : ℕ) : ℤ) := by omega
    have h1 : (2 * ((j.val : ℤ) + 1) - ((k.val : ℤ) + 1)) - ((2 * m + 1 : ℕ) : ℤ) < ((2 * m + 1 : ℕ) : ℤ) := by omega
    have hdiv := Int.ediv_eq_zero_of_lt h0 h1
    rw [Int.sub_ediv_of_dvd _ (dvd_refl _), Int.ediv_self (by positivity)] at hdiv
    omega
  · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

lemma sunMat_odd_permanent (m : ℕ) :
    (sunMat (2 * m + 1)).permanent =
      (-1 : ℤ) ^ m * ((Finset.univ.filter (ValidPerm m)).card : ℤ) := by
  rw [permanent_eq_sum_row]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (ValidPerm m)]
  have hzero : ∑ σ ∈ Finset.univ.filter (fun σ => ¬ ValidPerm m σ),
      ∏ j : Fin (2 * m + 1), sunMat (2 * m + 1) j (σ j) = 0 := by
    refine Finset.sum_eq_zero fun σ hσ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ValidPerm, not_and_or, not_forall] at hσ
    rcases hσ with ⟨j, hj⟩ | ⟨j, hj⟩
    · push Not at hj
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [sunMat_odd_entry_lt j (σ j) hj.1, if_neg (not_le.mpr hj.2)]
    · push Not at hj
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [sunMat_odd_entry_ge j (σ j) hj.1, if_neg (not_le.mpr hj.2)]
  rw [hzero, add_zero]
  have hval : ∀ σ ∈ Finset.univ.filter (ValidPerm m),
      ∏ j : Fin (2 * m + 1), sunMat (2 * m + 1) j (σ j) = (-1 : ℤ) ^ m := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hsplit := Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin (2 * m + 1) => j.val < m)
      (fun j => sunMat (2 * m + 1) j (σ j))
    rw [← hsplit]
    have h1 : ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) => j.val < m),
        sunMat (2 * m + 1) j (σ j) = (-1 : ℤ) ^ m := by
      have hcongr : ∀ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) => j.val < m),
          sunMat (2 * m + 1) j (σ j) = -1 := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [sunMat_odd_entry_lt j (σ j) hj, if_pos (hσ.1 j hj)]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
      congr 1
      have hcard : (Finset.univ.filter (fun j : Fin (2 * m + 1) => j.val < m)).card = m := by
        refine Finset.card_eq_of_equiv_fin ?_
        exact
          { toFun := fun ⟨j, hj⟩ => ⟨j.val, by simp at hj; exact hj⟩
            invFun := fun i => ⟨⟨i.val, by omega⟩, by simp⟩
            left_inv := fun ⟨⟨j, _⟩, _⟩ => by ext; rfl
            right_inv := fun ⟨i, _⟩ => by ext; rfl }
      exact hcard
    have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) => ¬ j.val < m),
        sunMat (2 * m + 1) j (σ j) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      rw [sunMat_odd_entry_ge j (σ j) hj, if_pos (hσ.2 j hj)]
    rw [h1, h2, mul_one]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ## Part 3: Nested-chain bijection count and reduction to bitstring DP -/

lemma card_nested_bijections {α : Type*} [DecidableEq α] :
    ∀ (r : ℕ) (A : Finset α) (_hA : A.card = r) (E : Fin r → Finset α),
      (∀ i j : Fin r, i ≤ j → E i ⊆ E j) →
      (∀ i : Fin r, E i ⊆ A) →
      Fintype.card {f : Fin r ≃ {a // a ∈ A} // ∀ i : Fin r, (f i).val ∈ E i} =
        ∏ i : Fin r, ((E i).card - i.val) := by
  intro r
  induction r with
  | zero =>
    intro A hA E _ _
    have : IsEmpty {a // a ∈ A} := by
      rw [Finset.card_eq_zero] at hA
      exact ⟨fun ⟨a, ha⟩ => by simp [hA] at ha⟩
    have : Unique {f : Fin 0 ≃ {a // a ∈ A} // ∀ i : Fin 0, (f i).val ∈ E i} :=
      { default := ⟨Equiv.equivOfIsEmpty _ _, fun i => Fin.elim0 i⟩
        uniq := fun ⟨f, _⟩ => Subtype.ext (Equiv.ext fun i => Fin.elim0 i) }
    rw [Fintype.card_unique, Fin.prod_univ_zero]
  | succ r ih =>
    intro A hA E hmono hsub
    -- Biject valid `f : Fin (r+1) ≃ A` with Σ (a : E 0), valid `g : Fin r ≃ A.erase a`
    let target := Σ a : {x // x ∈ E 0},
      {g : Fin r ≃ {y // y ∈ A.erase a.val} // ∀ i : Fin r, (g i).val ∈ (E i.succ).erase a.val}
    have heq : {f : Fin (r + 1) ≃ {a // a ∈ A} // ∀ i : Fin (r + 1), (f i).val ∈ E i} ≃ target :=
      { toFun := fun ⟨f, hf⟩ =>
          let a0 : {x // x ∈ E 0} := ⟨(f 0).val, hf 0⟩
          have ha0A : a0.val ∈ A := (f 0).property
          let g : Fin r ≃ {y // y ∈ A.erase a0.val} :=
            { toFun := fun i =>
                ⟨(f i.succ).val, Finset.mem_erase.mpr ⟨fun h => by
                  have hinj := f.injective (Subtype.ext h)
                  exact Fin.succ_ne_zero i hinj, (f i.succ).property⟩⟩
              invFun := fun ⟨y, hy⟩ =>
                let j := f.symm ⟨y, Finset.mem_of_mem_erase hy⟩
                have hj0 : j ≠ 0 := fun h => by
                  have : (f j).val = a0.val := by rw [h]
                  have hfy : (f j).val = y := congrArg Subtype.val (f.apply_symm_apply _)
                  exact (Finset.mem_erase.mp hy).1 (hfy.symm.trans this)
                j.pred hj0
              left_inv := fun i => by
                dsimp only
                apply Fin.succ_injective
                rw [Fin.succ_pred]
                exact f.symm_apply_apply i.succ
              right_inv := fun ⟨y, hy⟩ => by
                ext; dsimp only
                rw [Fin.succ_pred]
                exact congrArg Subtype.val (f.apply_symm_apply ⟨y, Finset.mem_of_mem_erase hy⟩) }
          ⟨a0, ⟨g, fun i => Finset.mem_erase.mpr ⟨fun h => by
            have hinj := f.injective (Subtype.ext h)
            exact Fin.succ_ne_zero i hinj, hf i.succ⟩⟩⟩
        invFun := fun ⟨a0, ⟨g, hg⟩⟩ =>
          have ha0A : a0.val ∈ A := hsub 0 a0.property
          let f : Fin (r + 1) ≃ {a // a ∈ A} :=
            { toFun := Fin.cases ⟨a0.val, ha0A⟩ (fun i => ⟨(g i).val, Finset.mem_of_mem_erase (g i).property⟩)
              invFun := fun x =>
                if h : x.val = a0.val then 0
                else (g.symm ⟨x.val, Finset.mem_erase.mpr ⟨h, x.property⟩⟩).succ
              left_inv := fun i => by
                refine Fin.cases ?_ (fun j => ?_) i
                · simp
                · have hne : (g j).val ≠ a0.val := (Finset.mem_erase.mp (g j).property).1
                  simp [hne]
              right_inv := fun x => by
                by_cases h : x.val = a0.val
                · ext; simp [h]
                · ext; simp [h] }
          ⟨f, fun i => by
            refine Fin.cases ?_ (fun j => ?_) i
            · exact a0.property
            · exact Finset.mem_of_mem_erase (hg j)⟩
        left_inv := fun ⟨f, hf⟩ => by
          ext i
          refine Fin.cases ?_ (fun j => ?_) i <;> rfl
        right_inv := fun ⟨a0, ⟨g, hg⟩⟩ => by
          refine Sigma.ext (Subtype.ext rfl) (heq_of_eq ?_)
          ext i; rfl }
    rw [Fintype.card_congr heq, Fintype.card_sigma]
    have hterm : ∀ a : {x // x ∈ E 0},
        Fintype.card {g : Fin r ≃ {y // y ∈ A.erase a.val} // ∀ i : Fin r, (g i).val ∈ (E i.succ).erase a.val} =
          ∏ i : Fin r, ((E i.succ).card - (i.val + 1)) := by
      intro a
      have haA : a.val ∈ A := hsub 0 a.property
      have hcardA : (A.erase a.val).card = r := by rw [Finset.card_erase_of_mem haA, hA]; omega
      have hmono' : ∀ i j : Fin r, i ≤ j → (E i.succ).erase a.val ⊆ (E j.succ).erase a.val :=
        fun i j hij => Finset.erase_subset_erase _ (hmono _ _ (Fin.succ_le_succ_iff.mpr hij))
      have hsub' : ∀ i : Fin r, (E i.succ).erase a.val ⊆ A.erase a.val :=
        fun i => Finset.erase_subset_erase _ (hsub i.succ)
      rw [ih (A.erase a.val) hcardA (fun i => (E i.succ).erase a.val) hmono' hsub']
      refine Finset.prod_congr rfl fun i _ => ?_
      have hai : a.val ∈ E i.succ := hmono 0 i.succ (Fin.zero_le _) a.property
      rw [Finset.card_erase_of_mem hai]
      omega
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, Fin.prod_univ_succ]
    simp

/-- Path weight of a subset `s ⊆ Fin L`. -/
def pathWeight (L : ℕ) (s : Finset (Fin L)) : ℕ :=
  ∏ i : Fin L, ((s.filter fun a : Fin L => a.val ≤ i.val).card - (i.val + 1) / 2)

lemma card_validPerm_eq_sum_pathWeight (m : ℕ) :
    (Finset.univ.filter (ValidPerm m)).card =
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin (2 * m + 1)) => A.card = m + 1),
        pathWeight (2 * m + 1) A := by
  let Lset : Finset (Fin (2 * m + 1)) := Finset.univ.filter fun j => m ≤ j.val
  have hLcard : Lset.card = m + 1 := by
    refine Finset.card_eq_of_equiv_fin ?_
    exact
      { toFun := fun ⟨j, hj⟩ => ⟨j.val - m, by simp [Lset] at hj; omega⟩
        invFun := fun r => ⟨⟨m + r.val, by omega⟩, by simp [Lset]⟩
        left_inv := fun ⟨⟨j, hjlt⟩, hj⟩ => by
          ext; dsimp only
          simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega
        right_inv := fun ⟨r, hr⟩ => by ext; dsimp only; omega }
  -- Map each valid σ to A = σ '' Lset of card m + 1
  rw [← Fintype.card_coe]
  let fiber (A : Finset (Fin (2 * m + 1))) :=
    {σ : Equiv.Perm (Fin (2 * m + 1)) // ValidPerm m σ ∧ Lset.image σ = A}
  have hbij : {σ // σ ∈ Finset.univ.filter (ValidPerm m)} ≃
      Σ A : {A : Finset (Fin (2 * m + 1)) // A.card = m + 1}, fiber A.val :=
    { toFun := fun ⟨σ, hσ⟩ =>
        have hcard : (Lset.image σ).card = m + 1 := by
          rw [Finset.card_image_of_injective _ σ.injective, hLcard]
        ⟨⟨Lset.image σ, hcard⟩, ⟨σ, (Finset.mem_filter.mp hσ).2, rfl⟩⟩
      invFun := fun ⟨_, ⟨σ, hσ, _⟩⟩ => ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨A, _⟩, ⟨σ, _, hA⟩⟩ => by
        dsimp only at hA ⊢; cases hA; rfl }
  rw [Fintype.card_congr hbij, Fintype.card_sigma]
  have hsum_eq : ∑ A : {A : Finset (Fin (2 * m + 1)) // A.card = m + 1}, Fintype.card (fiber A.val) =
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin (2 * m + 1)) => A.card = m + 1),
        Fintype.card (fiber A) := by
    exact (Finset.sum_subtype (Finset.univ.filter fun A : Finset (Fin (2 * m + 1)) => A.card = m + 1)
      (p := fun A => A.card = m + 1) (fun A => by simp) (fun A => Fintype.card (fiber A))).symm
  rw [hsum_eq]
  refine Finset.sum_congr rfl fun A hA => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
  -- Decompose fiber A into (fL : Fin (m+1) ≃ A, fU : Fin m ≃ Aᶜ)
  let EL : Fin (m + 1) → Finset (Fin (2 * m + 1)) := fun r => A.filter fun a => a.val ≤ 2 * r.val
  let EU : Fin m → Finset (Fin (2 * m + 1)) := fun j => Aᶜ.filter fun b => 2 * (m - 1 - j.val) + 2 ≤ b.val
  have hAc_card : Aᶜ.card = m := by
    rw [Finset.card_compl, Fintype.card_fin, hA]; omega
  let P1 := {f : Fin (m + 1) ≃ {a // a ∈ A} // ∀ r, (f r).val ∈ EL r}
  let P2 := {g : Fin m ≃ {b // b ∈ Aᶜ} // ∀ j, (g j).val ∈ EU j}
  have hfib : fiber A ≃ P1 × P2 :=
    { toFun := fun ⟨σ, hvalid, himg⟩ =>
        have hmemA : ∀ j : Fin (2 * m + 1), m ≤ j.val → σ j ∈ A := fun j hj => by
          rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
        have hmemAc : ∀ j : Fin (2 * m + 1), j.val < m → σ j ∈ Aᶜ := fun j hj => by
          rw [Finset.mem_compl, ← himg, Finset.mem_image]
          rintro ⟨j', hj', heq⟩
          have := σ.injective heq
          subst this
          simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
          omega
        let fL : Fin (m + 1) ≃ {a // a ∈ A} :=
          { toFun := fun r => ⟨σ ⟨m + r.val, by omega⟩, hmemA _ (by simp)⟩
            invFun := fun ⟨a, ha⟩ =>
              have hge : m ≤ (σ.symm a).val := by
                by_contra hlt; push Not at hlt
                have := hmemAc (σ.symm a) hlt
                rw [σ.apply_symm_apply, Finset.mem_compl] at this
                exact this ha
              ⟨(σ.symm a).val - m, by omega⟩
            left_inv := fun r => by ext; simp
            right_inv := fun ⟨a, ha⟩ => by
              ext; dsimp only
              have hge : m ≤ (σ.symm a).val := by
                by_contra hlt; push Not at hlt
                have := hmemAc (σ.symm a) hlt
                rw [σ.apply_symm_apply, Finset.mem_compl] at this
                exact this ha
              have hidx : (⟨m + ((σ.symm a).val - m), by omega⟩ : Fin (2 * m + 1)) = σ.symm a := by
                ext; dsimp only; omega
              rw [hidx, σ.apply_symm_apply] }
        let fU : Fin m ≃ {b // b ∈ Aᶜ} :=
          { toFun := fun j => ⟨σ ⟨m - 1 - j.val, by omega⟩, hmemAc _ (by dsimp only; omega)⟩
            invFun := fun ⟨b, hb⟩ =>
              have hlt : (σ.symm b).val < m := by
                by_contra hge; push Not at hge
                have := hmemA (σ.symm b) hge
                rw [σ.apply_symm_apply] at this
                exact (Finset.mem_compl.mp hb) this
              ⟨m - 1 - (σ.symm b).val, by omega⟩
            left_inv := fun j => by ext; dsimp only; simp; omega
            right_inv := fun ⟨b, hb⟩ => by
              ext; dsimp only
              have hlt : (σ.symm b).val < m := by
                by_contra hge; push Not at hge
                have := hmemA (σ.symm b) hge
                rw [σ.apply_symm_apply] at this
                exact (Finset.mem_compl.mp hb) this
              have hidx : (⟨m - 1 - (m - 1 - (σ.symm b).val), by omega⟩ : Fin (2 * m + 1)) = σ.symm b := by
                ext; dsimp only; omega
              rw [hidx, σ.apply_symm_apply] }
        (⟨fL, fun r => Finset.mem_filter.mpr ⟨(fL r).property, by
            have := hvalid.2 ⟨m + r.val, by omega⟩ (by simp)
            simpa [fL] using this⟩⟩,
         ⟨fU, fun j => Finset.mem_filter.mpr ⟨(fU j).property, by
            have := hvalid.1 ⟨m - 1 - j.val, by omega⟩ (by dsimp only; omega)
            simpa [fU] using this⟩⟩)
      invFun := fun ⟨⟨fL, hfL⟩, ⟨fU, hfU⟩⟩ =>
        let σ : Equiv.Perm (Fin (2 * m + 1)) :=
          { toFun := fun j =>
              if h : j.val < m then (fU ⟨m - 1 - j.val, by omega⟩).val
              else (fL ⟨j.val - m, by omega⟩).val
            invFun := fun x =>
              if h : x ∈ A then ⟨m + (fL.symm ⟨x, h⟩).val, by omega⟩
              else ⟨m - 1 - (fU.symm ⟨x, Finset.mem_compl.mpr h⟩).val, by omega⟩
            left_inv := fun j => by
              by_cases h : j.val < m
              · have hnotA : (fU ⟨m - 1 - j.val, by omega⟩).val ∉ A :=
                  Finset.mem_compl.mp (fU ⟨m - 1 - j.val, by omega⟩).property
                ext; simp only [h, ↓reduceDIte, hnotA]
                have hsym : fU.symm ⟨(fU ⟨m - 1 - j.val, by omega⟩).val,
                    Finset.mem_compl.mpr hnotA⟩ = ⟨m - 1 - j.val, by omega⟩ :=
                  fU.symm_apply_apply _
                rw [hsym]; dsimp only; omega
              · have hmemA : (fL ⟨j.val - m, by omega⟩).val ∈ A :=
                  (fL ⟨j.val - m, by omega⟩).property
                ext; simp only [h, ↓reduceDIte, hmemA]
                have hsym : fL.symm ⟨(fL ⟨j.val - m, by omega⟩).val, hmemA⟩ = ⟨j.val - m, by omega⟩ :=
                  fL.symm_apply_apply _
                rw [hsym]; dsimp only; omega
            right_inv := fun x => by
              by_cases h : x ∈ A
              · simp only [h, ↓reduceDIte]
                have hge : ¬ (m + (fL.symm ⟨x, h⟩).val < m) := by omega
                simp only [hge, ↓reduceDIte]
                have hidx : (⟨m + (fL.symm ⟨x, h⟩).val - m, by omega⟩ : Fin (m + 1)) = fL.symm ⟨x, h⟩ := by
                  ext; dsimp only; omega
                rw [hidx]; exact congrArg Subtype.val (fL.apply_symm_apply ⟨x, h⟩)
              · simp only [h, ↓reduceDIte]
                have hlt : m - 1 - (fU.symm ⟨x, Finset.mem_compl.mpr h⟩).val < m := by omega
                simp only [hlt, ↓reduceDIte]
                have hidx : (⟨m - 1 - (m - 1 - (fU.symm ⟨x, Finset.mem_compl.mpr h⟩).val), by omega⟩ : Fin m) =
                    fU.symm ⟨x, Finset.mem_compl.mpr h⟩ := by
                  ext; dsimp only; omega
                rw [hidx]; exact congrArg Subtype.val (fU.apply_symm_apply ⟨x, Finset.mem_compl.mpr h⟩) }
        ⟨σ, ⟨fun j hj => by
            have := (Finset.mem_filter.mp (hfU ⟨m - 1 - j.val, by omega⟩)).2
            have heq : m - 1 - (m - 1 - j.val) = j.val := by omega
            simp only [σ, Equiv.coe_fn_mk, hj, ↓reduceDIte]
            rw [heq] at this; exact this,
          fun j hj => by
            have hlt : ¬ j.val < m := not_lt.mpr hj
            have := (Finset.mem_filter.mp (hfL ⟨j.val - m, by omega⟩)).2
            simp only [σ, Equiv.coe_fn_mk, hlt, ↓reduceDIte]
            exact this⟩,
          by
            ext x; simp only [Finset.mem_image, Lset, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨j, hj, rfl⟩
              simp only [σ, Equiv.coe_fn_mk, not_lt.mpr hj, ↓reduceDIte]
              exact (fL _).property
            · intro hx
              refine ⟨⟨m + (fL.symm ⟨x, hx⟩).val, by omega⟩, by simp, ?_⟩
              have hge : ¬ (m + (fL.symm ⟨x, hx⟩).val < m) := by omega
              simp only [σ, Equiv.coe_fn_mk, hge, ↓reduceDIte]
              have hidx : (⟨m + (fL.symm ⟨x, hx⟩).val - m, by omega⟩ : Fin (m + 1)) = fL.symm ⟨x, hx⟩ := by
                ext; dsimp only; omega
              rw [hidx]; exact congrArg Subtype.val (fL.apply_symm_apply ⟨x, hx⟩)⟩
      left_inv := fun ⟨σ, _, _⟩ => Subtype.ext (Equiv.ext fun j => by
        by_cases h : j.val < m
        · change (if h' : j.val < m then σ ⟨m - 1 - (m - 1 - j.val), by omega⟩ else _) = σ j
          rw [dif_pos h]
          have hidx : (⟨m - 1 - (m - 1 - j.val), by omega⟩ : Fin (2 * m + 1)) = j := by
            ext; dsimp only; omega
          exact congrArg σ hidx
        · change (if h' : j.val < m then _ else σ ⟨m + (j.val - m), by omega⟩) = σ j
          rw [dif_neg h]
          have hidx : (⟨m + (j.val - m), by omega⟩ : Fin (2 * m + 1)) = j := by
            ext; dsimp only; omega
          exact congrArg σ hidx)
      right_inv := fun ⟨⟨fL, _⟩, ⟨fU, _⟩⟩ => Prod.ext
        (Subtype.ext (Equiv.ext fun r => Subtype.ext (by
          have hge : ¬ (m + r.val < m) := by omega
          change (if h' : m + r.val < m then _ else (fL ⟨m + r.val - m, by omega⟩).val) = (fL r).val
          rw [dif_neg hge]
          have hidx : (⟨m + r.val - m, by omega⟩ : Fin (m + 1)) = r := by ext; dsimp only; omega
          exact congrArg (fun x => (fL x).val) hidx)))
        (Subtype.ext (Equiv.ext fun j => Subtype.ext (by
          have hlt : m - 1 - j.val < m := by omega
          change (if h' : m - 1 - j.val < m then (fU ⟨m - 1 - (m - 1 - j.val), by omega⟩).val else _) = (fU j).val
          rw [dif_pos hlt]
          have hidx : (⟨m - 1 - (m - 1 - j.val), by omega⟩ : Fin m) = j := by ext; dsimp only; omega
          exact congrArg (fun x => (fU x).val) hidx))) }
  rw [Fintype.card_congr hfib, Fintype.card_prod]
  have hP1 : Fintype.card P1 = ∏ r : Fin (m + 1), ((EL r).card - r.val) :=
    card_nested_bijections (m + 1) A hA EL
      (fun i j hij a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, by
        have := (Finset.mem_filter.mp ha).2; have : i.val ≤ j.val := hij; omega⟩)
      (fun i => Finset.filter_subset _ A)
  have hP2 : Fintype.card P2 = ∏ j : Fin m, ((EU j).card - j.val) :=
    card_nested_bijections m Aᶜ hAc_card EU
      (fun i j hij b hb => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, by
        have := (Finset.mem_filter.mp hb).2; have : i.val ≤ j.val := hij; omega⟩)
      (fun j => Finset.filter_subset _ Aᶜ)
  rw [hP1, hP2]
  -- Match the product over Fin (m+1) and Fin m with pathWeight (2*m+1) A
  unfold pathWeight
  have hsplit_prod : (∏ i : Fin (2 * m + 1), ((A.filter fun a => a.val ≤ i.val).card - (i.val + 1) / 2)) =
      (∏ r : Fin (m + 1), ((A.filter fun a => a.val ≤ 2 * r.val).card - r.val)) *
      (∏ t : Fin m, ((A.filter fun a => a.val ≤ 2 * t.val + 1).card - (t.val + 1))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (2 * m + 1) => i.val % 2 = 0)]
    congr 1
    · symm
      refine Finset.prod_nbij (fun r : Fin (m + 1) => (⟨2 * r.val, by omega⟩ : Fin (2 * m + 1)))
        (fun r _ => by simp)
        (fun r1 _ r2 _ h => by
          have hv : 2 * r1.val = 2 * r2.val := congrArg Fin.val h
          exact Fin.ext (by omega))
        (fun i hi => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hilt := i.isLt
          refine ⟨⟨i.val / 2, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext (by dsimp only; omega)⟩)
        (fun r _ => by
          congr 1
          dsimp only; omega)
    · symm
      refine Finset.prod_nbij (fun t : Fin m => (⟨2 * t.val + 1, by omega⟩ : Fin (2 * m + 1)))
        (fun t _ => by simp)
        (fun t1 _ t2 _ h => by
          have hv : 2 * t1.val + 1 = 2 * t2.val + 1 := congrArg Fin.val h
          exact Fin.ext (by omega))
        (fun i hi => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hilt := i.isLt
          refine ⟨⟨i.val / 2, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext (by dsimp only; omega)⟩)
        (fun t _ => by
          congr 1
          dsimp only; omega)
  rw [hsplit_prod]
  congr 1
  -- Reindex j ↦ m - 1 - j and use complement cardinality identity
  refine Finset.prod_nbij' (fun j : Fin m => ⟨m - 1 - j.val, by omega⟩)
    (fun t : Fin m => ⟨m - 1 - t.val, by omega⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun j _ => by ext; dsimp only; omega) (fun t _ => by ext; dsimp only; omega) ?_
  intro j _
  dsimp only [EU]
  set t : ℕ := m - 1 - j.val with ht_def
  have hcompl_split : (Aᶜ.filter fun b : Fin (2 * m + 1) => 2 * t + 2 ≤ b.val).card +
      (Aᶜ.filter fun b : Fin (2 * m + 1) => b.val ≤ 2 * t + 1).card = Aᶜ.card := by
    have hnot : (Aᶜ.filter fun b : Fin (2 * m + 1) => b.val ≤ 2 * t + 1) =
        Aᶜ.filter (fun b : Fin (2 * m + 1) => ¬ (2 * t + 2 ≤ b.val)) := by
      ext b; simp only [Finset.mem_filter, not_le]
      exact ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, by omega⟩⟩
    rw [hnot]
    exact Finset.card_filter_add_card_filter_not (s := Aᶜ) (p := fun b : Fin (2 * m + 1) => 2 * t + 2 ≤ b.val)
  have hall_split : (A.filter fun a : Fin (2 * m + 1) => a.val ≤ 2 * t + 1).card +
      (Aᶜ.filter fun b : Fin (2 * m + 1) => b.val ≤ 2 * t + 1).card = 2 * t + 2 := by
    have hdisj : Disjoint (A.filter fun a : Fin (2 * m + 1) => a.val ≤ 2 * t + 1)
        (Aᶜ.filter fun b : Fin (2 * m + 1) => b.val ≤ 2 * t + 1) := by
      refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp hx2).1) (Finset.mem_filter.mp hx1).1
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : (A.filter fun a : Fin (2 * m + 1) => a.val ≤ 2 * t + 1) ∪
        (Aᶜ.filter fun b : Fin (2 * m + 1) => b.val ≤ 2 * t + 1) =
        Finset.univ.filter (fun a : Fin (2 * m + 1) => a.val ≤ 2 * t + 1) := by
      ext x; simp [Finset.mem_compl]; tauto
    rw [hunion]
    refine Finset.card_eq_of_equiv_fin ?_
    exact
      { toFun := fun ⟨a, ha⟩ => ⟨a.val, by simp at ha; omega⟩
        invFun := fun i => ⟨⟨i.val, by omega⟩, by simp; omega⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => by ext; rfl
        right_inv := fun ⟨_, _⟩ => by ext; rfl }
  change (Aᶜ.filter fun b : Fin (2 * m + 1) => 2 * t + 2 ≤ b.val).card - j.val =
    (A.filter fun a : Fin (2 * m + 1) => a.val ≤ 2 * t + 1).card - (t + 1)
  have hjlt := j.isLt
  omega

/-- Bitstring DP counts `vDp` (length `2m + 1`) and `wDp` (length `2m + 2`). -/
def vDp (m k : ℕ) : ℕ :=
  ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin (2 * m + 1)) => s.card = m + k),
    pathWeight (2 * m + 1) s

def wDp (m j : ℕ) : ℕ :=
  ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin (2 * m + 2)) => s.card = m + 1 + j),
    pathWeight (2 * m + 2) s

lemma card_validPerm_eq_vDp (m : ℕ) :
    (Finset.univ.filter (ValidPerm m)).card = vDp m 1 :=
  card_validPerm_eq_sum_pathWeight m

lemma vDp_zero (k : ℕ) : vDp 0 k = if k = 1 then 1 else 0 := by
  unfold vDp pathWeight
  by_cases hk1 : k = 1
  · subst hk1
    have hset : Finset.univ.filter (fun s : Finset (Fin 1) => s.card = 0 + 1) = {Finset.univ} := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hs; exact Finset.eq_univ_of_card s (by simpa using hs)
      · rintro rfl; simp
    rw [hset, Finset.sum_singleton]; simp
  · by_cases hk0 : k = 0
    · subst hk0
      have hset : Finset.univ.filter (fun s : Finset (Fin 1) => s.card = 0 + 0) = {∅} := by
        ext s; simp
      rw [hset, Finset.sum_singleton]; simp
    · have hset : Finset.univ.filter (fun s : Finset (Fin 1) => s.card = 0 + k) = ∅ := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        have := s.card_le_univ; simp at this; omega
      rw [hset, Finset.sum_empty, if_neg hk1]

lemma pathWeight_snoc (L : ℕ) (s : Finset (Fin (L + 1))) :
    pathWeight (L + 1) s =
      pathWeight L (s.preimage Fin.castSucc (Fin.castSucc_injective L).injOn) *
        (s.card - (L + 1) / 2) := by
  unfold pathWeight
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    symm
    refine Finset.card_bij (fun a _ => a.castSucc)
      (fun a ha => by
        simp only [Finset.mem_filter, Finset.mem_preimage] at ha ⊢
        exact ⟨ha.1, ha.2⟩)
      (fun _ _ _ _ h => Fin.castSucc_injective L h)
      (fun b hb => by
        simp only [Finset.mem_filter] at hb
        have hlt : b.val < L := lt_of_le_of_lt hb.2 i.isLt
        have hbc : (⟨b.val, hlt⟩ : Fin L).castSucc = b := by ext; rfl
        refine ⟨⟨b.val, hlt⟩, ?_, hbc⟩
        simp only [Finset.mem_filter, Finset.mem_preimage, hbc]
        exact ⟨hb.1, hb.2⟩)
  · congr 1
    have hall : s.filter (fun a : Fin (L + 1) => a.val ≤ (Fin.last L).val) = s := by
      ext a; simp only [Finset.mem_filter, Fin.val_last, and_iff_left_iff_imp]
      intro _; exact Nat.le_of_lt_succ a.isLt
    rw [hall]

lemma sum_filter_snoc (L c : ℕ) :
    ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin (L + 1)) => s.card = c), pathWeight (L + 1) s =
      (c - (L + 1) / 2) *
        ((∑ t ∈ Finset.univ.filter (fun t : Finset (Fin L) => t.card = c), pathWeight L t) +
         (if c = 0 then 0 else
           ∑ t ∈ Finset.univ.filter (fun t : Finset (Fin L) => t.card = c - 1), pathWeight L t)) := by
  have hcongr : ∀ s ∈ Finset.univ.filter (fun s : Finset (Fin (L + 1)) => s.card = c),
      pathWeight (L + 1) s =
        (c - (L + 1) / 2) * pathWeight L (s.preimage Fin.castSucc (Fin.castSucc_injective L).injOn) := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rw [pathWeight_snoc, hs, mul_comm]
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun s : Finset (Fin (L + 1)) => Fin.last L ∉ s)]
  congr 1
  · -- Case Fin.last L ∉ s: bijection with t : Finset (Fin L) of card c
    refine Finset.sum_bij (fun s _ => s.preimage Fin.castSucc (Fin.castSucc_injective L).injOn)
      (fun s hs => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        have hcard : (s.preimage Fin.castSucc (Fin.castSucc_injective L).injOn).card = s.card := by
          refine Finset.card_bij (fun a _ => a.castSucc)
            (fun a ha => Finset.mem_preimage.mp ha)
            (fun _ _ _ _ h => Fin.castSucc_injective L h)
            (fun b hb => by
              have hne : b ≠ Fin.last L := fun heq => hs.2 (heq ▸ hb)
              have hlt : b.val < L := by
                have := b.isLt
                have : b.val ≠ L := fun h => hne (Fin.ext h)
                omega
              have hbc : (⟨b.val, hlt⟩ : Fin L).castSucc = b := by ext; rfl
              exact ⟨⟨b.val, hlt⟩, by simp only [Finset.mem_preimage, hbc]; exact hb, hbc⟩)
        rw [hcard, hs.1])
      (fun s1 hs1 s2 hs2 h => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
        ext b
        by_cases hlast : b = Fin.last L
        · subst hlast; simp [hs1.2, hs2.2]
        · have hlt : b.val < L := by
            have := b.isLt; have : b.val ≠ L := fun he => hlast (Fin.ext he); omega
          have hb : (⟨b.val, hlt⟩ : Fin L).castSucc = b := by ext; rfl
          have hmem := Finset.ext_iff.mp h ⟨b.val, hlt⟩
          simp only [Finset.mem_preimage, hb] at hmem
          exact hmem)
      (fun t ht => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine ⟨t.map ⟨Fin.castSucc, Fin.castSucc_injective L⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_map, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          refine ⟨ht, fun ⟨a, _, heq⟩ => Fin.castSucc_ne_last a heq⟩
        · ext a; simp)
      (fun _ _ => rfl)
  · -- Case Fin.last L ∈ s: bijection with t : Finset (Fin L) of card c - 1 (or empty if c = 0)
    by_cases hc : c = 0
    · subst hc
      rw [if_pos rfl]
      refine Finset.sum_eq_zero fun s hs => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hs
      have hpos : 0 < s.card := Finset.card_pos.mpr ⟨Fin.last L, hs.2⟩
      omega
    · rw [if_neg hc]
      refine Finset.sum_bij (fun s _ => s.preimage Fin.castSucc (Fin.castSucc_injective L).injOn)
        (fun s hs => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hs ⊢
          have hcard : (s.preimage Fin.castSucc (Fin.castSucc_injective L).injOn).card = (s.erase (Fin.last L)).card := by
            refine Finset.card_bij (fun a _ => a.castSucc)
              (fun a ha => Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last a, Finset.mem_preimage.mp ha⟩)
              (fun _ _ _ _ h => Fin.castSucc_injective L h)
              (fun b hb => by
                have ⟨hne, hbs⟩ := Finset.mem_erase.mp hb
                have hlt : b.val < L := by
                  have := b.isLt; have : b.val ≠ L := fun h => hne (Fin.ext h); omega
                have hbc : (⟨b.val, hlt⟩ : Fin L).castSucc = b := by ext; rfl
                exact ⟨⟨b.val, hlt⟩, by simp only [Finset.mem_preimage, hbc]; exact hbs, hbc⟩)
          rw [hcard, Finset.card_erase_of_mem hs.2, hs.1])
        (fun s1 hs1 s2 hs2 h => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hs1 hs2
          ext b
          by_cases hlast : b = Fin.last L
          · subst hlast; simp [hs1.2, hs2.2]
          · have hlt : b.val < L := by
              have := b.isLt; have : b.val ≠ L := fun he => hlast (Fin.ext he); omega
            have hb : (⟨b.val, hlt⟩ : Fin L).castSucc = b := by ext; rfl
            have hmem := Finset.ext_iff.mp h ⟨b.val, hlt⟩
            simp only [Finset.mem_preimage, hb] at hmem
            exact hmem)
        (fun t ht => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          refine ⟨insert (Fin.last L) (t.map ⟨Fin.castSucc, Fin.castSucc_injective L⟩), ?_, ?_⟩
          · have hnot : Fin.last L ∉ t.map ⟨Fin.castSucc, Fin.castSucc_injective L⟩ := by
              simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
              intro a _; exact Fin.castSucc_ne_last a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not,
              Finset.card_insert_of_notMem hnot, Finset.card_map, Finset.mem_insert, true_or, and_true]
            omega
          · ext a
            simp only [Finset.mem_preimage, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
            constructor
            · rintro (h | ⟨b, hb, heq⟩)
              · exact absurd h (Fin.castSucc_ne_last a)
              · rwa [← Fin.castSucc_injective L heq]
            · intro ha; exact Or.inr ⟨a, ha, rfl⟩)
        (fun _ _ => rfl)

lemma wDp_rec (m j : ℕ) : wDp m j = j * (vDp m (j + 1) + vDp m j) := by
  unfold wDp vDp
  have h := sum_filter_snoc (2 * m + 1) (m + 1 + j)
  have hsub : m + 1 + j - (2 * m + 1 + 1) / 2 = j := by omega
  have hne : m + 1 + j ≠ 0 := by omega
  have hsub1 : m + 1 + j - 1 = m + j := by omega
  have hadd1 : m + 1 + j = m + (j + 1) := by omega
  rw [h, hsub, if_neg hne, hsub1, hadd1]

lemma vDp_rec (m k : ℕ) (hk : 1 ≤ k) : vDp (m + 1) k = k * (wDp m k + wDp m (k - 1)) := by
  unfold vDp wDp
  have h := sum_filter_snoc (2 * m + 2) (m + 1 + k)
  have hsub : m + 1 + k - (2 * m + 2 + 1) / 2 = k := by omega
  have hne : m + 1 + k ≠ 0 := by omega
  have hsub1 : m + 1 + k - 1 = m + 1 + (k - 1) := by omega
  rw [show 2 * (m + 1) + 1 = 2 * m + 2 + 1 by omega]
  rw [h, hsub, if_neg hne, hsub1]

lemma vDp_eq_zero_of_gt (m k : ℕ) (hk : m + 1 < k) : vDp m k = 0 := by
  unfold vDp
  refine Finset.sum_eq_zero fun s hs => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  have hle := s.card_le_univ
  simp only [Fintype.card_fin] at hle
  omega

lemma wDp_eq_zero_of_gt (m j : ℕ) (hj : m + 1 < j) : wDp m j = 0 := by
  unfold wDp
  refine Finset.sum_eq_zero fun s hs => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  have hle := s.card_le_univ
  simp only [Fintype.card_fin] at hle
  omega

lemma wDp_zero (m : ℕ) : wDp m 0 = 0 := by
  rw [wDp_rec, zero_mul]

/-! ## Part 4: Polynomial transform and Gandhi's recurrence `Rseq` -/

noncomputable def Ppoly (m : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (m + 1), Polynomial.C (vDp m (k + 1) : ℤ) * Polynomial.X ^ k

noncomputable def Wpoly (m : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (m + 1), Polynomial.C (wDp m (j + 1) : ℤ) * Polynomial.X ^ (j + 1)

lemma coeff_Ppoly (m k : ℕ) : (Ppoly m).coeff k = (vDp m (k + 1) : ℤ) := by
  unfold Ppoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < m + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [hbk.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · rw [Finset.sum_eq_zero]
    · rw [vDp_eq_zero_of_gt m (k + 1) (by omega)]; simp
    · intro b hb; rw [Finset.mem_range] at hb
      have hne : k ≠ b := by omega
      simp [hne]

lemma coeff_Wpoly (m j : ℕ) : (Wpoly m).coeff j = (wDp m j : ℤ) := by
  unfold Wpoly
  rw [Polynomial.finsetSum_coeff]
  cases j with
  | zero =>
    rw [wDp_zero, Nat.cast_zero]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp
  | succ j =>
    by_cases hj : j < m + 1
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj.symm]
      · intro h; exact absurd (Finset.mem_range.mpr hj) h
    · rw [Finset.sum_eq_zero]
      · rw [wDp_eq_zero_of_gt m (j + 1) (by omega)]; simp
      · intro b hb; rw [Finset.mem_range] at hb
        have hne : j ≠ b := by omega
        simp [hne]

lemma Wpoly_eq_X_mul_deriv (m : ℕ) :
    Wpoly m = Polynomial.X * Polynomial.derivative ((Polynomial.X + 1) * Ppoly m) := by
  ext j
  cases j with
  | zero => simp [coeff_Wpoly, wDp_zero]
  | succ j =>
    rw [coeff_Wpoly, Polynomial.coeff_X_mul, Polynomial.coeff_derivative,
      add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, coeff_Ppoly, coeff_Ppoly]
    rw [wDp_rec m (j + 1)]
    push_cast; ring

lemma Ppoly_succ_eq_deriv (m : ℕ) :
    Ppoly (m + 1) = Polynomial.derivative ((Polynomial.X + 1) * Wpoly m) := by
  ext k
  rw [coeff_Ppoly, Polynomial.coeff_derivative, add_mul, one_mul,
    Polynomial.coeff_add, Polynomial.coeff_X_mul, coeff_Wpoly, coeff_Wpoly]
  rw [vDp_rec m (k + 1) (by omega)]
  simp only [Nat.add_sub_cancel]
  push_cast; ring

noncomputable def Fpoly (m : ℕ) : Polynomial ℤ :=
  Polynomial.X * (Ppoly m).comp (Polynomial.X - 1)

lemma Fpoly_zero : Fpoly 0 = Polynomial.X := by
  unfold Fpoly Ppoly
  simp [vDp_zero]

lemma Fpoly_eval_one (m : ℕ) : (Fpoly m).eval 1 = (vDp m 1 : ℤ) := by
  unfold Fpoly
  rw [Polynomial.eval_mul, Polynomial.eval_X, one_mul, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self,
    ← Polynomial.coeff_zero_eq_eval_zero, coeff_Ppoly]

lemma derivative_comp_X_sub_one (p : Polynomial ℤ) :
    Polynomial.derivative (p.comp (Polynomial.X - 1)) =
      (Polynomial.derivative p).comp (Polynomial.X - 1) := by
  rw [Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_one, sub_zero, one_mul]

lemma Fpoly_succ (m : ℕ) :
    Fpoly (m + 1) =
      Polynomial.X * Polynomial.derivative (Polynomial.X * (Polynomial.X - 1) * Polynomial.derivative (Fpoly m)) := by
  have h1 : (Wpoly m).comp (Polynomial.X - 1) =
      (Polynomial.X - 1) * Polynomial.derivative (Fpoly m) := by
    rw [Wpoly_eq_X_mul_deriv, Polynomial.mul_comp, Polynomial.X_comp, ← derivative_comp_X_sub_one,
      Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
    have hx : (Polynomial.X - 1 : Polynomial ℤ) + 1 = Polynomial.X := by ring
    rw [hx]; rfl
  conv_lhs => unfold Fpoly
  rw [Ppoly_succ_eq_deriv, ← derivative_comp_X_sub_one, Polynomial.mul_comp,
    Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, h1]
  have hx : (Polynomial.X - 1 : Polynomial ℤ) + 1 = Polynomial.X := by ring
  rw [hx, mul_assoc]

lemma coeff_L_step (p : Polynomial ℤ) (k : ℕ) :
    (Polynomial.X * Polynomial.derivative (Polynomial.X * (Polynomial.X - 1) * Polynomial.derivative p)).coeff k =
      match k with
      | 0 => 0
      | k + 1 => (k : ℤ) * ((k : ℤ) + 1) * p.coeff k - ((k : ℤ) + 1) ^ 2 * p.coeff (k + 1) := by
  cases k with
  | zero => simp
  | succ k =>
    have hmul : Polynomial.X * (Polynomial.X - 1) * Polynomial.derivative p =
        Polynomial.X ^ 2 * Polynomial.derivative p - Polynomial.X * Polynomial.derivative p := by ring
    rw [hmul, Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Polynomial.coeff_sub,
      Polynomial.coeff_X_mul]
    have hx2 : (Polynomial.X ^ 2 * Polynomial.derivative p).coeff (k + 1) =
        match k with
        | 0 => 0
        | k' + 1 => (Polynomial.derivative p).coeff k' := by
      cases k with
      | zero => rw [pow_two, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero]
      | succ k' => rw [pow_two, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul]
    rw [hx2]
    cases k with
    | zero =>
      simp only [Polynomial.coeff_derivative, Nat.cast_zero, zero_add, zero_mul, one_mul,
        zero_sub, one_pow, mul_one]
    | succ k' =>
      simp only [Polynomial.coeff_derivative]
      push_cast; ring

/-- Gandhi's polynomials evaluated on `ℕ`: `R 0 k = 1`, `R (n+1) k = (k+1)^2 R n (k+1) - k^2 R n k`. -/
def Rseq : ℕ → ℕ → ℤ
  | 0, _ => 1
  | n + 1, k => ((k + 1 : ℤ) ^ 2) * Rseq n (k + 1) - (k : ℤ) ^ 2 * Rseq n k

/-- Dual sequence `aseq 0 k = 1`, `aseq (r+1) k = k(k+1) aseq r (k+1) - k^2 aseq r k`. -/
def aseq : ℕ → ℕ → ℤ
  | 0, _ => 1
  | r + 1, k => (k : ℤ) * ((k : ℤ) + 1) * aseq r (k + 1) - (k : ℤ) ^ 2 * aseq r k

lemma aseq_succ_eq (r k : ℕ) : aseq (r + 1) k = (k : ℤ) * Rseq r k := by
  induction r generalizing k with
  | zero =>
    simp only [aseq, Rseq, mul_one]; ring
  | succ r ih =>
    rw [aseq, Rseq, ih (k + 1), ih k]
    push_cast; ring

lemma natDegree_Fpoly_le (m : ℕ) : (Fpoly m).natDegree ≤ m + 1 := by
  induction m with
  | zero => rw [Fpoly_zero]; simp
  | succ m ih =>
    rw [Fpoly_succ]
    have h1 : (Polynomial.derivative (Fpoly m)).natDegree ≤ m := by
      have := Polynomial.natDegree_derivative_le (Fpoly m); omega
    have h2 : (Polynomial.X * (Polynomial.X - 1) * Polynomial.derivative (Fpoly m)).natDegree ≤ m + 2 := by
      calc (Polynomial.X * (Polynomial.X - 1) * Polynomial.derivative (Fpoly m)).natDegree
          ≤ (Polynomial.X * (Polynomial.X - 1) : Polynomial ℤ).natDegree +
              (Polynomial.derivative (Fpoly m)).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 2 + m := by
              have hx2 : (Polynomial.X * (Polynomial.X - 1) : Polynomial ℤ).natDegree ≤ 2 := by
                calc _ ≤ (Polynomial.X : Polynomial ℤ).natDegree + (Polynomial.X - 1 : Polynomial ℤ).natDegree :=
                      Polynomial.natDegree_mul_le
                  _ ≤ 1 + 1 := by
                      rw [Polynomial.natDegree_X, show (1 : Polynomial ℤ) = Polynomial.C 1 from rfl,
                        Polynomial.natDegree_X_sub_C]
              omega
        _ = m + 2 := by omega
    have h3 : (Polynomial.derivative (Polynomial.X * (Polynomial.X - 1) * Polynomial.derivative (Fpoly m))).natDegree ≤ m + 1 := by
      have := Polynomial.natDegree_derivative_le (Polynomial.X * (Polynomial.X - 1) * Polynomial.derivative (Fpoly m))
      omega
    calc (Polynomial.X * Polynomial.derivative (Polynomial.X * (Polynomial.X - 1) * Polynomial.derivative (Fpoly m))).natDegree
        ≤ (Polynomial.X : Polynomial ℤ).natDegree +
            (Polynomial.derivative (Polynomial.X * (Polynomial.X - 1) * Polynomial.derivative (Fpoly m))).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 1 + (m + 1) := by rw [Polynomial.natDegree_X]; omega
      _ = m + 2 := by omega

lemma dual_pairing_step (p : Polynomial ℤ) (N : ℕ) (hdeg : p.natDegree ≤ N) (r : ℕ) :
    ∑ k ∈ Finset.range (N + 2),
      (Polynomial.X * Polynomial.derivative (Polynomial.X * (Polynomial.X - 1) * Polynomial.derivative p)).coeff k * aseq r k =
    ∑ k ∈ Finset.range (N + 1), p.coeff k * aseq (r + 1) k := by
  rw [Finset.sum_range_succ']
  simp only [coeff_L_step, zero_mul, add_zero]
  have hsplit : ∑ k ∈ Finset.range (N + 1),
      ((k : ℤ) * ((k : ℤ) + 1) * p.coeff k - ((k : ℤ) + 1) ^ 2 * p.coeff (k + 1)) * aseq r (k + 1) =
      (∑ k ∈ Finset.range (N + 1), p.coeff k * ((k : ℤ) * ((k : ℤ) + 1) * aseq r (k + 1))) -
      (∑ k ∈ Finset.range (N + 1), p.coeff (k + 1) * (((k : ℤ) + 1) ^ 2 * aseq r (k + 1))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit]
  have hshift : ∑ k ∈ Finset.range (N + 1), p.coeff (k + 1) * (((k : ℤ) + 1) ^ 2 * aseq r (k + 1)) =
      ∑ k ∈ Finset.range (N + 1), p.coeff k * ((k : ℤ) ^ 2 * aseq r k) := by
    have h1 := Finset.sum_range_succ' (fun k => p.coeff k * ((k : ℤ) ^ 2 * aseq r k)) (N + 1)
    have h2 := Finset.sum_range_succ (fun k => p.coeff k * ((k : ℤ) ^ 2 * aseq r k)) (N + 1)
    have htop : p.coeff (N + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul, mul_zero, add_zero, htop] at h1 h2
    have hcast : ∀ k : ℕ, ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := fun k => by push_cast; rfl
    simp_rw [hcast] at h1
    linarith
  rw [hshift, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by simp only [aseq]; ring

lemma Fpoly_eval_one_eq_aseq (m : ℕ) : (Fpoly m).eval 1 = aseq m 1 := by
  have hind : ∀ r ≤ m,
      (Fpoly m).eval 1 = ∑ k ∈ Finset.range (m - r + 2), (Fpoly (m - r)).coeff k * aseq r k := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [Nat.sub_zero, aseq, mul_one]
      rw [Polynomial.eval_eq_sum_range' (n := m + 2) (lt_of_le_of_lt (natDegree_Fpoly_le m) (by omega))]
      refine Finset.sum_congr rfl fun k _ => by simp
    | succ r ih =>
      intro hr
      rw [ih (by omega)]
      have hsub : m - r = (m - (r + 1)) + 1 := by omega
      have hsub2 : m - r + 2 = (m - (r + 1) + 1) + 2 := by omega
      rw [hsub2, hsub, Fpoly_succ]
      have hstep := dual_pairing_step (Fpoly (m - (r + 1))) (m - (r + 1) + 1)
        (natDegree_Fpoly_le (m - (r + 1))) r
      simpa only [show m - (r + 1) + 1 + 1 = m - (r + 1) + 2 by omega] using hstep
  have hfin := hind m le_rfl
  simp only [Nat.sub_self, zero_add, Fpoly_zero] at hfin
  rw [hfin, Finset.sum_range_succ, Finset.sum_range_one]
  simp

lemma vDp_one_eq_Rseq_zero (m : ℕ) : (vDp m 1 : ℤ) = Rseq m 0 := by
  rw [← Fpoly_eval_one, Fpoly_eval_one_eq_aseq]
  cases m with
  | zero => simp [aseq, Rseq]
  | succ m =>
    rw [aseq_succ_eq]
    simp [Rseq]

/-! ## Part 5: Formal power series proof of Gandhi's identity -/

noncomputable def eHalf : PowerSeries ℚ :=
  PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ)

noncomputable def eNegHalf : PowerSeries ℚ :=
  PowerSeries.rescale (-(1 / 2 : ℚ)) (PowerSeries.exp ℚ)

noncomputable def Sser : PowerSeries ℚ :=
  PowerSeries.C (1 / 2 : ℚ) * (eHalf - eNegHalf)

noncomputable def Cser : PowerSeries ℚ :=
  PowerSeries.C (1 / 2 : ℚ) * (eHalf + eNegHalf)

lemma derivative_rescale_exp (a : ℚ) :
    d⁄dX ℚ (PowerSeries.rescale a (PowerSeries.exp ℚ)) =
      PowerSeries.C a * PowerSeries.rescale a (PowerSeries.exp ℚ) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_exp]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  have hfac : (n.factorial : ℚ) ≠ 0 := by positivity
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  rw [pow_succ]
  field_simp

lemma eHalf_mul_eNegHalf : eHalf * eNegHalf = 1 := by
  unfold eHalf eNegHalf
  rw [PowerSeries.exp_mul_exp_eq_exp_add]
  have h0 : (1 / 2 : ℚ) + -(1 / 2 : ℚ) = 0 := by ring
  rw [h0]
  ext n
  cases n with
  | zero => simp
  | succ n => simp

lemma eHalf_mul_eHalf : eHalf * eHalf = PowerSeries.exp ℚ := by
  unfold eHalf
  rw [PowerSeries.exp_mul_exp_eq_exp_add]
  have h1 : (1 / 2 : ℚ) + (1 / 2 : ℚ) = 1 := by ring
  rw [h1, PowerSeries.rescale_one]
  rfl

lemma Cser_sq_sub_Sser_sq : Cser ^ 2 - Sser ^ 2 = 1 := by
  unfold Cser Sser
  have h : (PowerSeries.C (1 / 2 : ℚ) * (eHalf + eNegHalf)) ^ 2 -
      (PowerSeries.C (1 / 2 : ℚ) * (eHalf - eNegHalf)) ^ 2 =
      PowerSeries.C ((1 / 2 : ℚ) * (1 / 2 : ℚ) * 4) * (eHalf * eNegHalf) := by
    rw [map_mul, map_mul]
    have h4 : PowerSeries.C (4 : ℚ) = 4 := map_ofNat _ 4
    rw [h4]
    ring
  rw [h, eHalf_mul_eNegHalf, mul_one]
  norm_num

lemma constantCoeff_Sser : PowerSeries.constantCoeff Sser = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  unfold Sser eHalf eNegHalf
  rw [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale]
  simp

lemma constantCoeff_Cser : PowerSeries.constantCoeff Cser = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  unfold Cser eHalf eNegHalf
  rw [PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale]
  simp; norm_num

lemma derivative_Sser : d⁄dX ℚ Sser = PowerSeries.C (1 / 2 : ℚ) * Cser := by
  unfold Sser Cser eHalf eNegHalf
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_C, mul_zero, add_zero,
    map_sub, derivative_rescale_exp, derivative_rescale_exp]
  have hneg : PowerSeries.C (-(1 / 2 : ℚ)) = -PowerSeries.C (1 / 2 : ℚ) := map_neg _ _
  rw [hneg]
  ring

lemma derivative_Cser : d⁄dX ℚ Cser = PowerSeries.C (1 / 2 : ℚ) * Sser := by
  unfold Sser Cser eHalf eNegHalf
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_C, mul_zero, add_zero,
    map_add, derivative_rescale_exp, derivative_rescale_exp]
  have hneg : PowerSeries.C (-(1 / 2 : ℚ)) = -PowerSeries.C (1 / 2 : ℚ) := map_neg _ _
  rw [hneg]
  ring

lemma coeff_pow_eq_zero_of_lt {f : PowerSeries ℚ} (hf : PowerSeries.constantCoeff f = 0) :
    ∀ (m n : ℕ), n < m → PowerSeries.coeff n (f ^ m) = 0 := by
  intro m
  induction m with
  | zero => intro n hn; omega
  | succ m ih =>
    intro n hn
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    simp at hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, hf, mul_zero]
    · rw [ih p.1 (by omega), zero_mul]

/-- Series coefficients `a_k` and `h_k`. -/
def aCoeff (k : ℕ) : ℚ :=
  (-1 : ℚ) ^ k * 4 ^ k * (k.factorial : ℚ) ^ 2 / ((2 * k + 1).factorial : ℚ)

def hCoeff (k : ℕ) : ℚ :=
  (-1 : ℚ) ^ k * 4 ^ k * (k.factorial : ℚ) ^ 2 / ((2 * k).factorial : ℚ)

lemma hCoeff_add_aCoeff (k : ℕ) : hCoeff (k + 1) + hCoeff k + aCoeff k = 0 := by
  unfold hCoeff aCoeff
  have hfac1 : ((2 * (k + 1)).factorial : ℚ) = ((2 * k + 2 : ℚ) * (2 * k + 1 : ℚ)) * ((2 * k).factorial : ℚ) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hfac2 : ((2 * k + 1).factorial : ℚ) = (2 * k + 1 : ℚ) * ((2 * k).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfk : ((k + 1).factorial : ℚ) = ((k : ℚ) + 1) * (k.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac1, hfac2, hfk, pow_succ (-1 : ℚ), pow_succ (4 : ℚ)]
  have hne0 : ((2 * k).factorial : ℚ) ≠ 0 := by positivity
  have hne1 : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
  have hne2 : (2 * (k : ℚ) + 2) ≠ 0 := by positivity
  field_simp
  ring

noncomputable def Atrunc (N : ℕ) : PowerSeries ℚ :=
  ∑ k ∈ Finset.range (N + 1), PowerSeries.C (aCoeff k) * Sser ^ (2 * k + 1)

noncomputable def Htrunc (N : ℕ) : PowerSeries ℚ :=
  ∑ k ∈ Finset.range (N + 1), PowerSeries.C (hCoeff k) * Sser ^ (2 * k)

noncomputable def Aser : PowerSeries ℚ :=
  PowerSeries.mk fun n => PowerSeries.coeff n (Atrunc n)

noncomputable def Hser : PowerSeries ℚ :=
  PowerSeries.mk fun n => PowerSeries.coeff n (Htrunc n)

lemma coeff_Aser_eq_trunc (n N : ℕ) (hN : n ≤ N) :
    PowerSeries.coeff n Aser = PowerSeries.coeff n (Atrunc N) := by
  unfold Aser
  rw [PowerSeries.coeff_mk]
  unfold Atrunc
  rw [map_sum, map_sum]
  refine Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ N + 1)) fun k hk hkn => ?_
  rw [Finset.mem_range] at hk hkn
  rw [PowerSeries.coeff_C_mul, coeff_pow_eq_zero_of_lt constantCoeff_Sser (2 * k + 1) n (by omega), mul_zero]

lemma coeff_Hser_eq_trunc (n N : ℕ) (hN : n ≤ N) :
    PowerSeries.coeff n Hser = PowerSeries.coeff n (Htrunc N) := by
  unfold Hser
  rw [PowerSeries.coeff_mk]
  unfold Htrunc
  rw [map_sum, map_sum]
  refine Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ N + 1)) fun k hk hkn => ?_
  rw [Finset.mem_range] at hk hkn
  rw [PowerSeries.coeff_C_mul, coeff_pow_eq_zero_of_lt constantCoeff_Sser (2 * k) n (by omega), mul_zero]

lemma derivative_Atrunc (N : ℕ) :
    d⁄dX ℚ (Atrunc N) = PowerSeries.C (1 / 2 : ℚ) * Cser * Htrunc N := by
  unfold Atrunc Htrunc
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_C, mul_zero, add_zero,
    PowerSeries.derivative_pow, derivative_Sser]
  simp only [Nat.add_sub_cancel]
  have hca : aCoeff k * ((2 * k + 1 : ℕ) : ℚ) = hCoeff k := by
    unfold aCoeff hCoeff
    rw [Nat.factorial_succ]
    have h1 : ((2 * k).factorial : ℚ) ≠ 0 := by positivity
    have h2 : ((2 * k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast at h2 ⊢
    field_simp
  have hC : PowerSeries.C (aCoeff k) * ((2 * k + 1 : ℕ) : PowerSeries ℚ) = PowerSeries.C (hCoeff k) := by
    rw [← map_natCast PowerSeries.C, ← map_mul, hca]
  calc PowerSeries.C (aCoeff k) * (((2 * k + 1 : ℕ) : PowerSeries ℚ) * Sser ^ (2 * k) * (PowerSeries.C (1 / 2 : ℚ) * Cser))
      = PowerSeries.C (1 / 2 : ℚ) * Cser * ((PowerSeries.C (aCoeff k) * ((2 * k + 1 : ℕ) : PowerSeries ℚ)) * Sser ^ (2 * k)) := by ring
    _ = PowerSeries.C (1 / 2 : ℚ) * Cser * (PowerSeries.C (hCoeff k) * Sser ^ (2 * k)) := by rw [hC]

lemma derivative_Aser : d⁄dX ℚ Aser = PowerSeries.C (1 / 2 : ℚ) * Cser * Hser := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_Aser_eq_trunc (n + 1) (n + 1) le_rfl,
    ← PowerSeries.coeff_derivative, derivative_Atrunc (n + 1)]
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp at hp
  rw [coeff_Hser_eq_trunc p.2 (n + 1) (by omega)]

lemma Sser_Atrunc_add_Htrunc (N : ℕ) :
    Sser * Atrunc N + (1 + Sser ^ 2) * Htrunc N =
      1 + PowerSeries.C (hCoeff N + aCoeff N) * Sser ^ (2 * N + 2) := by
  induction N with
  | zero =>
    unfold Atrunc Htrunc aCoeff hCoeff
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, mul_zero,
      zero_add, Nat.factorial_one, Nat.cast_one, one_pow, one_mul, div_one, pow_one, map_one]
    rw [map_add, map_one]; ring
  | succ N ih =>
    have hA : Atrunc (N + 1) = Atrunc N + PowerSeries.C (aCoeff (N + 1)) * Sser ^ (2 * N + 3) := by
      unfold Atrunc; rw [Finset.sum_range_succ]; rfl
    have hH : Htrunc (N + 1) = Htrunc N + PowerSeries.C (hCoeff (N + 1)) * Sser ^ (2 * N + 2) := by
      unfold Htrunc; rw [Finset.sum_range_succ]; rfl
    rw [hA, hH, mul_add, mul_add]
    have hrearr : Sser * Atrunc N + Sser * (PowerSeries.C (aCoeff (N + 1)) * Sser ^ (2 * N + 3)) +
        ((1 + Sser ^ 2) * Htrunc N + (1 + Sser ^ 2) * (PowerSeries.C (hCoeff (N + 1)) * Sser ^ (2 * N + 2))) =
        (Sser * Atrunc N + (1 + Sser ^ 2) * Htrunc N) +
        PowerSeries.C (hCoeff (N + 1)) * Sser ^ (2 * N + 2) +
        (PowerSeries.C (hCoeff (N + 1)) + PowerSeries.C (aCoeff (N + 1))) * Sser ^ (2 * (N + 1) + 2) := by
      have hp1 : Sser * Sser ^ (2 * N + 3) = Sser ^ (2 * (N + 1) + 2) := by
        rw [← pow_succ', show 2 * N + 3 + 1 = 2 * (N + 1) + 2 by omega]
      have hp2 : Sser ^ 2 * Sser ^ (2 * N + 2) = Sser ^ (2 * (N + 1) + 2) := by rw [← pow_add]; congr 1; omega
      calc _ = (Sser * Atrunc N + (1 + Sser ^ 2) * Htrunc N) +
            PowerSeries.C (hCoeff (N + 1)) * Sser ^ (2 * N + 2) +
            PowerSeries.C (hCoeff (N + 1)) * (Sser ^ 2 * Sser ^ (2 * N + 2)) +
            PowerSeries.C (aCoeff (N + 1)) * (Sser * Sser ^ (2 * N + 3)) := by ring
        _ = _ := by rw [hp1, hp2]; ring
    rw [hrearr, ih, ← map_add PowerSeries.C (hCoeff (N + 1)) (aCoeff (N + 1))]
    have hcancel : PowerSeries.C (hCoeff N + aCoeff N) * Sser ^ (2 * N + 2) +
        PowerSeries.C (hCoeff (N + 1)) * Sser ^ (2 * N + 2) = 0 := by
      rw [← add_mul, ← map_add, show (hCoeff N + aCoeff N) + hCoeff (N + 1) =
        hCoeff (N + 1) + hCoeff N + aCoeff N by ring, hCoeff_add_aCoeff, map_zero, zero_mul]
    linear_combination hcancel

lemma Sser_mul_Aser_add : Sser * Aser + (1 + Sser ^ 2) * Hser = 1 := by
  ext n
  have h1 : PowerSeries.coeff n (Sser * Aser) = PowerSeries.coeff n (Sser * Atrunc n) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp at hp
    rw [coeff_Aser_eq_trunc p.2 n (by omega)]
  have h2 : PowerSeries.coeff n ((1 + Sser ^ 2) * Hser) = PowerSeries.coeff n ((1 + Sser ^ 2) * Htrunc n) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp at hp
    rw [coeff_Hser_eq_trunc p.2 n (by omega)]
  rw [map_add, h1, h2, ← map_add, Sser_Atrunc_add_Htrunc n, map_add,
    PowerSeries.coeff_C_mul, coeff_pow_eq_zero_of_lt constantCoeff_Sser (2 * n + 2) n (by omega),
    mul_zero, add_zero]

lemma Cser_mul_Aser : Cser * Aser = PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X := by
  apply PowerSeries.derivative.ext
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_Cser, derivative_Aser,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_C, mul_zero, add_zero,
      PowerSeries.derivative_X, mul_one]
    have hC2 : Cser ^ 2 = 1 + Sser ^ 2 := by
      have := Cser_sq_sub_Sser_sq; linear_combination this
    calc Cser * (PowerSeries.C (1 / 2 : ℚ) * Cser * Hser) + Aser * (PowerSeries.C (1 / 2 : ℚ) * Sser)
        = PowerSeries.C (1 / 2 : ℚ) * (Sser * Aser + Cser ^ 2 * Hser) := by ring
      _ = PowerSeries.C (1 / 2 : ℚ) * (Sser * Aser + (1 + Sser ^ 2) * Hser) := by rw [hC2]
      _ = PowerSeries.C (1 / 2 : ℚ) * 1 := by rw [Sser_mul_Aser_add]
      _ = PowerSeries.C (1 / 2 : ℚ) := mul_one _
  · rw [map_mul, map_mul, PowerSeries.constantCoeff_X, mul_zero]
    have hA0 : PowerSeries.constantCoeff Aser = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_Aser_eq_trunc 0 0 le_rfl]
      unfold Atrunc; simp [constantCoeff_Sser]
    rw [hA0, mul_zero]

lemma Cser_cube_mul_Hser :
    Cser ^ 3 * Hser = Cser - PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X * Sser := by
  have hd := congrArg (d⁄dX ℚ) Cser_mul_Aser
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_Cser, derivative_Aser,
    Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_C, mul_zero, add_zero,
    PowerSeries.derivative_X, mul_one] at hd
  have hmul := congrArg (fun f => PowerSeries.C (2 : ℚ) * Cser * f) hd
  have h2h : PowerSeries.C (2 : ℚ) * PowerSeries.C (1 / 2 : ℚ) = 1 := by
    rw [← map_mul]; norm_num
  calc Cser ^ 3 * Hser
      = PowerSeries.C (2 : ℚ) * Cser * (Cser * (PowerSeries.C (1 / 2 : ℚ) * Cser * Hser) +
          Aser * (PowerSeries.C (1 / 2 : ℚ) * Sser)) -
        (PowerSeries.C (2 : ℚ) * PowerSeries.C (1 / 2 : ℚ)) * Sser * (Cser * Aser) := by
          have : PowerSeries.C (2 : ℚ) * PowerSeries.C (1 / 2 : ℚ) * Cser ^ 3 * Hser = Cser ^ 3 * Hser := by
            rw [h2h, one_mul]
          linear_combination -this
    _ = PowerSeries.C (2 : ℚ) * Cser * PowerSeries.C (1 / 2 : ℚ) -
        1 * Sser * (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X) := by rw [hmul, h2h, Cser_mul_Aser]
    _ = (PowerSeries.C (2 : ℚ) * PowerSeries.C (1 / 2 : ℚ)) * Cser -
        PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X * Sser := by ring
    _ = Cser - PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X * Sser := by rw [h2h, one_mul]

/-- Genocchi generating series `Gser(X) = 2 X / (e^X + 1)`. -/
noncomputable def Gser : PowerSeries ℚ :=
  PowerSeries.C (2 : ℚ) * bernoulliPowerSeries ℚ -
    PowerSeries.C (2 : ℚ) * PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ)

lemma coeff_Gser (n : ℕ) :
    PowerSeries.coeff n Gser = 2 * (1 - (2 : ℚ) ^ n) * bernoulli n / (n.factorial : ℚ) := by
  simp only [Gser, bernoulliPowerSeries, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_mk, Algebra.algebraMap_self, RingHom.id_apply]
  ring

lemma Gser_mul_exp_add_one : Gser * (PowerSeries.exp ℚ + 1) = PowerSeries.C (2 : ℚ) * PowerSeries.X := by
  have hexp_ne : PowerSeries.exp ℚ - 1 ≠ 0 := by
    intro h
    have h1 := congrArg (PowerSeries.coeff 1) h
    simp at h1
  apply mul_right_cancel₀ hexp_ne
  have h1 : bernoulliPowerSeries ℚ * (PowerSeries.exp ℚ - 1) = PowerSeries.X :=
    bernoulliPowerSeries_mul_exp_sub_one ℚ
  have h2 : PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ) *
      (PowerSeries.rescale (2 : ℚ) (PowerSeries.exp ℚ) - 1) =
      PowerSeries.C (2 : ℚ) * PowerSeries.X := by
    have hr := congrArg (PowerSeries.rescale (2 : ℚ)) h1
    have hrX : PowerSeries.rescale (2 : ℚ) (PowerSeries.X : PowerSeries ℚ) =
        PowerSeries.C (2 : ℚ) * PowerSeries.X := by
      ext n
      cases n with
      | zero => simp
      | succ n =>
        cases n with
        | zero => simp
        | succ n => simp
    simpa only [map_mul, map_sub, map_one, hrX] using hr
  have hsq : (PowerSeries.exp ℚ + 1) * (PowerSeries.exp ℚ - 1) =
      PowerSeries.rescale (2 : ℚ) (PowerSeries.exp ℚ) - 1 := by
    have h2e : PowerSeries.exp ℚ * PowerSeries.exp ℚ = PowerSeries.rescale (2 : ℚ) (PowerSeries.exp ℚ) := by
      have := PowerSeries.exp_mul_exp_eq_exp_add (A := ℚ) (1 : ℚ) (1 : ℚ)
      norm_num at this
      simpa [PowerSeries.rescale_one] using this
    linear_combination h2e
  unfold Gser
  calc (PowerSeries.C 2 * bernoulliPowerSeries ℚ -
          PowerSeries.C 2 * PowerSeries.rescale 2 (bernoulliPowerSeries ℚ)) *
          (PowerSeries.exp ℚ + 1) * (PowerSeries.exp ℚ - 1)
      = PowerSeries.C 2 * (bernoulliPowerSeries ℚ * (PowerSeries.exp ℚ - 1)) * (PowerSeries.exp ℚ + 1) -
        PowerSeries.C 2 * (PowerSeries.rescale 2 (bernoulliPowerSeries ℚ) *
          ((PowerSeries.exp ℚ + 1) * (PowerSeries.exp ℚ - 1))) := by ring
    _ = PowerSeries.C 2 * PowerSeries.X * (PowerSeries.exp ℚ + 1) -
        PowerSeries.C 2 * (PowerSeries.C 2 * PowerSeries.X) := by rw [h1, hsq, h2]
    _ = PowerSeries.C 2 * PowerSeries.X * (PowerSeries.exp ℚ - 1) := by
        have hC2 : PowerSeries.C (2 : ℚ) = 2 := map_ofNat _ 2
        rw [hC2]; ring

noncomputable def Tser : PowerSeries ℚ := PowerSeries.X - Gser

lemma Cser_mul_Tser : Cser * Tser = PowerSeries.X * Sser := by
  have hT : Tser * (PowerSeries.exp ℚ + 1) = PowerSeries.X * (PowerSeries.exp ℚ - 1) := by
    unfold Tser
    rw [sub_mul, Gser_mul_exp_add_one]
    have hC2 : PowerSeries.C (2 : ℚ) = 2 := map_ofNat _ 2
    rw [hC2]; ring
  have hm := congrArg (fun f => PowerSeries.C (1 / 2 : ℚ) * eNegHalf * f) hT
  have he1 : PowerSeries.C (1 / 2 : ℚ) * eNegHalf * (PowerSeries.exp ℚ + 1) = Cser := by
    unfold Cser
    have : eNegHalf * PowerSeries.exp ℚ = eHalf := by
      rw [← eHalf_mul_eHalf, ← mul_assoc, mul_comm eNegHalf eHalf, eHalf_mul_eNegHalf, one_mul]
    linear_combination PowerSeries.C (1 / 2 : ℚ) * this
  have he2 : PowerSeries.C (1 / 2 : ℚ) * eNegHalf * (PowerSeries.exp ℚ - 1) = Sser := by
    unfold Sser
    have : eNegHalf * PowerSeries.exp ℚ = eHalf := by
      rw [← eHalf_mul_eHalf, ← mul_assoc, mul_comm eNegHalf eHalf, eHalf_mul_eNegHalf, one_mul]
    linear_combination PowerSeries.C (1 / 2 : ℚ) * this
  calc Cser * Tser = Tser * (PowerSeries.C (1 / 2 : ℚ) * eNegHalf * (PowerSeries.exp ℚ + 1)) := by
        rw [he1, mul_comm]
    _ = PowerSeries.C (1 / 2 : ℚ) * eNegHalf * (Tser * (PowerSeries.exp ℚ + 1)) := by ring
    _ = PowerSeries.C (1 / 2 : ℚ) * eNegHalf * (PowerSeries.X * (PowerSeries.exp ℚ - 1)) := hm
    _ = PowerSeries.X * (PowerSeries.C (1 / 2 : ℚ) * eNegHalf * (PowerSeries.exp ℚ - 1)) := by ring
    _ = PowerSeries.X * Sser := by rw [he2]

lemma Hser_eq_d2_Tser : Hser = d⁄dX ℚ (d⁄dX ℚ Tser) := by
  -- First derivative of Cser * Tser = X * Sser
  have hd1 := congrArg (d⁄dX ℚ) Cser_mul_Tser
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_Cser,
    Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_Sser,
    PowerSeries.derivative_X, mul_one] at hd1
  have h1 : Cser ^ 2 * d⁄dX ℚ Tser = Sser * Cser + PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X := by
    have hC2 := Cser_sq_sub_Sser_sq
    have hCT := Cser_mul_Tser
    linear_combination Cser * hd1 - PowerSeries.C (1 / 2 : ℚ) * Sser * hCT +
      PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X * hC2
  -- Second derivative: differentiate h1
  have hd2 := congrArg (d⁄dX ℚ) h1
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_pow, derivative_Cser,
    map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_Sser, derivative_Cser,
    Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_C, mul_zero, add_zero,
    PowerSeries.derivative_X, mul_one] at hd2
  have h21 : (2 : ℕ) - 1 = 1 := rfl
  rw [h21, pow_one] at hd2
  simp only [Nat.cast_ofNat] at hd2
  have h2half : (2 : PowerSeries ℚ) * PowerSeries.C (1 / 2 : ℚ) = 1 := by
    have : (2 : PowerSeries ℚ) = PowerSeries.C 2 := (map_ofNat _ 2).symm
    rw [this, ← map_mul]; norm_num
  have hd2' : Cser ^ 2 * d⁄dX ℚ (d⁄dX ℚ Tser) + Cser * Sser * d⁄dX ℚ Tser = Cser ^ 2 := by
    have hC2 := Cser_sq_sub_Sser_sq
    linear_combination hd2 - (Cser * Sser * d⁄dX ℚ Tser) * h2half -
      PowerSeries.C (1 / 2 : ℚ) * hC2 + Cser ^ 2 * h2half
  have h2 : Cser ^ 3 * d⁄dX ℚ (d⁄dX ℚ Tser) = Cser - PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X * Sser := by
    have hC2 := Cser_sq_sub_Sser_sq
    linear_combination Cser * hd2' - Sser * h1 + Cser * hC2
  have hCne : Cser ^ 3 ≠ 0 := by
    intro h0
    have := congrArg PowerSeries.constantCoeff h0
    simp [constantCoeff_Cser] at this
  exact mul_left_cancel₀ hCne (Cser_cube_mul_Hser.trans h2.symm)

/-- Normalized even powers `Dser k = (4^k / (2k)!) * Sser^(2k)`. -/
noncomputable def Dser (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.C (4 ^ k / ((2 * k).factorial : ℚ)) * Sser ^ (2 * k)

lemma d2_Dser_succ (k : ℕ) :
    d⁄dX ℚ (d⁄dX ℚ (Dser (k + 1))) =
      Dser k + PowerSeries.C (((k + 1 : ℚ) ^ 2)) * Dser (k + 1) := by
  unfold Dser
  have hd1 : d⁄dX ℚ (PowerSeries.C (4 ^ (k + 1) / ((2 * (k + 1)).factorial : ℚ)) * Sser ^ (2 * (k + 1))) =
      PowerSeries.C (4 ^ (k + 1) / ((2 * (k + 1)).factorial : ℚ) * ((k : ℚ) + 1)) * (Sser ^ (2 * k + 1) * Cser) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_C, mul_zero, add_zero,
      PowerSeries.derivative_pow, derivative_Sser]
    have hexp : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hexp]
    have hcoef : PowerSeries.C (4 ^ (k + 1) / ((2 * (k + 1)).factorial : ℚ)) *
        ((2 * (k + 1) : ℕ) : PowerSeries ℚ) * PowerSeries.C (1 / 2 : ℚ) =
        PowerSeries.C (4 ^ (k + 1) / ((2 * (k + 1)).factorial : ℚ) * ((k : ℚ) + 1)) := by
      rw [← map_natCast PowerSeries.C, ← map_mul, ← map_mul]
      congr 1; push_cast; ring
    calc PowerSeries.C (4 ^ (k + 1) / ((2 * (k + 1)).factorial : ℚ)) *
            (((2 * (k + 1) : ℕ) : PowerSeries ℚ) * Sser ^ (2 * k + 1) * (PowerSeries.C (1 / 2 : ℚ) * Cser))
        = (PowerSeries.C (4 ^ (k + 1) / ((2 * (k + 1)).factorial : ℚ)) *
            ((2 * (k + 1) : ℕ) : PowerSeries ℚ) * PowerSeries.C (1 / 2 : ℚ)) * (Sser ^ (2 * k + 1) * Cser) := by ring
      _ = _ := by rw [hcoef]
  rw [hd1, Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_C, mul_zero, add_zero,
    Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_pow, derivative_Sser, derivative_Cser]
  simp only [Nat.add_sub_cancel]
  have hC2 : Cser ^ 2 = 1 + Sser ^ 2 := by
    have := Cser_sq_sub_Sser_sq; linear_combination this
  have hpow : Sser ^ (2 * k + 1) * Sser = Sser ^ (2 * (k + 1)) := by
    rw [← pow_succ, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
  have hpow2 : Sser ^ (2 * k) * Sser ^ 2 = Sser ^ (2 * (k + 1)) := by
    rw [← pow_add, show 2 * k + 2 = 2 * (k + 1) by omega]
  have hcoef1 : 4 ^ (k + 1) / ((2 * (k + 1)).factorial : ℚ) * ((k : ℚ) + 1) * ((2 * k + 1 : ℕ) : ℚ) * (1 / 2 : ℚ) =
      4 ^ k / ((2 * k).factorial : ℚ) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    have hne0 : ((2 * k).factorial : ℚ) ≠ 0 := by positivity
    have hne1 : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
    have hne2 : (2 * (k : ℚ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have hcoef2 : 4 ^ (k + 1) / ((2 * (k + 1)).factorial : ℚ) * ((k : ℚ) + 1) *
      (((2 * k + 1 : ℕ) : ℚ) * (1 / 2 : ℚ) + (1 / 2 : ℚ)) =
      ((k + 1 : ℚ) ^ 2) * (4 ^ (k + 1) / ((2 * (k + 1)).factorial : ℚ)) := by
    push_cast; ring
  have hA : Sser ^ (2 * k + 1) * (PowerSeries.C (1 / 2 : ℚ) * Sser) +
      Cser * (((2 * k + 1 : ℕ) : PowerSeries ℚ) * Sser ^ (2 * k) * (PowerSeries.C (1 / 2 : ℚ) * Cser)) =
      PowerSeries.C (((2 * k + 1 : ℕ) : ℚ) * (1 / 2 : ℚ)) * Sser ^ (2 * k) +
      PowerSeries.C (((2 * k + 1 : ℕ) : ℚ) * (1 / 2 : ℚ) + (1 / 2 : ℚ)) * Sser ^ (2 * (k + 1)) := by
    have hCnat : ((2 * k + 1 : ℕ) : PowerSeries ℚ) * PowerSeries.C (1 / 2 : ℚ) =
        PowerSeries.C (((2 * k + 1 : ℕ) : ℚ) * (1 / 2 : ℚ)) := by
      rw [← map_natCast PowerSeries.C, ← map_mul]
    rw [map_add]
    calc Sser ^ (2 * k + 1) * (PowerSeries.C (1 / 2 : ℚ) * Sser) +
          Cser * (((2 * k + 1 : ℕ) : PowerSeries ℚ) * Sser ^ (2 * k) * (PowerSeries.C (1 / 2 : ℚ) * Cser))
        = PowerSeries.C (1 / 2 : ℚ) * (Sser ^ (2 * k + 1) * Sser) +
          (((2 * k + 1 : ℕ) : PowerSeries ℚ) * PowerSeries.C (1 / 2 : ℚ)) * Sser ^ (2 * k) * Cser ^ 2 := by ring
      _ = PowerSeries.C (1 / 2 : ℚ) * Sser ^ (2 * (k + 1)) +
          PowerSeries.C (((2 * k + 1 : ℕ) : ℚ) * (1 / 2 : ℚ)) * Sser ^ (2 * k) * (1 + Sser ^ 2) := by
            rw [hpow, hCnat, hC2]
      _ = PowerSeries.C (((2 * k + 1 : ℕ) : ℚ) * (1 / 2 : ℚ)) * Sser ^ (2 * k) +
          PowerSeries.C (((2 * k + 1 : ℕ) : ℚ) * (1 / 2 : ℚ)) * (Sser ^ (2 * k) * Sser ^ 2) +
          PowerSeries.C (1 / 2 : ℚ) * Sser ^ (2 * (k + 1)) := by ring
      _ = _ := by rw [hpow2]; ring
  rw [hA, mul_add]
  congr 1
  · rw [← mul_assoc, ← map_mul, ← mul_assoc, hcoef1]
  · rw [← mul_assoc, ← map_mul, hcoef2, map_mul, mul_assoc]

noncomputable def dVal (n k : ℕ) : ℚ :=
  ((2 * n).factorial : ℚ) * PowerSeries.coeff (2 * n) (Dser k)

lemma dVal_zero (k : ℕ) : dVal 0 k = if k = 0 then 1 else 0 := by
  unfold dVal Dser
  cases k with
  | zero => simp
  | succ k =>
    rw [if_neg (Nat.succ_ne_zero k), PowerSeries.coeff_C_mul,
      coeff_pow_eq_zero_of_lt constantCoeff_Sser (2 * (k + 1)) 0 (by omega), mul_zero, mul_zero, mul_zero]

lemma dVal_eq_zero_of_gt (n k : ℕ) (hk : n < k) : dVal n k = 0 := by
  unfold dVal Dser
  rw [PowerSeries.coeff_C_mul, coeff_pow_eq_zero_of_lt constantCoeff_Sser (2 * k) (2 * n) (by omega),
    mul_zero, mul_zero]

lemma dVal_succ_zero (n : ℕ) : dVal (n + 1) 0 = 0 := by
  unfold dVal Dser
  simp [PowerSeries.coeff_one]

lemma dVal_succ_succ (n k : ℕ) :
    dVal (n + 1) (k + 1) = dVal n k + ((k + 1 : ℚ) ^ 2) * dVal n (k + 1) := by
  have hc := congrArg (PowerSeries.coeff (2 * n)) (d2_Dser_succ k)
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
    map_add, PowerSeries.coeff_C_mul] at hc
  have hm := congrArg (fun x : ℚ => ((2 * n).factorial : ℚ) * x) hc
  unfold dVal
  have hfac : ((2 * (n + 1)).factorial : ℚ) =
      ((2 * n).factorial : ℚ) * (((2 * n + 1 : ℕ) : ℚ) * ((2 * n + 2 : ℕ) : ℚ)) := by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have heq : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
  rw [heq] at hm
  calc ((2 * (n + 1)).factorial : ℚ) * PowerSeries.coeff (2 * (n + 1)) (Dser (k + 1))
      = ((2 * n).factorial : ℚ) *
          (PowerSeries.coeff (2 * (n + 1)) (Dser (k + 1)) * ((2 * n + 1 + 1 : ℚ)) * ((2 * n + 1 : ℚ))) := by
          rw [hfac]; push_cast; ring
    _ = ((2 * n).factorial : ℚ) *
          (PowerSeries.coeff (2 * n) (Dser k) + (k + 1 : ℚ) ^ 2 * PowerSeries.coeff (2 * n) (Dser (k + 1))) := by
          simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hm
    _ = _ := by ring

lemma coeff_Hser_even_eq (n : ℕ) :
    ((2 * n).factorial : ℚ) * PowerSeries.coeff (2 * n) Hser =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * (k.factorial : ℚ) ^ 2 * dVal n k := by
  rw [coeff_Hser_eq_trunc (2 * n) (2 * n) le_rfl]
  unfold Htrunc
  rw [map_sum, Finset.mul_sum]
  have hsub : ∑ k ∈ Finset.range (n + 1),
        ((2 * n).factorial : ℚ) * PowerSeries.coeff (2 * n) (PowerSeries.C (hCoeff k) * Sser ^ (2 * k)) =
      ∑ k ∈ Finset.range (2 * n + 1),
        ((2 * n).factorial : ℚ) * PowerSeries.coeff (2 * n) (PowerSeries.C (hCoeff k) * Sser ^ (2 * k)) := by
    refine Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ 2 * n + 1)) fun k hk hkn => ?_
    rw [Finset.mem_range] at hk hkn
    rw [PowerSeries.coeff_C_mul, coeff_pow_eq_zero_of_lt constantCoeff_Sser (2 * k) (2 * n) (by omega),
      mul_zero, mul_zero]
  rw [← hsub]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold dVal Dser hCoeff
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  ring

lemma gandhi_eval_eq (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * (k.factorial : ℚ) ^ 2 * dVal n k =
      (-1 : ℚ) ^ n * (Rseq n 0 : ℚ) := by
  let Tsum (r : ℕ) : ℚ :=
    ∑ k ∈ Finset.range (n - r + 1),
      (-1 : ℚ) ^ k * (k.factorial : ℚ) ^ 2 * (Rseq r k : ℚ) * dVal (n - r) k
  have hstep : ∀ r < n, Tsum r = -Tsum (r + 1) := by
    intro r hr
    dsimp only [Tsum]
    have hnr : n - r = (n - (r + 1)) + 1 := by omega
    rw [hnr, Finset.sum_range_succ']
    simp only [dVal_succ_zero, mul_zero, add_zero]
    have hsplit : ∑ k ∈ Finset.range (n - (r + 1) + 1),
        (-1 : ℚ) ^ (k + 1) * ((k + 1).factorial : ℚ) ^ 2 * (Rseq r (k + 1) : ℚ) *
          dVal (n - (r + 1) + 1) (k + 1) =
        (∑ k ∈ Finset.range (n - (r + 1) + 1),
          (-1 : ℚ) ^ (k + 1) * ((k + 1).factorial : ℚ) ^ 2 * (Rseq r (k + 1) : ℚ) *
            dVal (n - (r + 1)) k) +
        (∑ k ∈ Finset.range (n - (r + 1) + 1),
          (-1 : ℚ) ^ (k + 1) * ((k + 1).factorial : ℚ) ^ 2 * (Rseq r (k + 1) : ℚ) *
            (((k + 1 : ℚ) ^ 2) * dVal (n - (r + 1)) (k + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by rw [dVal_succ_succ]; ring
    rw [hsplit]
    have hshift : ∑ k ∈ Finset.range (n - (r + 1) + 1),
        (-1 : ℚ) ^ (k + 1) * ((k + 1).factorial : ℚ) ^ 2 * (Rseq r (k + 1) : ℚ) *
          (((k + 1 : ℚ) ^ 2) * dVal (n - (r + 1)) (k + 1)) =
        ∑ k ∈ Finset.range (n - (r + 1) + 1),
          (-1 : ℚ) ^ k * (k.factorial : ℚ) ^ 2 * (Rseq r k : ℚ) *
            ((k : ℚ) ^ 2 * dVal (n - (r + 1)) k) := by
      let f : ℕ → ℚ := fun k =>
        (-1 : ℚ) ^ k * (k.factorial : ℚ) ^ 2 * (Rseq r k : ℚ) * ((k : ℚ) ^ 2 * dVal (n - (r + 1)) k)
      have h1 := Finset.sum_range_succ' f (n - (r + 1) + 1)
      have h2 := Finset.sum_range_succ f (n - (r + 1) + 1)
      have hf0 : f 0 = 0 := by simp [f]
      have hftop : f (n - (r + 1) + 1) = 0 := by
        dsimp only [f]
        rw [dVal_eq_zero_of_gt (n - (r + 1)) (n - (r + 1) + 1) (by omega), mul_zero, mul_zero]
      rw [hf0, add_zero] at h1
      rw [hftop, add_zero] at h2
      have heq := h1.symm.trans h2
      simpa only [f, Nat.cast_add, Nat.cast_one] using heq
    rw [hshift, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Rseq, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_natCast,
      Int.cast_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  have hind : ∀ r ≤ n, Tsum 0 = (-1 : ℚ) ^ r * Tsum r := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [ih (by omega), hstep r (by omega), pow_succ]; ring
  have hfin := hind n le_rfl
  have hT0 : Tsum 0 = ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * (k.factorial : ℚ) ^ 2 * dVal n k := by
    dsimp only [Tsum]; simp [Rseq]
  have hTn : Tsum n = (Rseq n 0 : ℚ) := by
    dsimp only [Tsum]
    simp only [Nat.sub_self, zero_add, Finset.range_one, Finset.sum_singleton,
      pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, one_mul, dVal_zero, ↓reduceIte, mul_one]
  rw [← hT0, hfin, hTn]

lemma Rseq_zero_eq_bernoulli (m : ℕ) :
    (-1 : ℚ) ^ m * (Rseq m 0 : ℚ) = 2 * (2 ^ (2 * m + 2) - 1) * bernoulli (2 * m + 2) := by
  rw [← gandhi_eval_eq m, ← coeff_Hser_even_eq m, Hser_eq_d2_Tser]
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
  have heq : 2 * m + 1 + 1 = 2 * m + 2 := by omega
  rw [heq]
  have hT : PowerSeries.coeff (2 * m + 2) Tser = -PowerSeries.coeff (2 * m + 2) Gser := by
    unfold Tser
    rw [map_sub, PowerSeries.coeff_X, if_neg (by omega), zero_sub]
  rw [hT, coeff_Gser]
  have hfac : ((2 * m + 2).factorial : ℚ) =
      ((2 * m).factorial : ℚ) * ((2 * m + 1 : ℚ) * (2 * m + 2 : ℚ)) := by
    rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hne0 : ((2 * m).factorial : ℚ) ≠ 0 := by positivity
  have hne1 : (2 * (m : ℚ) + 1) ≠ 0 := by positivity
  have hne2 : (2 * (m : ℚ) + 2) ≠ 0 := by positivity
  rw [hfac]
  push_cast
  field_simp
  ring

/-! ## Part 6: Main theorem -/

theorem main_proof : ∀ n : ℕ, 1 ≤ n →
    (((Matrix.of fun j k : Fin n =>
        (2 * ((j : ℤ) + 1) - ((k : ℤ) + 1)) / (n : ℤ)).permanent : ℤ) : ℚ) =
      2 * (2 ^ (n + 1) - 1) * bernoulli (n + 1) := by
  intro n hn
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    rw [show m + m = 2 * m by omega]
    change (((sunMat (2 * m)).permanent : ℤ) : ℚ) = _
    rw [sunMat_even_permanent m hm, Int.cast_zero,
      bernoulli_eq_zero_of_odd ⟨m, rfl⟩ (by omega), mul_zero]
  · change (((sunMat (2 * m + 1)).permanent : ℤ) : ℚ) = _
    rw [sunMat_odd_permanent m, card_validPerm_eq_vDp m, vDp_one_eq_Rseq_zero m]
    push_cast
    exact Rseq_zero_eq_bernoulli m

end MO403386

theorem OMA.solution : type_of% @OMA.S_mo_403386.main := MO403386.main_proof
