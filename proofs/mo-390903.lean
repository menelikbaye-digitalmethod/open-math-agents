import OMAStatements.S_mo_390903
import Mathlib

namespace OMA.P390903

open Finset Filter

/-! ## Counting the l1 ball in Z^k -/

def cz {k : ℕ} (a : ℤ) (w : Fin k → ℤ) : Fin (k + 1) → ℤ := Fin.cons a w

/-- The l1 ball of radius m in Z^k, built coordinate by coordinate. -/
noncomputable def B : (k : ℕ) → ℕ → Finset (Fin k → ℤ)
  | 0, _ => {fun i => i.elim0}
  | k + 1, m => (Icc (-(m : ℤ)) m).biUnion (fun a => (B k (m - a.natAbs)).image (cz a))

theorem mem_B (k : ℕ) : ∀ (m : ℕ) (v : Fin k → ℤ), v ∈ B k m ↔ ∑ i, (v i).natAbs ≤ m := by
  induction k with
  | zero =>
    intro m v
    simp only [B, Finset.mem_singleton, Finset.univ_eq_empty, Finset.sum_empty, zero_le,
      iff_true]
    funext i; exact i.elim0
  | succ k ih =>
    intro m v
    simp only [B, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, ih]
    constructor
    · rintro ⟨a, ⟨h1, h2⟩, w, hw, rfl⟩
      rw [Fin.sum_univ_succ]
      simp only [cz, Fin.cons_zero, Fin.cons_succ]
      omega
    · intro hv
      rw [Fin.sum_univ_succ] at hv
      refine ⟨v 0, ⟨by omega, by omega⟩, Fin.tail v, ?_, ?_⟩
      · simp only [Fin.tail]; omega
      · simp [cz, Fin.cons_self_tail]

theorem sum_Icc_natAbs (f : ℕ → ℕ) (m : ℕ) :
    ∑ a ∈ Icc (-(m : ℤ)) m, f a.natAbs = f 0 + 2 * ∑ j ∈ range m, f (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hI : Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
        insert (-((m : ℤ) + 1)) (insert ((m : ℤ) + 1) (Icc (-(m : ℤ)) m)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [hI, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Finset.sum_range_succ]
    have e1 : (-((m : ℤ) + 1)).natAbs = m + 1 := by omega
    have e2 : ((m : ℤ) + 1).natAbs = m + 1 := by omega
    rw [e1, e2]; ring

theorem card_B_succ (k m : ℕ) :
    (B (k + 1) m).card = (B k m).card + 2 * ∑ j ∈ range m, (B k j).card := by
  have hdisj : ((Icc (-(m : ℤ)) m : Finset ℤ) : Set ℤ).PairwiseDisjoint
      (fun a => (B k (m - a.natAbs)).image (cz a)) := by
    intro a _ b _ hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_image] at hx hy
    obtain ⟨u, _, rfl⟩ := hx
    obtain ⟨w, _, hw⟩ := hy
    apply hab
    have := congrFun hw 0
    simpa [cz] using this.symm
  rw [B, Finset.card_biUnion hdisj]
  have hinj : ∀ a : ℤ, Function.Injective (cz (k := k) a) :=
    fun a => Fin.cons_right_injective (α := fun _ => ℤ) a
  simp only [Finset.card_image_of_injective _ (hinj _)]
  rw [sum_Icc_natAbs (fun j => (B k (m - j)).card) m]
  simp only [Nat.sub_zero]
  congr 2
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_range] at hj
  congr 2; omega

theorem card_B_zero (m : ℕ) : (B 0 m).card = 1 := by simp [B]

theorem cast_card_B_succ (k m : ℕ) :
    ((B (k + 1) m).card : ℚ) = (B k m).card + 2 * ∑ j ∈ range m, ((B k j).card : ℚ) := by
  rw [card_B_succ]; push_cast; ring

theorem card_B1 (m : ℕ) : ((B 1 m).card : ℚ) = 2 * m + 1 := by
  rw [cast_card_B_succ]; simp [card_B_zero]; ring

theorem card_B2 (m : ℕ) : ((B 2 m).card : ℚ) = 2 * m ^ 2 + 2 * m + 1 := by
  have hs : ∀ m : ℕ, ∑ j ∈ range m, ((B 1 j).card : ℚ) = m ^ 2 := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, card_B1]; push_cast; ring
  rw [cast_card_B_succ, hs, card_B1]; ring

theorem card_B3 (m : ℕ) : ((B 3 m).card : ℚ) = (4 * m ^ 3 + 6 * m ^ 2 + 8 * m + 3) / 3 := by
  have hs : ∀ m : ℕ, ∑ j ∈ range m, ((B 2 j).card : ℚ) = (2 * m ^ 3 + m) / 3 := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, card_B2]; push_cast; ring
  rw [cast_card_B_succ, hs, card_B2]; ring

theorem card_B4 (m : ℕ) :
    ((B 4 m).card : ℚ) = (2 * m ^ 4 + 4 * m ^ 3 + 10 * m ^ 2 + 8 * m + 3) / 3 := by
  have hs : ∀ m : ℕ, ∑ j ∈ range m, ((B 3 j).card : ℚ) = (m ^ 4 + 2 * m ^ 2) / 3 := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, card_B3]; push_cast; ring
  rw [cast_card_B_succ, hs, card_B3]; ring

theorem card_B4_real (m : ℕ) :
    ((B 4 m).card : ℝ) = (2 * m ^ 4 + 4 * m ^ 3 + 10 * m ^ 2 + 8 * m + 3) / 3 := by
  have h := card_B4 m
  have h' : (((B 4 m).card : ℚ) : ℝ) = (((2 * m ^ 4 + 4 * m ^ 3 + 10 * m ^ 2 + 8 * m + 3) / 3
    : ℚ) : ℝ) := by rw [h]
  push_cast at h'
  exact h'

/-! ## The group Z^4 with the eight signed unit vectors -/

abbrev G := Multiplicative (Fin 4 → ℤ)

def gen (i : Fin 4) (b : Bool) : G := Multiplicative.ofAdd (Pi.single i (if b then 1 else -1))

def S : Finset G := Finset.univ.image (fun p : Fin 4 × Bool => gen p.1 p.2)

def nrm (v : Fin 4 → ℤ) : ℕ := ∑ i, (v i).natAbs

theorem nrm_add (u w : Fin 4 → ℤ) : nrm (u + w) ≤ nrm u + nrm w := by
  unfold nrm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  exact Int.natAbs_add_le _ _

theorem nrm_gen (i : Fin 4) (b : Bool) : nrm (Multiplicative.toAdd (gen i b)) = 1 := by
  unfold nrm gen
  rw [toAdd_ofAdd, Finset.sum_eq_single i]
  · cases b <;> simp
  · intro j _ hj; simp [hj]
  · simp

theorem nrm_prod (l : List G) (hl : ∀ x ∈ l, x ∈ S) :
    nrm (Multiplicative.toAdd l.prod) ≤ l.length := by
  induction l with
  | nil => simp [nrm]
  | cons x l ih =>
    have hx : x ∈ S := hl x (by simp)
    have hl' : ∀ y ∈ l, y ∈ S := fun y hy => hl y (by simp [hy])
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨⟨i, b⟩, rfl⟩ := hx
    dsimp only
    rw [List.prod_cons, toAdd_mul, List.length_cons]
    have := nrm_add (Multiplicative.toAdd (gen i b)) (Multiplicative.toAdd l.prod)
    rw [nrm_gen] at this
    have := ih hl'
    omega

def rep (v : Fin 4 → ℤ) (i : Fin 4) : List G := List.replicate (v i).natAbs (gen i (decide (0 ≤ v i)))

def word (v : Fin 4 → ℤ) : List G := rep v 0 ++ rep v 1 ++ rep v 2 ++ rep v 3

theorem word_mem (v : Fin 4 → ℤ) : ∀ x ∈ word v, x ∈ S := by
  intro x hx
  simp only [word, rep, List.mem_append, List.mem_replicate] at hx
  simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
  rcases hx with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩
  · exact ⟨(0, _), rfl⟩
  · exact ⟨(1, _), rfl⟩
  · exact ⟨(2, _), rfl⟩
  · exact ⟨(3, _), rfl⟩

theorem word_length (v : Fin 4 → ℤ) : (word v).length = nrm v := by
  simp [word, rep, nrm, Fin.sum_univ_four, add_assoc]

theorem rep_prod (v : Fin 4 → ℤ) (i : Fin 4) :
    Multiplicative.toAdd (rep v i).prod = Pi.single i (v i) := by
  simp only [rep, List.prod_replicate, gen, toAdd_pow, toAdd_ofAdd]
  rw [← Pi.single_smul']
  congr 1
  by_cases h : 0 ≤ v i
  · simp [h]
  · simp [h]
    rw [abs_of_neg (not_le.mp h), neg_neg]

theorem word_prod (v : Fin 4 → ℤ) : (word v).prod = Multiplicative.ofAdd v := by
  apply Multiplicative.toAdd.injective
  simp only [word, List.prod_append, toAdd_mul, rep_prod, toAdd_ofAdd]
  funext j
  fin_cases j <;> simp

theorem ball_eq (n : ℕ) :
    OMA.S_mo_390903.ball S n = {g : G | nrm (Multiplicative.toAdd g) ≤ n} := by
  ext g
  simp only [OMA.S_mo_390903.ball, Set.mem_setOf_eq]
  constructor
  · rintro ⟨l, hl, hS, rfl⟩
    exact (nrm_prod l hS).trans hl
  · intro hg
    refine ⟨word (Multiplicative.toAdd g), ?_, word_mem _, ?_⟩
    · rw [word_length]; exact hg
    · rw [word_prod]; rfl

theorem closure_S : Subgroup.closure (S : Set G) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hw := word_prod (Multiplicative.toAdd g)
  rw [ofAdd_toAdd] at hw
  rw [← hw]
  · apply Subgroup.list_prod_mem
    intro x hx
    exact Subgroup.subset_closure (word_mem _ x hx)

theorem card_ball (n : ℕ) : Nat.card (OMA.S_mo_390903.ball S n) = (B 4 n).card := by
  have h : OMA.S_mo_390903.ball S n = ↑((B 4 n).image Multiplicative.ofAdd) := by
    rw [ball_eq]
    ext g
    simp only [Set.mem_setOf_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, mem_B]
    constructor
    · intro hg; exact ⟨Multiplicative.toAdd g, hg, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact hv
  rw [h, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ Multiplicative.ofAdd.injective]

theorem limit : Tendsto (fun n : ℕ =>
    (Nat.card (OMA.S_mo_390903.ball S n) : ℝ) / (n : ℝ) ^ 4) atTop (nhds (2 / 3)) := by
  have h := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h2 := ((((h.const_mul (4 / 3)).add ((h.pow 2).const_mul (10 / 3))).add
    ((h.pow 3).const_mul (8 / 3))).add (h.pow 4)).const_add (2 / 3)
  have e : (2 / 3 : ℝ) + (4 / 3 * 0 + 10 / 3 * 0 ^ 2 + 8 / 3 * 0 ^ 3 + 0 ^ 4) = 2 / 3 := by
    norm_num
  rw [e] at h2
  apply h2.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [card_ball, card_B4_real]
  have : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  field_simp
  ring

end OMA.P390903

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390903.main) := by
  intro hmain
  have := hmain OMA.P390903.G OMA.P390903.S OMA.P390903.closure_S 4 (2 / 3) (by norm_num)
    OMA.P390903.limit
  norm_num at this
