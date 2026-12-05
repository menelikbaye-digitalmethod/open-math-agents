import OMAStatements.S_arxiv_1803_04052
import Mathlib

-- Theorem 2.1 (mean) and Lemma 5.1 (last sentence) of arXiv:1803.04052.
-- Part 1: swap the sums; for fixed increasing tuples I, J the words Y with Y (J l) = X (I l) for
-- all l form a product set with a ^ (n - k) elements, and there are C(n,k) increasing tuples.
-- Part 2: squeeze 1 ≤ value ≤ exp ((2 / a) * n ^ (1 - α)) using 1 + x ≤ exp x.

namespace OMA.Proof_arxiv_1803_04052

open Finset Filter Topology

lemma count_fiber (a n k : ℕ) (J : Fin k → Fin n) (hJ : Function.Injective J)
    (g : Fin k → Fin a) :
    (univ.filter (fun Y : Fin n → Fin a => ∀ l, g l = Y (J l))).card = a ^ (n - k) := by
  classical
  set S : Fin n → Finset (Fin a) :=
    fun i => if h : ∃ l, J l = i then {g h.choose} else univ with hS
  have hset : univ.filter (fun Y : Fin n → Fin a => ∀ l, g l = Y (J l)) = Fintype.piFinset S := by
    ext Y
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : ∃ l, J l = i
      · simp only [hS, dif_pos hi, mem_singleton]
        have h2 := hi.choose_spec
        rw [h hi.choose, h2]
      · simp [hS, dif_neg hi]
    · intro h l
      have hl : ∃ l', J l' = J l := ⟨l, rfl⟩
      have h1 := h (J l)
      simp only [hS, dif_pos hl, mem_singleton] at h1
      have h2 : hl.choose = l := hJ hl.choose_spec
      rw [h1, h2]
  rw [hset, Fintype.card_piFinset]
  have hc : ∀ i, (S i).card = if i ∈ univ.image J then 1 else a := by
    intro i
    by_cases hi : ∃ l, J l = i
    · have : i ∈ univ.image J := by simpa using hi
      simp [hS, dif_pos hi, this]
    · have : i ∉ univ.image J := by simpa using hi
      simp [hS, dif_neg hi, this]
  simp only [hc]
  rw [Finset.prod_ite]
  simp only [prod_const_one, one_mul, prod_const]
  congr 1
  rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Finset.card_image_of_injective _ hJ]
  simp

lemma card_strictMono (n k : ℕ) :
    (univ.filter (fun f : Fin k → Fin n => StrictMono f)).card = n.choose k := by
  have e : {f : Fin k → Fin n // StrictMono f} ≃ (Fin k ↪o Fin n) :=
    { toFun := fun f => OrderEmbedding.ofStrictMono f.1 f.2
      invFun := fun f => ⟨f, f.strictMono⟩
      left_inv := fun f => by ext; simp
      right_inv := fun f => by ext; simp }
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Nat.card_congr (e.trans Set.powersetCard.ofFinEmbEquiv), Set.powersetCard.card]
  simp

lemma part1 (a n k : ℕ) (hkn : k ≤ n) :
    ∑ X : Fin n → Fin a, ∑ Y : Fin n → Fin a, OMA.S_arxiv_1803_04052.steeleT k X Y =
      n.choose k ^ 2 * a ^ (2 * n - k) := by
  classical
  unfold OMA.S_arxiv_1803_04052.steeleT
  simp only [Finset.card_filter]
  rw [Finset.sum_congr rfl (fun X _ => Finset.sum_comm), Finset.sum_comm]
  have key : ∀ p : (Fin k → Fin n) × (Fin k → Fin n),
      (∑ X : Fin n → Fin a, ∑ Y : Fin n → Fin a,
        if StrictMono p.1 ∧ StrictMono p.2 ∧ ∀ l, X (p.1 l) = Y (p.2 l) then 1 else 0) =
      if StrictMono p.1 ∧ StrictMono p.2 then a ^ n * a ^ (n - k) else 0 := by
    intro p
    by_cases h : StrictMono p.1 ∧ StrictMono p.2
    · rw [if_pos h]
      have : ∀ X : Fin n → Fin a, (∑ Y : Fin n → Fin a,
          if StrictMono p.1 ∧ StrictMono p.2 ∧ ∀ l, X (p.1 l) = Y (p.2 l) then 1 else 0) =
          a ^ (n - k) := by
        intro X
        rw [← count_fiber a n k p.2 h.2.injective (fun l => X (p.1 l)), Finset.card_filter]
        refine Finset.sum_congr rfl (fun Y _ => ?_)
        simp [h.1, h.2]
      simp [this]
    · rw [if_neg h]
      refine Finset.sum_eq_zero (fun X _ => Finset.sum_eq_zero (fun Y _ => ?_))
      rw [if_neg]
      tauto
  rw [Finset.sum_congr rfl (fun p _ => key p), ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hc : (univ.filter (fun p : (Fin k → Fin n) × (Fin k → Fin n) =>
      StrictMono p.1 ∧ StrictMono p.2)).card = n.choose k ^ 2 := by
    have : univ.filter (fun p : (Fin k → Fin n) × (Fin k → Fin n) =>
        StrictMono p.1 ∧ StrictMono p.2) =
        (univ.filter (fun f : Fin k → Fin n => StrictMono f)) ×ˢ
          (univ.filter (fun f : Fin k → Fin n => StrictMono f)) := by
      ext p; simp
    rw [this, Finset.card_product, card_strictMono, sq]
  rw [hc, ← pow_add]
  congr 2
  omega

lemma part2 (a α : ℝ) (ha : 0 < a) (h1 : 1 < α) :
    Tendsto (fun n : ℕ => (1 + 1 / Real.sqrt (a * (n : ℝ) ^ α)) ^
      (2 * (n : ℝ) / (1 + Real.sqrt (a * (n : ℝ) ^ α)))) atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ => Real.exp (2 / a * (n : ℝ) ^ (-(α - 1)))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(α - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    have := (Real.continuous_exp.tendsto _).comp (h0.const_mul (2 / a))
    simpa [Function.comp_def] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with n
    apply Real.one_le_rpow
    · have : 0 ≤ 1 / Real.sqrt (a * (n : ℝ) ^ α) := by positivity
      linarith
    · positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hp : 0 < a * (n : ℝ) ^ α := by positivity
    have hss : Real.sqrt (a * (n : ℝ) ^ α) * Real.sqrt (a * (n : ℝ) ^ α) = a * (n : ℝ) ^ α :=
      Real.mul_self_sqrt hp.le
    have hs0 : 0 < Real.sqrt (a * (n : ℝ) ^ α) := Real.sqrt_pos.mpr hp
    generalize Real.sqrt (a * (n : ℝ) ^ α) = s at hss hs0 ⊢
    have hb : 1 + 1 / s ≤ Real.exp (1 / s) := by linarith [Real.add_one_le_exp (1 / s)]
    calc (1 + 1 / s) ^ (2 * (n : ℝ) / (1 + s))
        ≤ (Real.exp (1 / s)) ^ (2 * (n : ℝ) / (1 + s)) :=
          Real.rpow_le_rpow (by positivity) hb (by positivity)
      _ = Real.exp (1 / s * (2 * (n : ℝ) / (1 + s))) := by rw [← Real.exp_mul]
      _ ≤ Real.exp (2 / a * (n : ℝ) ^ (-(α - 1))) := by
          apply Real.exp_le_exp.mpr
          have e1 : (n : ℝ) ^ (-(α - 1)) = n / (n : ℝ) ^ α := by
            rw [show -(α - 1) = 1 - α by ring, Real.rpow_sub hn', Real.rpow_one]
          have e2 : 2 / a * ((n : ℝ) / (n : ℝ) ^ α) = 2 * n / (s * s) := by
            rw [hss]; field_simp
          rw [e1, e2, show 1 / s * (2 * (n : ℝ) / (1 + s)) = 2 * n / (s * (1 + s)) by field_simp]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

end OMA.Proof_arxiv_1803_04052

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_04052.main :=
  ⟨fun a n k _ _ hkn => OMA.Proof_arxiv_1803_04052.part1 a n k hkn,
   fun a α ha h1 _ => OMA.Proof_arxiv_1803_04052.part2 a α ha h1⟩
