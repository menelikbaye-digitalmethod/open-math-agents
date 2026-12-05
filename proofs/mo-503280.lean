import OMAStatements.S_mo_503280
import Mathlib

namespace OMA.S_mo_503280

lemma card_const_le {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (b : Bool) :
    (Finset.univ.filter (fun c : α → Bool => ∀ p ∈ S, c p = b)).card * 2 ^ S.card
      ≤ 2 ^ Fintype.card α := by
  classical
  have h1 : (Finset.univ.filter (fun c : α → Bool => ∀ p ∈ S, c p = b)).card
      ≤ Fintype.card ({p : α // p ∉ S} → Bool) := by
    rw [← Fintype.card_subtype]
    apply Fintype.card_le_of_injective
      (fun c : {c : α → Bool // ∀ p ∈ S, c p = b} => fun q : {p : α // p ∉ S} => c.1 q.1)
    intro c d h
    apply Subtype.ext
    funext p
    by_cases hp : p ∈ S
    · rw [c.2 p hp, d.2 p hp]
    · exact congrFun h ⟨p, hp⟩
  have h2 : Fintype.card ({p : α // p ∉ S} → Bool) = 2 ^ (Fintype.card α - S.card) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl]
    simp
  have h3 : S.card ≤ Fintype.card α := Finset.card_le_univ S
  calc _ ≤ 2 ^ (Fintype.card α - S.card) * 2 ^ S.card := Nat.mul_le_mul_right _ (h1.trans h2.le)
    _ = 2 ^ Fintype.card α := by rw [← pow_add, Nat.sub_add_cancel h3]

/-- The block as a finset of cells. -/
def sq (n x y k : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter
    (fun p => x ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) < x + k ∧ y ≤ (p.2 : ℕ) ∧ (p.2 : ℕ) < y + k)

lemma sq_card (n x y k : ℕ) (hx : x + k ≤ n) (hy : y + k ≤ n) : k ^ 2 ≤ (sq n x y k).card := by
  have h := Finset.card_le_card_of_surjOn (s := sq n x y k)
    (t := Finset.range k ×ˢ Finset.range k)
    (fun p => ((p.1 : ℕ) - x, (p.2 : ℕ) - y)) (by
      intro q hq
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hq
      refine ⟨(⟨x + q.1, by omega⟩, ⟨y + q.2, by omega⟩), ?_, ?_⟩
      · rw [Finset.mem_coe]
        simp only [sq, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · simp)
  simpa [Finset.card_product, pow_two] using h

open Classical in
lemma bad_card (n k : ℕ) :
    (Finset.univ.filter (fun c : Fin n × Fin n → Bool =>
      ∃ x y : ℕ, x + k ≤ n ∧ y + k ≤ n ∧ ConstOn n c x y k)).card * 2 ^ (k ^ 2)
      ≤ 2 * (n + 1) ^ 2 * 2 ^ (n ^ 2) := by
  classical
  set F : ℕ × ℕ × Bool → Finset (Fin n × Fin n → Bool) := fun t =>
    if t.1 + k ≤ n ∧ t.2.1 + k ≤ n then
      Finset.univ.filter (fun c : Fin n × Fin n → Bool => ∀ p ∈ sq n t.1 t.2.1 k, c p = t.2.2)
    else ∅ with hF
  set T : Finset (ℕ × ℕ × Bool) :=
    Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ (Finset.univ : Finset Bool) with hT
  have hsub : (Finset.univ.filter (fun c : Fin n × Fin n → Bool =>
      ∃ x y : ℕ, x + k ≤ n ∧ y + k ≤ n ∧ ConstOn n c x y k)) ⊆ T.biUnion F := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨x, y, hx, hy, b, hb⟩ := hc
    rw [Finset.mem_biUnion]
    refine ⟨(x, y, b), ?_, ?_⟩
    · simp only [hT, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
      omega
    · simp only [hF, hx, hy, and_self, if_true, Finset.mem_filter, Finset.mem_univ, true_and]
      intro p hp
      simp only [sq, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact hb p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have hone : ∀ t ∈ T, (F t).card * 2 ^ (k ^ 2) ≤ 2 ^ (n ^ 2) := by
    intro t _
    by_cases h : t.1 + k ≤ n ∧ t.2.1 + k ≤ n
    · simp only [hF, h, and_self, if_true]
      have h1 := card_const_le (sq n t.1 t.2.1 k) t.2.2
      have h2 := sq_card n t.1 t.2.1 k h.1 h.2
      have h3 : (2 : ℕ) ^ (k ^ 2) ≤ 2 ^ (sq n t.1 t.2.1 k).card :=
        Nat.pow_le_pow_right (by norm_num) h2
      have h4 : Fintype.card (Fin n × Fin n) = n ^ 2 := by simp [pow_two]
      rw [h4] at h1
      exact (Nat.mul_le_mul_left _ h3).trans h1
    · simp [hF, h]
  have hTc : T.card = 2 * (n + 1) ^ 2 := by
    simp [hT, Finset.card_product]; ring
  calc _ ≤ (T.biUnion F).card * 2 ^ (k ^ 2) := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ t ∈ T, (F t).card) * 2 ^ (k ^ 2) := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ t ∈ T, (F t).card * 2 ^ (k ^ 2) := Finset.sum_mul _ _ _
    _ ≤ ∑ _t ∈ T, 2 ^ (n ^ 2) := Finset.sum_le_sum hone
    _ = 2 * (n + 1) ^ 2 * 2 ^ (n ^ 2) := by rw [Finset.sum_const, hTc, smul_eq_mul]

lemma M_le_of (n m : ℕ) (c : Fin n × Fin n → Bool) (h : ∀ j, HasSquare n c j → j ≤ m) :
    M n c ≤ m := by
  unfold M
  by_cases hne : {k | HasSquare n c k}.Nonempty
  · exact csSup_le hne h
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp

lemma M_le_n (n : ℕ) (c : Fin n × Fin n → Bool) : M n c ≤ n := by
  apply M_le_of
  rintro j ⟨_, x, y, hx, _, _⟩
  omega

lemma M_le (n k : ℕ) (c : Fin n × Fin n → Bool)
    (h : ¬ ∃ x y : ℕ, x + k ≤ n ∧ y + k ≤ n ∧ ConstOn n c x y k) : M n c ≤ k := by
  apply M_le_of
  rintro j ⟨_, x, y, hx, hy, b, hb⟩
  by_contra hlt
  exact h ⟨x, y, by omega, by omega, b, fun p h1 h2 h3 h4 => hb p h1 (by omega) h3 (by omega)⟩

lemma sum_le (n k : ℕ) (h : (n + 1) ^ 3 ≤ 2 ^ (k ^ 2)) :
    ∑ c : Fin n × Fin n → Bool, M n c ≤ (k + 2) * 2 ^ (n ^ 2) := by
  classical
  set B := Finset.univ.filter (fun c : Fin n × Fin n → Bool =>
      ∃ x y : ℕ, x + k ≤ n ∧ y + k ≤ n ∧ ConstOn n c x y k) with hB
  have h1 : ∀ c : Fin n × Fin n → Bool, M n c ≤ k + if c ∈ B then n else 0 := by
    intro c
    by_cases hc : c ∈ B
    · simp only [hc, if_true]
      exact (M_le_n n c).trans (Nat.le_add_left _ _)
    · simp only [hc, if_false, add_zero]
      apply M_le
      intro h'
      exact hc (by rw [hB]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
  have h2 : ∑ c : Fin n × Fin n → Bool, M n c ≤ k * 2 ^ (n ^ 2) + n * B.card := by
    calc _ ≤ ∑ c : Fin n × Fin n → Bool, (k + if c ∈ B then n else 0) :=
          Finset.sum_le_sum (fun c _ => h1 c)
      _ = k * 2 ^ (n ^ 2) + n * B.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_mem, Finset.univ_inter,
            Finset.sum_const, Finset.card_univ]
          simp [pow_two, mul_comm]
  have h3 := bad_card n k
  rw [← hB] at h3
  have h4 : B.card * (n + 1) ^ 3 ≤ 2 * (n + 1) ^ 2 * 2 ^ (n ^ 2) :=
    (Nat.mul_le_mul_left _ h).trans h3
  have h5 : B.card * (n + 1) ≤ 2 * 2 ^ (n ^ 2) := by
    have hpos : 0 < (n + 1) ^ 2 := by positivity
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc B.card * (n + 1) * (n + 1) ^ 2 = B.card * (n + 1) ^ 3 := by ring
      _ ≤ 2 * (n + 1) ^ 2 * 2 ^ (n ^ 2) := h4
      _ = 2 * 2 ^ (n ^ 2) * (n + 1) ^ 2 := by ring
  have h6 : n * B.card ≤ 2 * 2 ^ (n ^ 2) := by
    calc n * B.card ≤ B.card * (n + 1) := by nlinarith
      _ ≤ _ := h5
  calc _ ≤ k * 2 ^ (n ^ 2) + n * B.card := h2
    _ ≤ k * 2 ^ (n ^ 2) + 2 * 2 ^ (n ^ 2) := Nat.add_le_add_left h6 _
    _ = (k + 2) * 2 ^ (n ^ 2) := by ring

lemma E_le (n k : ℕ) (h : (n + 1) ^ 3 ≤ 2 ^ (k ^ 2)) : E n ≤ k + 2 := by
  unfold E
  rw [div_le_iff₀ (by positivity)]
  have := sum_le n k h
  exact_mod_cast this

lemma E_nonneg (n : ℕ) : 0 ≤ E n := by
  unfold E
  positivity

lemma E_bound (n : ℕ) (hn : 3 ≤ n) :
    E n / Real.log n ≤ (Real.sqrt 10 + 3) / Real.sqrt (Real.log n) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog1 : 1 ≤ Real.log n := by
    have : Real.exp 1 ≤ n := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1) this
  set L := Real.log ((n : ℝ) + 1) with hL
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have hL2 : L ≤ 2 * Real.log n := by
    have : Real.log ((n : ℝ) ^ 2) = 2 * Real.log n := by
      rw [Real.log_pow]; norm_num
    rw [← this]
    apply Real.log_le_log (by linarith)
    nlinarith
  set k := ⌈Real.sqrt (5 * L)⌉₊ with hk
  have hk1 : Real.sqrt (5 * L) ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < Real.sqrt (5 * L) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hk3 : 5 * L ≤ (k : ℝ) ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 * L by positivity)
    nlinarith [Real.sqrt_nonneg (5 * L)]
  have hpow : (n + 1) ^ 3 ≤ 2 ^ (k ^ 2) := by
    have h2 : ((n : ℝ) + 1) ^ 3 ≤ (2 : ℝ) ^ (k ^ 2) := by
      have e1 : ((n : ℝ) + 1) ^ 3 = Real.exp (3 * L) := by
        rw [hL, mul_comm, Real.exp_mul, Real.exp_log (by linarith)]
        norm_num
      have e2 : (2 : ℝ) ^ (k ^ 2) = Real.exp (((k : ℝ) ^ 2) * Real.log 2) := by
        rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num)]
        norm_cast
      rw [e1, e2]
      apply Real.exp_le_exp.mpr
      have := Real.log_two_gt_d9
      nlinarith
    exact_mod_cast h2
  have hE := E_le n k hpow
  have hs : Real.sqrt (5 * L) ≤ Real.sqrt 10 * Real.sqrt (Real.log n) := by
    rw [← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    linarith
  have hsq1 : 1 ≤ Real.sqrt (Real.log n) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hlog1
  have hEn : E n ≤ (Real.sqrt 10 + 3) * Real.sqrt (Real.log n) := by
    have : (0 : ℝ) ≤ Real.sqrt 10 := Real.sqrt_nonneg _
    nlinarith
  have hsqpos : 0 < Real.sqrt (Real.log n) := by linarith
  have hlogeq : Real.log n = Real.sqrt (Real.log n) * Real.sqrt (Real.log n) :=
    (Real.mul_self_sqrt (by linarith)).symm
  rw [div_le_div_iff₀ (by linarith) hsqpos]
  calc E n * Real.sqrt (Real.log n)
      ≤ (Real.sqrt 10 + 3) * Real.sqrt (Real.log n) * Real.sqrt (Real.log n) :=
        mul_le_mul_of_nonneg_right hEn hsqpos.le
    _ = (Real.sqrt 10 + 3) * Real.log n := by rw [mul_assoc, ← hlogeq]

end OMA.S_mo_503280

theorem OMA.solution : type_of% @OMA.S_mo_503280.main := by
  apply Filter.Tendsto.limsup_eq
  have hg : Filter.Tendsto (fun n : ℕ => (Real.sqrt 10 + 3) / Real.sqrt (Real.log n))
      Filter.atTop (nhds 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds
      (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  refine squeeze_zero' ?_ ?_ hg
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    apply div_nonneg (OMA.S_mo_503280.E_nonneg n)
    exact Real.log_nonneg (by exact_mod_cast hn)
  · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    exact OMA.S_mo_503280.E_bound n hn
