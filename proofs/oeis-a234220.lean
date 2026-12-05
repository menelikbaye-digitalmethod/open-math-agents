import OMAStatements.S_oeis_a234220
import Mathlib

open PowerSeries OMA.S_oeis_a234220 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a234220.main := by
  have hR : ∀ d c' : Fin (5 ^ 2), BlockOK (finFunctionFinEquiv.symm d : Fin 2 → Fin 5) (finFunctionFinEquiv.symm c') ↔ (d.val % 5 + c'.val / 5 = d.val / 5 + c'.val % 5 + 3 ∨ d.val / 5 + c'.val % 5 = d.val % 5 + c'.val / 5 + 3) := by
    unfold BlockOK
    decide +kernel
  have h0 : ∀ d : Fin (5 ^ 2), (1 : ℤ) = ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : List ℤ).getD d.val 0 := by
    decide +kernel
  have hs0 : ∀ d : Fin (5 ^ 2), (∑ c' : Fin (5 ^ 2), (if (d.val % 5 + c'.val / 5 = d.val / 5 + c'.val % 5 + 3 ∨ d.val / 5 + c'.val % 5 = d.val % 5 + c'.val / 5 + 3) then (1 : ℤ) else 0) * ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : List ℤ).getD c'.val 0) = ([4, 4, 4, 5, 4, 4, 4, 4, 4, 5, 4, 4, 4, 4, 4, 5, 4, 4, 4, 4, 4, 5, 4, 4, 4] : List ℤ).getD d.val 0 := by
    decide +kernel
  have hs1 : ∀ d : Fin (5 ^ 2), (∑ c' : Fin (5 ^ 2), (if (d.val % 5 + c'.val / 5 = d.val / 5 + c'.val % 5 + 3 ∨ d.val / 5 + c'.val % 5 = d.val % 5 + c'.val / 5 + 3) then (1 : ℤ) else 0) * ([4, 4, 4, 5, 4, 4, 4, 4, 4, 5, 4, 4, 4, 4, 4, 5, 4, 4, 4, 4, 4, 5, 4, 4, 4] : List ℤ).getD c'.val 0) = ([20, 16, 16, 20, 16, 16, 20, 16, 16, 20, 16, 16, 20, 16, 16, 20, 16, 16, 20, 16, 16, 20, 16, 16, 20] : List ℤ).getD d.val 0 := by
    decide +kernel
  have hs2 : ∀ d : Fin (5 ^ 2), (∑ c' : Fin (5 ^ 2), (if (d.val % 5 + c'.val / 5 = d.val / 5 + c'.val % 5 + 3 ∨ d.val / 5 + c'.val % 5 = d.val % 5 + c'.val / 5 + 3) then (1 : ℤ) else 0) * ([20, 16, 16, 20, 16, 16, 20, 16, 16, 20, 16, 16, 20, 16, 16, 20, 16, 16, 20, 16, 16, 20, 16, 16, 20] : List ℤ).getD c'.val 0) = ([80, 64, 64, 100, 64, 64, 80, 64, 64, 100, 64, 64, 80, 64, 64, 100, 64, 64, 80, 64, 64, 100, 64, 64, 80] : List ℤ).getD d.val 0 := by
    decide +kernel
  have hbase : ∀ d : Fin (5 ^ 2), (1 : ℤ) * ([80, 64, 64, 100, 64, 64, 80, 64, 64, 100, 64, 64, 80, 64, 64, 100, 64, 64, 80, 64, 64, 100, 64, 64, 80] : List ℤ).getD d.val 0 + (-4 : ℤ) * ([20, 16, 16, 20, 16, 16, 20, 16, 16, 20, 16, 16, 20, 16, 16, 20, 16, 16, 20, 16, 16, 20, 16, 16, 20] : List ℤ).getD d.val 0 + (-20 : ℤ) * ([4, 4, 4, 5, 4, 4, 4, 4, 4, 5, 4, 4, 4, 4, 4, 5, 4, 4, 4, 4, 4, 5, 4, 4, 4] : List ℤ).getD d.val 0 + (80 : ℤ) * ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : List ℤ).getD d.val 0 = 0 := by
    decide +kernel
  have hsum0 : (∑ d : Fin (5 ^ 2), ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : List ℤ).getD d.val 0) = 25 := by
    decide +kernel
  have hsum1 : (∑ d : Fin (5 ^ 2), ([4, 4, 4, 5, 4, 4, 4, 4, 4, 5, 4, 4, 4, 4, 4, 5, 4, 4, 4, 4, 4, 5, 4, 4, 4] : List ℤ).getD d.val 0) = 104 := by
    decide +kernel
  have hsum2 : (∑ d : Fin (5 ^ 2), ([20, 16, 16, 20, 16, 16, 20, 16, 16, 20, 16, 16, 20, 16, 16, 20, 16, 16, 20, 16, 16, 20, 16, 16, 20] : List ℤ).getD d.val 0) = 436 := by
    decide +kernel
  have hsum3 : (∑ d : Fin (5 ^ 2), ([80, 64, 64, 100, 64, 64, 80, 64, 64, 100, 64, 64, 80, 64, 64, 100, 64, 64, 80, 64, 64, 100, 64, 64, 80] : List ℤ).getD d.val 0) = 1824 := by
    decide +kernel
  classical
  have Lcons : ∀ (n : ℕ) (b : (Fin 2 → Fin 5)) (y : Fin (n + 1) → (Fin 2 → Fin 5)),
      (∀ i : Fin (n + 1), BlockOK ((Fin.cons b y : Fin (n + 2) → (Fin 2 → Fin 5)) i.castSucc)
        ((Fin.cons b y : Fin (n + 2) → (Fin 2 → Fin 5)) i.succ)) ↔
        BlockOK b (y 0) ∧ ∀ i : Fin n, BlockOK (y i.castSucc) (y i.succ) := by
    intro n b y
    constructor
    · intro h
      refine ⟨by simpa using h 0, fun i => ?_⟩
      have := h i.succ
      rw [← Fin.succ_castSucc] at this
      simpa using this
    · rintro ⟨h0, hy⟩ i
      refine Fin.cases ?_ (fun i' => ?_) i
      · simpa using h0
      · have := hy i'
        rw [← Fin.succ_castSucc]
        simpa using this
  obtain ⟨c, hc⟩ : ∃ c : (n : ℕ) → (Fin 2 → Fin 5) → ℤ, c = fun n b =>
      ((Finset.univ.filter (fun x : Fin (n + 1) → (Fin 2 → Fin 5) =>
        (∀ i : Fin n, BlockOK (x i.castSucc) (x i.succ)) ∧ x 0 = b)).card : ℤ) :=
    ⟨_, rfl⟩
  have L1 : ∀ n : ℕ, (a n : ℤ) = ∑ b : (Fin 2 → Fin 5), c n b := by
    intro n
    have h0 : a n = (Finset.univ.filter (fun x : Fin (n + 1) → (Fin 2 → Fin 5) =>
        ∀ i : Fin n, BlockOK (x i.castSucc) (x i.succ))).card := by
      unfold a
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h0, Finset.card_eq_sum_card_fiberwise (f := fun x => x 0) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)), hc]
    push_cast
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.filter_filter]
  have L2 : ∀ b : (Fin 2 → Fin 5), c 0 b = 1 := by
    intro b
    rw [hc]
    beta_reduce
    have : (Finset.univ.filter (fun x : Fin (0 + 1) → (Fin 2 → Fin 5) =>
        (∀ i : Fin 0, BlockOK (x i.castSucc) (x i.succ)) ∧ x 0 = b)) = {fun _ => b} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨-, hx⟩
        funext i
        have hi : i = 0 := Fin.ext (by omega)
        rw [hi, hx]
      · rintro rfl
        exact ⟨fun i => i.elim0, rfl⟩
    rw [this]
    simp
  have L3 : ∀ (n : ℕ) (b : (Fin 2 → Fin 5)), c (n + 1) b =
      ∑ a' : (Fin 2 → Fin 5), (if BlockOK b a' then 1 else 0) * c n a' := by
    intro n b
    rw [hc]
    simp only
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x (Fin.succ 0)) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
    push_cast
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    rw [Finset.filter_filter]
    split_ifs with h
    · rw [one_mul]
      congr 1
      refine Finset.card_nbij' (fun x => Fin.tail x) (fun y => Fin.cons b y) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
        obtain ⟨⟨hg, h0⟩, h1⟩ := hx
        rw [← Fin.cons_self_tail x, h0] at hg
        exact ⟨((Lcons n b _).mp hg).2, h1⟩
      · intro y hy
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
        obtain ⟨hg, h0⟩ := hy
        refine ⟨⟨(Lcons n b y).mpr ⟨h0 ▸ h, hg⟩, rfl⟩, h0⟩
      · intro x hx
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
        obtain ⟨⟨hg, h0⟩, h1⟩ := hx
        show Fin.cons b (Fin.tail x) = x
        rw [← h0]
        exact Fin.cons_self_tail x
      · intro y hy
        simp
    · rw [zero_mul]
      have : (Finset.univ.filter (fun x : Fin (n + 1 + 1) → (Fin 2 → Fin 5) =>
          ((∀ i : Fin (n + 1), BlockOK (x i.castSucc) (x i.succ)) ∧ x 0 = b) ∧
            x (Fin.succ 0) = a')) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hg, h0⟩, h1⟩
        rw [← Fin.cons_self_tail x, h0] at hg
        have := (Lcons n b _).mp hg
        exact h (h1 ▸ this.1)
      rw [this]
      simp
  have hT0 : ∀ d : Fin (5 ^ 2), c 0 (finFunctionFinEquiv.symm d) = ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : List ℤ).getD d.val 0 := by
    intro d
    rw [L2]
    exact h0 d
  have hT1 : ∀ d : Fin (5 ^ 2), c 1 (finFunctionFinEquiv.symm d) = ([4, 4, 4, 5, 4, 4, 4, 4, 4, 5, 4, 4, 4, 4, 4, 5, 4, 4, 4, 4, 4, 5, 4, 4, 4] : List ℤ).getD d.val 0 := by
    intro d
    rw [show c 1 = c (0 + 1) from rfl, L3, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hR, hT0]
    exact hs0 d
  have hT2 : ∀ d : Fin (5 ^ 2), c 2 (finFunctionFinEquiv.symm d) = ([20, 16, 16, 20, 16, 16, 20, 16, 16, 20, 16, 16, 20, 16, 16, 20, 16, 16, 20, 16, 16, 20, 16, 16, 20] : List ℤ).getD d.val 0 := by
    intro d
    rw [show c 2 = c (1 + 1) from rfl, L3, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hR, hT1]
    exact hs1 d
  have hT3 : ∀ d : Fin (5 ^ 2), c 3 (finFunctionFinEquiv.symm d) = ([80, 64, 64, 100, 64, 64, 80, 64, 64, 100, 64, 64, 80, 64, 64, 100, 64, 64, 80, 64, 64, 100, 64, 64, 80] : List ℤ).getD d.val 0 := by
    intro d
    rw [show c 3 = c (2 + 1) from rfl, L3, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hR, hT2]
    exact hs2 d
  have hrec : ∀ (n : ℕ) (b : Fin 2 → Fin 5), (1 : ℤ) * c (n + 3) b + (-4 : ℤ) * c (n + 2) b + (-20 : ℤ) * c (n + 1) b + (80 : ℤ) * c (n + 0) b = 0 := by
    intro n
    induction n with
    | zero =>
      intro b
      rw [← finFunctionFinEquiv.symm_apply_apply b]
      simp only [Nat.zero_add, hT0, hT1, hT2, hT3]
      exact hbase (finFunctionFinEquiv b)
    | succ n ih =>
      intro b
      show (1 : ℤ) * c (n + 3 + 1) b + (-4 : ℤ) * c (n + 2 + 1) b + (-20 : ℤ) * c (n + 1 + 1) b + (80 : ℤ) * c (n + 0 + 1) b = 0
      rw [L3 (n + 3) b, L3 (n + 2) b, L3 (n + 1) b, L3 (n + 0) b]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun a' _ => ?_)
      have := ih a'
      generalize (if BlockOK b a' then (1 : ℤ) else 0) = m
      linear_combination m * this
  have hA : ∀ n : ℕ, (1 : ℤ) * (a (n + 3) : ℤ) + (-4 : ℤ) * (a (n + 2) : ℤ) + (-20 : ℤ) * (a (n + 1) : ℤ) + (80 : ℤ) * (a (n + 0) : ℤ) = 0 := by
    intro n
    rw [L1 (n + 3), L1 (n + 2), L1 (n + 1), L1 (n + 0)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero (fun b _ => hrec n b)
  have ha0 : (a 0 : ℤ) = 25 := by
    rw [L1, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hT0]
    exact hsum0
  have ha1 : (a 1 : ℤ) = 104 := by
    rw [L1, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hT1]
    exact hsum1
  have ha2 : (a 2 : ℤ) = 436 := by
    rw [L1, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hT2]
    exact hsum2
  have ha3 : (a 3 : ℤ) = 1824 := by
    rw [L1, ← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [hT3]
    exact hsum3
  clear hs0 hs1 hs2 hsum0 hsum1 hsum2 hsum3 hT0 hT1 hT2 hT3 hbase h0 hR hrec L1 L2 L3 Lcons hc
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℚ, f = fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) := ⟨_, rfl⟩
  have hf0 : f 0 = 0 := by rw [hf]; simp
  have hf1 : f 1 = 104 := by
    rw [hf]
    simp only [show ¬ ((1 : ℕ) = 0) by norm_num, if_false]
    exact_mod_cast ha1
  have hf2 : f 2 = 436 := by
    rw [hf]
    simp only [show ¬ ((2 : ℕ) = 0) by norm_num, if_false]
    exact_mod_cast ha2
  have hf3 : f 3 = 1824 := by
    rw [hf]
    simp only [show ¬ ((3 : ℕ) = 0) by norm_num, if_false]
    exact_mod_cast ha3
  have hfr : ∀ m : ℕ, (1 : ℚ) * f (m + 4) + (-4 : ℚ) * f (m + 3) + (-20 : ℚ) * f (m + 2) + (80 : ℚ) * f (m + 1) = 0 := by
    intro m
    rw [hf]
    simp only [show ∀ k : ℕ, ¬ (m + (k + 1) = 0) from fun k => by omega, if_false]
    have := hA (m + 1)
    simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] at this
    exact_mod_cast this
  have key : C (1 : ℚ) * (X ^ 0 * PowerSeries.mk f) + C (-4 : ℚ) * (X ^ 1 * PowerSeries.mk f) + C (-20 : ℚ) * (X ^ 2 * PowerSeries.mk f) + C (80 : ℚ) * (X ^ 3 * PowerSeries.mk f) = C (104 : ℚ) * X ^ 1 + C (20 : ℚ) * X ^ 2 + C (-2000 : ℚ) * X ^ 3 := by
    ext n
    simp only [map_add, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_mk]
    rcases Nat.lt_or_ge n 4 with h | h
    · interval_cases n <;> norm_num [hf0, hf1, hf2, hf3]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have c0 : 0 ≤ m + 4 := by omega
      have e0 : m + 4 - 0 = m + 4 := by omega
      have c1 : 1 ≤ m + 4 := by omega
      have e1 : m + 4 - 1 = m + 3 := by omega
      have c2 : 2 ≤ m + 4 := by omega
      have e2 : m + 4 - 2 = m + 2 := by omega
      have c3 : 3 ≤ m + 4 := by omega
      have e3 : m + 4 - 3 = m + 1 := by omega
      have d1 : ¬ (m + 4 = 1) := by omega
      have d2 : ¬ (m + 4 = 2) := by omega
      have d3 : ¬ (m + 4 = 3) := by omega
      simp only [if_pos c0, e0, if_pos c1, e1, if_pos c2, e2, if_pos c3, e3, if_neg d1, if_neg d2, if_neg d3]
      linear_combination hfr m
  simp only [map_neg, map_ofNat, map_one] at key
  have hcl : ∀ m : ℕ, (a (2 * m) : ℤ) = 16 * 16 ^ m + 9 * 20 ^ m ∧
      (a (2 * m + 1) : ℤ) = 64 * 16 ^ m + 40 * 20 ^ m ∧
      (a (2 * m + 2) : ℤ) = 256 * 16 ^ m + 180 * 20 ^ m := by
    intro m
    induction m with
    | zero => refine ⟨?_, ?_, ?_⟩ <;> norm_num [ha0, ha1, ha2]
    | succ m ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have e1 := hA (2 * m)
      have e2 := hA (2 * m + 1)
      simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] at e1 e2
      have h4 : (a (2 * m + 3) : ℤ) = 1024 * 16 ^ m + 800 * 20 ^ m := by
        linear_combination e1 + 4 * h3 + 20 * h2 - 80 * h1
      have h5 : (a (2 * m + 4) : ℤ) = 4096 * 16 ^ m + 3600 * 20 ^ m := by
        linear_combination e2 + 4 * h4 + 20 * h3 - 80 * h2
      refine ⟨?_, ?_, ?_⟩
      · rw [show 2 * (m + 1) = 2 * m + 2 from by ring, h3]; ring
      · rw [show 2 * (m + 1) + 1 = 2 * m + 3 from by ring, h4]; ring
      · rw [show 2 * (m + 1) + 2 = 2 * m + 4 from by ring, h5]; ring
  have hQ0 : constantCoeff ((1 - 4 * X) * (1 - 20 * X ^ 2) : ℚ⟦X⟧) ≠ 0 := by simp
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have := hA m
    rw [show m + 3 - 1 = m + 2 from rfl, show m + 3 - 2 = m + 1 from rfl, show m + 3 - 3 = m from rfl]
    simp only [Nat.add_zero] at this
    linear_combination this
  · unfold G
    rw [← hf, PowerSeries.eq_mul_inv_iff_mul_eq hQ0]
    linear_combination key
  · intro n hn
    have hs0 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hz : ((a (2 * m) : ℕ) : ℝ) = 16 * 16 ^ m + 9 * 20 ^ m := by exact_mod_cast (hcl m).1
      have h5 : (5 : ℝ) ^ (((-1 : ℝ) + ((2 * m : ℕ) : ℝ)) / 2) = 5 ^ m / Real.sqrt 5 := by
        rw [Real.sqrt_eq_rpow, show ((-1 : ℝ) + ((2 * m : ℕ) : ℝ)) / 2 = (m : ℝ) - 1 / 2 by push_cast; ring,
          Real.rpow_sub (by norm_num), Real.rpow_natCast]
      have h2 : (2 : ℝ) ^ ((-1 : ℤ) + ((2 * m : ℕ) : ℤ)) = 4 ^ m / 2 := by
        rw [zpow_add₀ (by norm_num), zpow_neg_one, zpow_natCast, pow_mul]
        norm_num
        ring
      have hpow : ((-1 : ℝ)) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
      have hk : (5 : ℝ) ^ m / Real.sqrt 5 * Real.sqrt 5 = 5 ^ m := div_mul_cancel₀ _ hs0
      have e20 : (20 : ℝ) ^ m = 4 ^ m * 5 ^ m := by rw [← mul_pow]; norm_num
      have e16 : (4 : ℝ) ^ (2 + 2 * m) = 16 * 16 ^ m := by rw [pow_add, pow_mul]; norm_num
      rw [hz, h5, h2, hpow, e20, e16]
      linear_combination (-9 * (4 : ℝ) ^ m) * hk
    · have hz : ((a (2 * m + 1) : ℕ) : ℝ) = 64 * 16 ^ m + 40 * 20 ^ m := by exact_mod_cast (hcl m).2.1
      have h5 : (5 : ℝ) ^ (((-1 : ℝ) + ((2 * m + 1 : ℕ) : ℝ)) / 2) = 5 ^ m := by
        rw [show ((-1 : ℝ) + ((2 * m + 1 : ℕ) : ℝ)) / 2 = (m : ℝ) by push_cast; ring, Real.rpow_natCast]
      have h2 : (2 : ℝ) ^ ((-1 : ℤ) + ((2 * m + 1 : ℕ) : ℤ)) = 4 ^ m := by
        rw [show (-1 : ℤ) + ((2 * m + 1 : ℕ) : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul]
        norm_num
      have hpow : ((-1 : ℝ)) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      have e20 : (20 : ℝ) ^ m = 4 ^ m * 5 ^ m := by rw [← mul_pow]; norm_num
      have e16 : (4 : ℝ) ^ (2 + (2 * m + 1)) = 64 * 16 ^ m := by
        rw [show 2 + (2 * m + 1) = 3 + 2 * m by ring, pow_add, pow_mul]; norm_num
      rw [hz, h5, h2, hpow, e20, e16]
      ring
