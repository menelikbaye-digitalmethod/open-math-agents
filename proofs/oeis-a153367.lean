import OMAStatements.S_oeis_a153367
import Mathlib

open OMA.S_oeis_a153367 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a153367.main := by
  have hs0 : ∀ d : Fin 9, (∑ c' : Fin 9, (if ((d).val = (c').val + 1 ∨ (c').val = (d).val + 1) then (1 : ℤ) else 0) * ([1, 1, 1, 1, 1, 1, 1, 1, 1] : List ℤ).getD c'.val 0) = ([1, 2, 2, 2, 2, 2, 2, 2, 1] : List ℤ).getD d.val 0 := by
    decide +kernel
  have hs1 : ∀ d : Fin 9, (∑ c' : Fin 9, (if ((d).val = (c').val + 1 ∨ (c').val = (d).val + 1) then (1 : ℤ) else 0) * ([1, 2, 2, 2, 2, 2, 2, 2, 1] : List ℤ).getD c'.val 0) = ([2, 3, 4, 4, 4, 4, 4, 3, 2] : List ℤ).getD d.val 0 := by
    decide +kernel
  have hs2 : ∀ d : Fin 9, (∑ c' : Fin 9, (if ((d).val = (c').val + 1 ∨ (c').val = (d).val + 1) then (1 : ℤ) else 0) * ([2, 3, 4, 4, 4, 4, 4, 3, 2] : List ℤ).getD c'.val 0) = ([3, 6, 7, 8, 8, 8, 7, 6, 3] : List ℤ).getD d.val 0 := by
    decide +kernel
  have hs3 : ∀ d : Fin 9, (∑ c' : Fin 9, (if ((d).val = (c').val + 1 ∨ (c').val = (d).val + 1) then (1 : ℤ) else 0) * ([3, 6, 7, 8, 8, 8, 7, 6, 3] : List ℤ).getD c'.val 0) = ([6, 10, 14, 15, 16, 15, 14, 10, 6] : List ℤ).getD d.val 0 := by
    decide +kernel
  have hs4 : ∀ d : Fin 9, (∑ c' : Fin 9, (if ((d).val = (c').val + 1 ∨ (c').val = (d).val + 1) then (1 : ℤ) else 0) * ([6, 10, 14, 15, 16, 15, 14, 10, 6] : List ℤ).getD c'.val 0) = ([10, 20, 25, 30, 30, 30, 25, 20, 10] : List ℤ).getD d.val 0 := by
    decide +kernel
  have hbase : ∀ d : Fin 9, ([10, 20, 25, 30, 30, 30, 25, 20, 10] : List ℤ).getD d.val 0 - 5 * ([3, 6, 7, 8, 8, 8, 7, 6, 3] : List ℤ).getD d.val 0 + 5 * ([1, 2, 2, 2, 2, 2, 2, 2, 1] : List ℤ).getD d.val 0 = 0 := by
    decide +kernel
  have hsum0 : (∑ d : Fin 9, (if d.val % 2 = 1 then ([1, 1, 1, 1, 1, 1, 1, 1, 1] : List ℤ).getD d.val 0 else 0)) = 4 := by
    decide +kernel
  have hsum1 : (∑ d : Fin 9, (if d.val % 2 = 1 then ([2, 3, 4, 4, 4, 4, 4, 3, 2] : List ℤ).getD d.val 0 else 0)) = 14 := by
    decide +kernel
  have hsum2 : (∑ d : Fin 9, (if d.val % 2 = 1 then ([6, 10, 14, 15, 16, 15, 14, 10, 6] : List ℤ).getD d.val 0 else 0)) = 50 := by
    decide +kernel
  have Lcons : ∀ (n : ℕ) (b : Fin 9) (y : Fin (n + 1) → Fin 9),
      (∀ i : Fin (n + 1), (((Fin.cons b y : Fin (n + 2) → Fin 9) i.castSucc).val = ((Fin.cons b y : Fin (n + 2) → Fin 9) i.succ).val + 1 ∨ ((Fin.cons b y : Fin (n + 2) → Fin 9) i.succ).val = ((Fin.cons b y : Fin (n + 2) → Fin 9) i.castSucc).val + 1)) ↔
        ((b).val = (y 0).val + 1 ∨ (y 0).val = (b).val + 1) ∧ ∀ i : Fin n, ((y i.castSucc).val = (y i.succ).val + 1 ∨ (y i.succ).val = (y i.castSucc).val + 1) := by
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
  obtain ⟨c, hc⟩ : ∃ c : (n : ℕ) → Fin 9 → ℤ, c = fun n b =>
      ((Finset.univ.filter (fun x : Fin (n + 1) → Fin 9 =>
        (∀ i : Fin n, ((x i.castSucc).val = (x i.succ).val + 1 ∨ (x i.succ).val = (x i.castSucc).val + 1)) ∧ x 0 = b)).card : ℤ) :=
    ⟨_, rfl⟩
  have L2 : ∀ b : Fin 9, c 0 b = 1 := by
    intro b
    rw [hc]
    beta_reduce
    have : (Finset.univ.filter (fun x : Fin (0 + 1) → Fin 9 =>
        (∀ i : Fin 0, ((x i.castSucc).val = (x i.succ).val + 1 ∨ (x i.succ).val = (x i.castSucc).val + 1)) ∧ x 0 = b)) = {fun _ => b} := by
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
  have L3 : ∀ (n : ℕ) (b : Fin 9), c (n + 1) b =
      ∑ a' : Fin 9, (if ((b).val = (a').val + 1 ∨ (a').val = (b).val + 1) then 1 else 0) * c n a' := by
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
      have : (Finset.univ.filter (fun x : Fin (n + 1 + 1) → Fin 9 =>
          ((∀ i : Fin (n + 1), ((x i.castSucc).val = (x i.succ).val + 1 ∨ (x i.succ).val = (x i.castSucc).val + 1)) ∧ x 0 = b) ∧
            x (Fin.succ 0) = a')) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hg, h0⟩, h1⟩
        rw [← Fin.cons_self_tail x, h0] at hg
        have := (Lcons n b _).mp hg
        exact h (h1 ▸ this.1)
      rw [this]
      simp
  have L1 : ∀ k : ℕ, (a (k + 1) : ℤ) = ∑ b : Fin 9, (if b.val % 2 = 1 then c (2 * k) b else 0) := by
    intro k
    have e : a (k + 1) = (Finset.univ.filter fun p : Fin (2 * k + 1) → Fin 9 =>
        (∀ i j : Fin (2 * k + 1), j.val = i.val + 1 →
          (p i).val = (p j).val + 1 ∨ (p j).val = (p i).val + 1) ∧
        ∀ i : Fin (2 * k + 1), (i.val + (p i).val) % 2 = 1).card := rfl
    have e2 : (Finset.univ.filter fun p : Fin (2 * k + 1) → Fin 9 =>
        (∀ i j : Fin (2 * k + 1), j.val = i.val + 1 →
          (p i).val = (p j).val + 1 ∨ (p j).val = (p i).val + 1) ∧
        ∀ i : Fin (2 * k + 1), (i.val + (p i).val) % 2 = 1) =
        (Finset.univ.filter fun x : Fin (2 * k + 1) → Fin 9 =>
          (∀ i : Fin (2 * k), ((x i.castSucc).val = (x i.succ).val + 1 ∨ (x i.succ).val = (x i.castSucc).val + 1)) ∧ (x 0).val % 2 = 1) := by
      apply Finset.filter_congr
      intro x _
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun i => h1 i.castSucc i.succ (by simp), ?_⟩
        have := h2 0
        simpa using this
      · rintro ⟨h1, h2⟩
        have hadj : ∀ i j : Fin (2 * k + 1), j.val = i.val + 1 →
            (x i).val = (x j).val + 1 ∨ (x j).val = (x i).val + 1 := by
          intro i j hij
          have hi : i.val < 2 * k := by omega
          have := h1 ⟨i.val, hi⟩
          have e1 : (⟨i.val, hi⟩ : Fin (2 * k)).castSucc = i := Fin.ext rfl
          have e2 : (⟨i.val, hi⟩ : Fin (2 * k)).succ = j := Fin.ext (by simp [hij])
          rw [e1, e2] at this
          exact this
        refine ⟨hadj, ?_⟩
        have hpar : ∀ (m : ℕ) (hm : m < 2 * k + 1), (m + (x ⟨m, hm⟩).val) % 2 = 1 := by
          intro m
          induction m with
          | zero =>
            intro hm
            have : (⟨0, hm⟩ : Fin (2 * k + 1)) = 0 := Fin.ext rfl
            rw [this]
            omega
          | succ m ih =>
            intro hm
            have h3 := ih (by omega)
            have h4 := hadj ⟨m, by omega⟩ ⟨m + 1, hm⟩ rfl
            omega
        intro i
        exact hpar i.val i.isLt
    rw [e, e2, Finset.card_eq_sum_card_fiberwise (f := fun x => x 0) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)), hc]
    push_cast
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.filter_filter]
    split_ifs with hb
    · congr 2
      apply Finset.filter_congr
      intro x _
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, h3 ▸ hb⟩, h3⟩
    · have : (Finset.univ.filter fun x : Fin (2 * k + 1) → Fin 9 =>
          ((∀ i : Fin (2 * k), ((x i.castSucc).val = (x i.succ).val + 1 ∨ (x i.succ).val = (x i.castSucc).val + 1)) ∧ (x 0).val % 2 = 1) ∧ x 0 = b) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨⟨-, h2⟩, h3⟩
        exact hb (h3 ▸ h2)
      rw [this]
      simp
  have hT0 : ∀ d : Fin 9, c 0 d = ([1, 1, 1, 1, 1, 1, 1, 1, 1] : List ℤ).getD d.val 0 := by
    intro d
    rw [L2]
    revert d
    decide +kernel
  have hT1 : ∀ d : Fin 9, c 1 d = ([1, 2, 2, 2, 2, 2, 2, 2, 1] : List ℤ).getD d.val 0 := by
    intro d
    rw [show c 1 = c (0 + 1) from rfl, L3]
    simp only [hT0]
    exact hs0 d
  have hT2 : ∀ d : Fin 9, c 2 d = ([2, 3, 4, 4, 4, 4, 4, 3, 2] : List ℤ).getD d.val 0 := by
    intro d
    rw [show c 2 = c (1 + 1) from rfl, L3]
    simp only [hT1]
    exact hs1 d
  have hT3 : ∀ d : Fin 9, c 3 d = ([3, 6, 7, 8, 8, 8, 7, 6, 3] : List ℤ).getD d.val 0 := by
    intro d
    rw [show c 3 = c (2 + 1) from rfl, L3]
    simp only [hT2]
    exact hs2 d
  have hT4 : ∀ d : Fin 9, c 4 d = ([6, 10, 14, 15, 16, 15, 14, 10, 6] : List ℤ).getD d.val 0 := by
    intro d
    rw [show c 4 = c (3 + 1) from rfl, L3]
    simp only [hT3]
    exact hs3 d
  have hT5 : ∀ d : Fin 9, c 5 d = ([10, 20, 25, 30, 30, 30, 25, 20, 10] : List ℤ).getD d.val 0 := by
    intro d
    rw [show c 5 = c (4 + 1) from rfl, L3]
    simp only [hT4]
    exact hs4 d
  have hrec : ∀ (n : ℕ) (b : Fin 9), c (n + 5) b - 5 * c (n + 3) b + 5 * c (n + 1) b = 0 := by
    intro n
    induction n with
    | zero =>
      intro b
      simp only [Nat.zero_add, hT1, hT3, hT5]
      exact hbase b
    | succ n ih =>
      intro b
      show c (n + 5 + 1) b - 5 * c (n + 3 + 1) b + 5 * c (n + 1 + 1) b = 0
      rw [L3 (n + 5) b, L3 (n + 3) b, L3 (n + 1) b]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero (fun a' _ => ?_)
      have := ih a'
      generalize (if ((b).val = (a').val + 1 ∨ (a').val = (b).val + 1) then (1 : ℤ) else 0) = m
      linear_combination m * this
  have ha1 : (a 1 : ℤ) = 4 := by
    rw [show a 1 = a (0 + 1) from rfl, L1]
    simp only [Nat.mul_zero, hT0]
    exact hsum0
  have ha2 : (a 2 : ℤ) = 14 := by
    rw [show a 2 = a (1 + 1) from rfl, L1]
    simp only [Nat.mul_one, hT2]
    exact hsum1
  have ha3 : (a 3 : ℤ) = 50 := by
    rw [show a 3 = a (2 + 1) from rfl, L1]
    simp only [Nat.reduceMul, hT4]
    exact hsum2
  have hR3 : ∀ n : ℕ, (a (n + 3) : ℤ) = 5 * a (n + 2) - 5 * a (n + 1) := by
    intro n
    cases n with
    | zero => rw [ha1, ha2, ha3]; norm_num
    | succ k =>
      rw [show k + 1 + 3 = (k + 3) + 1 from rfl, show k + 1 + 2 = (k + 2) + 1 from rfl,
        show k + 1 + 1 = (k + 1) + 1 from rfl, L1, L1, L1,
        show 2 * (k + 3) = 2 * k + 1 + 5 by ring, show 2 * (k + 2) = 2 * k + 1 + 3 by ring,
        show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
      rw [← sub_eq_zero, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero (fun b _ => ?_)
      have := hrec (2 * k + 1) b
      split_ifs
      · linear_combination this
      · ring
  clear hs0 hs1 hs2 hs3 hs4 hbase hsum0 hsum1 hsum2 hT0 hT1 hT2 hT3 hT4 hT5 hrec L1 L2 L3 Lcons hc
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  obtain ⟨s, hsdef⟩ : ∃ s, Real.sqrt 5 = s := ⟨_, rfl⟩
  rw [hsdef] at hs hs0 ⊢
  have hg : ∀ n : ℕ, ((2 : ℝ) ^ n)⁻¹ * ((5 - s) ^ n * (-5 + 3 * s) +
      (5 + s) ^ n * (5 + 3 * s)) / (5 * s) =
      ((5 - s) / 2) ^ n * ((-5 + 3 * s) / (5 * s)) + ((5 + s) / 2) ^ n * ((5 + 3 * s) / (5 * s)) := by
    intro n
    rw [div_pow, div_pow]
    field_simp
  have hu : ((5 - s) / 2) ^ 2 = 5 * ((5 - s) / 2) - 5 := by linear_combination (1 / 4 : ℝ) * hs
  have hv : ((5 + s) / 2) ^ 2 = 5 * ((5 + s) / 2) - 5 := by linear_combination (1 / 4 : ℝ) * hs
  have hcl : ∀ n : ℕ,
      (a (n + 1) : ℝ) = ((5 - s) / 2) ^ (n + 1) * ((-5 + 3 * s) / (5 * s)) +
        ((5 + s) / 2) ^ (n + 1) * ((5 + 3 * s) / (5 * s)) ∧
      (a (n + 2) : ℝ) = ((5 - s) / 2) ^ (n + 2) * ((-5 + 3 * s) / (5 * s)) +
        ((5 + s) / 2) ^ (n + 2) * ((5 + 3 * s) / (5 * s)) := by
    intro n
    induction n with
    | zero =>
      have e1 : (a 1 : ℝ) = 4 := by exact_mod_cast ha1
      have e2 : (a 2 : ℝ) = 14 := by exact_mod_cast ha2
      constructor
      · rw [e1]
        field_simp
        ring
      · rw [e2]
        field_simp
        linear_combination (-3 / 2 * s) * hs
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h3 : (a (n + 3) : ℝ) = 5 * a (n + 2) - 5 * a (n + 1) := by exact_mod_cast hR3 n
      rw [show n + 1 + 2 = n + 3 from rfl, h3, ih.1, ih.2]
      linear_combination (-((5 - s) / 2) ^ (n + 1) * ((-5 + 3 * s) / (5 * s))) * hu +
        (-((5 + s) / 2) ^ (n + 1) * ((5 + 3 * s) / (5 * s))) * hv
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [hg]
    exact (hcl k).1
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    exact hR3 k
