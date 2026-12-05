import OMAStatements.S_mo_234032
import Mathlib

namespace W256

noncomputable def W (c n : ℕ) (β : ℝ) : ℕ :=
  sInf {k : ℕ | ∀ A : Fin (2^n) → Fin c → Bool,
    (∀ i, β * (c : ℝ) < ((Finset.univ.filter (fun j => A i j = true)).card : ℝ)) →
    ∃ S : Finset (Fin c), S.card ≤ k ∧
      ∀ i, S.card < 2 * (S.filter (fun j => A i j = true)).card}

lemma ub_row (t G : ℕ) (hG : 0 < G) (a : Fin (t * G) → Bool) (μ q : ℝ) (hμ : 1 ≤ μ)
    (hz : ((Finset.univ.filter (fun j => a j = false)).card : ℝ) ≤ q * (t * G)) :
    ((Finset.univ.filter (fun s : Fin t → Fin G => ¬ (t < 2 *
      (Finset.univ.filter (fun k => a (finProdFinEquiv (k, s k)) = true)).card))).card : ℝ)
      * μ ^ t ≤ (G : ℝ) ^ t * Real.exp ((μ ^ 2 - 1) * q * t) := by
  classical
  set e := (finProdFinEquiv : Fin t × Fin G ≃ Fin (t * G))
  set ind : Fin t → Fin G → ℝ := fun k x => if a (e (k, x)) = true then 0 else 1 with hind
  set f : Fin t → Fin G → ℝ := fun k x => 1 + (μ ^ 2 - 1) * ind k x with hf
  have hl : 0 ≤ μ ^ 2 - 1 := by nlinarith
  have hfpos : ∀ k x, 0 ≤ f k x := by
    intro k x; simp only [hf, hind]; split_ifs <;> nlinarith
  -- step 1
  have step1 : ∀ s : Fin t → Fin G, ¬ (t < 2 *
      (Finset.univ.filter (fun k => a (e (k, s k)) = true)).card) →
      μ ^ t ≤ ∏ k, f k (s k) := by
    intro s hs
    have hprod : ∏ k, f k (s k) = (μ ^ 2) ^
        (Finset.univ.filter (fun k => ¬ a (e (k, s k)) = true)).card := by
      rw [← Finset.prod_const, Finset.prod_filter]
      refine Finset.prod_congr rfl (fun k _ => ?_)
      simp only [hf, hind]; split_ifs <;> ring
    rw [hprod, ← pow_mul]
    apply pow_le_pow_right₀ hμ
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin t)))
      (fun k => a (e (k, s k)) = true)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  -- step 2
  have step2 : ∑ s : Fin t → Fin G, ∏ k, f k (s k) = ∏ k, ∑ x, f k x := by
    rw [Finset.prod_univ_sum]; simp
  have step3 : ∀ k, ∑ x, f k x ≤ G * Real.exp ((μ ^ 2 - 1) * (∑ x, ind k x) / G) := by
    intro k
    have hGr : (0 : ℝ) < G := by exact_mod_cast hG
    have : ∑ x, f k x = G * (1 + (μ ^ 2 - 1) * (∑ x, ind k x) / G) := by
      simp only [hf, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
      field_simp
    rw [this]
    gcongr
    linarith [Real.add_one_le_exp ((μ ^ 2 - 1) * (∑ x, ind k x) / G)]
  have step4 : ∑ k, ∑ x, ind k x = ((Finset.univ.filter (fun j => a j = false)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum, ← Fintype.sum_prod_type']
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    simp only [hind]
    cases h : a (e p) <;> simp
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG
  calc _ = ∑ s ∈ Finset.univ.filter (fun s : Fin t → Fin G => ¬ (t < 2 *
        (Finset.univ.filter (fun k => a (e (k, s k)) = true)).card)), μ ^ t := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin t → Fin G => ¬ (t < 2 *
        (Finset.univ.filter (fun k => a (e (k, s k)) = true)).card)), ∏ k, f k (s k) := by
          apply Finset.sum_le_sum
          intro s hs
          exact step1 s (Finset.mem_filter.mp hs).2
    _ ≤ ∑ s : Fin t → Fin G, ∏ k, f k (s k) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro s _ _
          exact Finset.prod_nonneg (fun k _ => hfpos k (s k))
    _ = ∏ k, ∑ x, f k x := step2
    _ ≤ ∏ k : Fin t, (G * Real.exp ((μ ^ 2 - 1) * (∑ x, ind k x) / G)) := by
          apply Finset.prod_le_prod
          · intro k _; exact Finset.sum_nonneg (fun x _ => hfpos k x)
          · intro k _; exact step3 k
    _ = (G : ℝ) ^ t * Real.exp ((μ ^ 2 - 1) * (∑ k, ∑ x, ind k x) / G) := by
          rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, Finset.mul_sum, Finset.sum_div]
    _ ≤ (G : ℝ) ^ t * Real.exp ((μ ^ 2 - 1) * q * t) := by
          gcongr
          rw [step4, div_le_iff₀ hGr, mul_assoc, mul_assoc]
          apply mul_le_mul_of_nonneg_left _ hl
          linarith

lemma ub (n t G : ℕ) (hG : 0 < G) (β μ : ℝ) (hμ : 1 ≤ μ)
    (hcond : (2 : ℝ) ^ n * Real.exp ((μ ^ 2 - 1) * (1 - β) * t) < μ ^ t) :
    W (t * G) n β ≤ t := by
  classical
  unfold W
  apply Nat.sInf_le
  intro A hA
  set e := (finProdFinEquiv : Fin t × Fin G ≃ Fin (t * G))
  set Bad : Fin (2 ^ n) → Finset (Fin t → Fin G) := fun i =>
    Finset.univ.filter (fun s : Fin t → Fin G => ¬ (t < 2 *
      (Finset.univ.filter (fun k => A i (e (k, s k)) = true)).card)) with hBad
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG
  have hμt : 0 < μ ^ t := by positivity
  have hrow : ∀ i, ((Bad i).card : ℝ) * μ ^ t ≤ (G : ℝ) ^ t * Real.exp ((μ ^ 2 - 1) * (1 - β) * t) := by
    intro i
    apply ub_row t G hG (A i) μ (1 - β) hμ
    have h1 := hA i
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (t * G))))
      (fun j => A i j = true)
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    have h3 : (Finset.univ.filter (fun j => ¬ A i j = true)) =
        (Finset.univ.filter (fun j => A i j = false)) := by
      ext j; simp
    rw [h3] at h2
    have h4 : ((Finset.univ.filter (fun j => A i j = true)).card : ℝ) +
        ((Finset.univ.filter (fun j => A i j = false)).card : ℝ) = (t * G : ℕ) := by
      exact_mod_cast h2
    push_cast at h4 h1
    linarith
  have hsum : (∑ i, ((Bad i).card : ℝ)) < (G : ℝ) ^ t := by
    have : (∑ i, ((Bad i).card : ℝ)) * μ ^ t < (G : ℝ) ^ t * μ ^ t := by
      calc (∑ i, ((Bad i).card : ℝ)) * μ ^ t = ∑ i, ((Bad i).card : ℝ) * μ ^ t := by
            rw [Finset.sum_mul]
        _ ≤ ∑ i : Fin (2 ^ n), (G : ℝ) ^ t * Real.exp ((μ ^ 2 - 1) * (1 - β) * t) :=
            Finset.sum_le_sum (fun i _ => hrow i)
        _ = (G : ℝ) ^ t * ((2 : ℝ) ^ n * Real.exp ((μ ^ 2 - 1) * (1 - β) * t)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
        _ < (G : ℝ) ^ t * μ ^ t := by
            apply mul_lt_mul_of_pos_left hcond; positivity
    exact lt_of_mul_lt_mul_right this hμt.le
  have hcard : (Finset.univ.biUnion Bad).card < (Finset.univ : Finset (Fin t → Fin G)).card := by
    have h1 := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin (2 ^ n)))) (t := Bad)
    have h2 : ((∑ i, (Bad i).card : ℕ) : ℝ) < ((G ^ t : ℕ) : ℝ) := by
      push_cast; exact hsum
    have h3 : ∑ i, (Bad i).card < G ^ t := by exact_mod_cast h2
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hgood : ∀ i, t < 2 * (Finset.univ.filter (fun k => A i (e (k, s k)) = true)).card := by
    intro i
    by_contra hc
    apply hs
    rw [Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ _, by simp only [hBad, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hc⟩⟩
  have hinj : Function.Injective (fun k : Fin t => e (k, s k)) := by
    intro k k' h
    have := e.injective h
    exact (Prod.ext_iff.mp this).1
  refine ⟨Finset.univ.image (fun k : Fin t => e (k, s k)), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]; simp
  · intro i
    rw [Finset.filter_image, Finset.card_image_of_injective _ hinj,
      Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    exact hgood i

lemma count_prod (P B : ℕ) (hP : 1 ≤ P) (a0 : Fin 2) (j0 : Fin P) :
    (((Finset.univ.filter (fun p : Fin 2 × Fin P × Fin B => p.2.1 = j0 ∨ p.1 = a0)).card : ℕ) : ℝ)
      = ((P : ℝ) + 1) * B := by
  classical
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 2 × Fin P × Fin B)))
      (fun p => p.2.1 = j0 ∨ p.1 = a0)
  have h3 : (Finset.univ.filter (fun p : Fin 2 × Fin P × Fin B => ¬ (p.2.1 = j0 ∨ p.1 = a0))) =
      (Finset.univ.erase a0) ×ˢ ((Finset.univ.erase j0) ×ˢ (Finset.univ : Finset (Fin B))) := by
    ext p; simp [Finset.mem_product]; tauto
  rw [h3, Finset.card_product, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_erase_of_mem (Finset.mem_univ _)] at h2
  simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_prod] at h2
  have h4 : (((Finset.univ.filter (fun p : Fin 2 × Fin P × Fin B => p.2.1 = j0 ∨ p.1 = a0)).card : ℕ) : ℝ)
      + ((2 - 1 : ℕ) : ℝ) * (((P - 1 : ℕ) : ℝ) * B) = 2 * (P * B) := by exact_mod_cast h2
  rw [Nat.cast_sub hP] at h4
  norm_num at h4
  linarith

lemma lb (c n P B : ℕ) (hP : 1 ≤ P) (e : Fin c ≃ Fin 2 × Fin P × Fin B)
    (ρ : Fin (2 ^ n) → Fin 2 × Fin P) (hρ : Function.Surjective ρ) (β : ℝ) (hβ : 1 / 2 ≤ β)
    (hd : β * c < ((P : ℝ) + 1) * B) : P ≤ W c n β := by
  classical
  unfold W
  apply le_csInf
  · refine ⟨c, fun A hA => ⟨Finset.univ, by simp, fun i => ?_⟩⟩
    have h1 := hA i
    have hc0 : (0 : ℝ) ≤ c := by positivity
    have : (c : ℝ) < 2 * ((Finset.univ.filter (fun j => A i j = true)).card : ℝ) := by nlinarith
    rw [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast this
  · intro k hk
    set A : Fin (2 ^ n) → Fin c → Bool := fun i x =>
      decide ((e x).2.1 = (ρ i).2 ∨ (e x).1 = (ρ i).1) with hAdef
    have hcnt : ∀ i, ((Finset.univ.filter (fun j => A i j = true)).card : ℝ) = ((P : ℝ) + 1) * B := by
      intro i
      rw [← count_prod P B hP (ρ i).1 (ρ i).2]
      congr 1
      exact_mod_cast Finset.card_equiv e (fun x => by simp [hAdef])
    obtain ⟨S, hSk, hS⟩ := hk A (fun i => by rw [hcnt i]; exact hd)
    have himg : S.image (fun x => (e x).2.1) = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro j
      by_contra hj
      rw [Finset.mem_image] at hj
      push_neg at hj
      obtain ⟨i0, hi0⟩ := hρ (0, j)
      obtain ⟨i1, hi1⟩ := hρ (1, j)
      have e0 : S.filter (fun x => A i0 x = true) = S.filter (fun x => (e x).1 = 0) := by
        apply Finset.filter_congr
        intro x hx
        simp [hAdef, hi0, hj x hx]
      have e1 : S.filter (fun x => A i1 x = true) = S.filter (fun x => ¬ (e x).1 = 0) := by
        apply Finset.filter_congr
        intro x hx
        simp only [hAdef, hi1, hj x hx, false_or, decide_eq_true_eq]
        constructor
        · intro h; rw [h]; decide
        · intro h; exact Fin.eq_one_of_ne_zero _ h
      have h0 := hS i0
      have h1 := hS i1
      rw [e0] at h0
      rw [e1] at h1
      have := Finset.card_filter_add_card_filter_not (s := S) (fun x => (e x).1 = 0)
      omega
    have := Finset.card_image_le (s := S) (f := fun x => (e x).2.1)
    rw [himg, Finset.card_univ, Fintype.card_fin] at this
    omega

lemma triv (c n : ℕ) (β : ℝ) (hβ : 1 / 2 ≤ β) : W c n β ≤ c := by
  classical
  unfold W
  apply Nat.sInf_le
  refine fun A hA => ⟨Finset.univ, by simp, fun i => ?_⟩
  have h1 := hA i
  have hc0 : (0 : ℝ) ≤ c := by positivity
  have : (c : ℝ) < 2 * ((Finset.univ.filter (fun j => A i j = true)).card : ℝ) := by nlinarith
  rw [Finset.card_univ, Fintype.card_fin]
  exact_mod_cast this

lemma clause1_bound (n m : ℕ) (hn : 1 ≤ n) : W (2 ^ m) n (3 / 4) ≤ 16 * n := by
  have hlog : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlog2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  by_cases hm : Nat.log 2 n + 4 ≤ m
  · have heq : 2 ^ m = 2 ^ (Nat.log 2 n + 4) * 2 ^ (m - (Nat.log 2 n + 4)) := by
      rw [← pow_add]; congr 1; omega
    rw [heq]
    have h := ub n (2 ^ (Nat.log 2 n + 4)) (2 ^ (m - (Nat.log 2 n + 4))) (by positivity) (3 / 4)
      (Real.sqrt 2) (by rw [Real.one_le_sqrt]; norm_num) ?_
    · calc _ ≤ 2 ^ (Nat.log 2 n + 4) := h
        _ = 16 * 2 ^ Nat.log 2 n := by ring
        _ ≤ 16 * n := by omega
    · set s := 2 ^ (Nat.log 2 n + 1) with hs
      have hts : ((2 ^ (Nat.log 2 n + 4) : ℕ) : ℝ) = 8 * s := by
        rw [hs]; push_cast; ring
      rw [hts, Real.sq_sqrt (by norm_num)]
      have e1 : Real.exp ((2 - 1) * (1 - 3 / 4) * (8 * (s : ℝ))) = Real.exp 2 ^ s := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have e2 : Real.sqrt 2 ^ (2 ^ (Nat.log 2 n + 4)) = (16 : ℝ) ^ s := by
        rw [show 2 ^ (Nat.log 2 n + 4) = 8 * s by rw [hs]; ring, pow_mul]
        congr 1
        rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [e2, e1]
      have hns : (2 : ℝ) ^ n ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hlog2.le
      have he2 : Real.exp 2 < 8 := by
        have := Real.exp_one_lt_d9
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]; nlinarith [Real.exp_pos 1]
      have hs0 : s ≠ 0 := by positivity
      calc (2 : ℝ) ^ n * Real.exp 2 ^ s ≤ 2 ^ s * Real.exp 2 ^ s := by
            gcongr
        _ = (2 * Real.exp 2) ^ s := by rw [mul_pow]
        _ < 16 ^ s := by
            apply pow_lt_pow_left₀ (by linarith) (by positivity) hs0
  · push_neg at hm
    calc W (2 ^ m) n (3 / 4) ≤ 2 ^ m := triv _ _ _ (by norm_num)
      _ ≤ 2 ^ (Nat.log 2 n + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 8 * 2 ^ Nat.log 2 n := by ring
      _ ≤ 16 * n := by omega

lemma lb2 (n m : ℕ) (hn : 2 ≤ n) (hm : n ≤ m) (g : ℝ) (hg : (2 : ℝ) ^ n ≤ g) :
    2 ^ (n - 2) ≤ W (2 ^ m) n (1 / 2 + 1 / g) := by
  have hPB : 2 * (2 ^ (n - 2) * 2 ^ (m + 1 - n)) = 2 ^ m := by
    rw [← pow_add, ← pow_succ']; congr 1; omega
  have e : Fin (2 ^ m) ≃ Fin 2 × Fin (2 ^ (n - 2)) × Fin (2 ^ (m + 1 - n)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_prod]; exact hPB.symm)
  have ρ0 : Fin (2 ^ (n - 1)) ≃ Fin 2 × Fin (2 ^ (n - 2)) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_fin, Fintype.card_prod]
      rw [← pow_succ']; congr 1; omega)
  have hle : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  set f : Fin (2 ^ n) → Fin (2 ^ (n - 1)) := fun i => ⟨i.val % 2 ^ (n - 1), Nat.mod_lt _ (by positivity)⟩
  have hf : Function.Surjective f := by
    intro j
    refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hle⟩, ?_⟩
    ext; simp [f, Nat.mod_eq_of_lt j.isLt]
  have hρ : Function.Surjective (ρ0 ∘ f) := ρ0.surjective.comp hf
  have hg0 : 0 < g := lt_of_lt_of_le (by positivity) hg
  apply lb (2 ^ m) n (2 ^ (n - 2)) (2 ^ (m + 1 - n)) Nat.one_le_two_pow e (ρ0 ∘ f) hρ
  · have : 0 ≤ 1 / g := by positivity
    linarith
  · have h1 : ((2 : ℝ) ^ (n - 2)) * 2 ^ (m + 1 - n) * 2 = 2 ^ m := by
      have := congrArg (fun x : ℕ => (x : ℝ)) hPB
      push_cast at this; linarith
    have h2 : ((2 : ℝ) ^ (m + 1 - n)) * 2 ^ n = 2 * 2 ^ m := by
      rw [← pow_add, ← pow_succ']; congr 1; omega
    push_cast
    have hB : (0 : ℝ) < 2 ^ (m + 1 - n) := by positivity
    have hm0 : (0 : ℝ) < 2 ^ m := by positivity
    have key : (2 : ℝ) ^ m / g < 2 ^ (m + 1 - n) := by
      rw [div_lt_iff₀ hg0]
      nlinarith
    have : (1 / 2 + 1 / g) * (2 : ℝ) ^ m = 2 ^ m / 2 + 2 ^ m / g := by ring
    rw [this]
    nlinarith

lemma three_mul_le (k : ℕ) (hk : 4 ≤ k) : 3 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have : 3 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)
    rw [pow_succ]; omega

lemma ub4 (i m : ℕ) (hi : 3 ≤ i) (hm : 2 ^ (2 ^ i) ≤ m) :
    W (2 ^ m) (2 ^ (2 ^ i)) (1 / 2 + 1 / (i : ℝ)) ≤ 2 * (2 ^ (2 ^ i)) ^ 3 := by
  set n := 2 ^ (2 ^ i) with hn
  set T := 2 ^ (2 ^ i + 2 * i) with hT
  have hil : i < 2 ^ i := Nat.lt_two_pow_self
  have hk8 : 4 ≤ 2 ^ i := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hi)
  have h3k := three_mul_le (2 ^ i) hk8
  have hexp : 2 ^ i + 2 * i + 1 ≤ m := by omega
  have heq : 2 ^ m = 2 ^ (2 ^ i + 2 * i + 1) * 2 ^ (m - (2 ^ i + 2 * i + 1)) := by
    rw [← pow_add]; congr 1; omega
  have hipos : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  set x : ℝ := 1 / (i : ℝ) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hipos]; exact_mod_cast (show 1 ≤ i by omega)
  have hTx : (n : ℝ) ≤ T * x ^ 2 := by
    have h1 : (T : ℝ) = n * ((2 : ℝ) ^ i) ^ 2 := by
      rw [hT, hn]; push_cast; ring
    have h2 : (i : ℝ) ≤ (2 : ℝ) ^ i := by exact_mod_cast hil.le
    rw [h1, hx]
    have : (1 : ℝ) ≤ ((2 : ℝ) ^ i) ^ 2 * (1 / (i : ℝ)) ^ 2 := by
      rw [← mul_pow, ← div_eq_mul_one_div, one_le_sq_iff_one_le_abs, abs_of_pos (by positivity),
        one_le_div hipos]
      exact h2
    have hn0 : (0 : ℝ) ≤ n := by positivity
    nlinarith
  rw [heq]
  have h := ub n (2 ^ (2 ^ i + 2 * i + 1)) (2 ^ (m - (2 ^ i + 2 * i + 1))) (by positivity)
    (1 / 2 + x) (Real.sqrt (1 + x)) (by rw [Real.one_le_sqrt]; linarith) ?_
  · refine le_trans h ?_
    have : 2 ^ (2 ^ i + 2 * i + 1) = 2 * 2 ^ (2 ^ i) * 2 ^ (2 * i) := by
      rw [pow_succ, pow_add]; ring
    rw [this]
    have h2 : 2 ^ (2 * i) ≤ (2 ^ (2 ^ i)) ^ 2 := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 * 2 ^ 2 ^ i * 2 ^ (2 * i) ≤ 2 * 2 ^ 2 ^ i * (2 ^ (2 ^ i)) ^ 2 := by gcongr
      _ = 2 * (2 ^ 2 ^ i) ^ 3 := by ring
  · have hsq : Real.sqrt (1 + x) ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
    have htT : 2 ^ (2 ^ i + 2 * i + 1) = 2 * T := by rw [hT, pow_succ]; ring
    rw [hsq, htT, pow_mul, hsq]
    have hlog : x / (1 + x) ≤ Real.log (1 + x) := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 + x) by positivity)
      rw [one_div, Real.log_inv] at h1
      have : (1 + x)⁻¹ - 1 = - (x / (1 + x)) := by field_simp; ring
      linarith
    have hpow1 : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hpow2 : (1 + x) ^ T = Real.exp (T * Real.log (1 + x)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [hpow1, hpow2, ← Real.exp_add, Real.exp_lt_exp]
    push_cast
    have hl2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_two_pow
    have hT0 : (0 : ℝ) ≤ T := by positivity
    have hgap : (T : ℝ) * x ^ 2 ≤ T * (x / (1 + x)) - (1 + x - 1) * (1 - (1 / 2 + x)) * (2 * T) := by
      have : (x / (1 + x)) - (1 + x - 1) * (1 - (1 / 2 + x)) * 2 - x ^ 2 = x ^ 2 * x / (1 + x) := by
        field_simp; ring
      have hnn : 0 ≤ x ^ 2 * x / (1 + x) := by positivity
      nlinarith
    have := mul_le_mul_of_nonneg_left hlog hT0
    nlinarith

end W256

open OMA.S_mo_234032 in
theorem OMA.solution : type_of% @OMA.S_mo_234032.main := by
  have worst_eq : ∀ (n : ℕ) (α β : ℝ), worst n α β = W256.W (2 ^ ⌊(n : ℝ) ^ α⌋₊) n β :=
    fun _ _ _ => rfl
  have hfl : ∀ (n : ℕ) (α : ℝ), 1 ≤ α → n ≤ ⌊(n : ℝ) ^ α⌋₊ := by
    intro n α hα
    apply Nat.le_floor
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp only [Nat.cast_zero]; exact Real.rpow_nonneg le_rfl _
    · exact Real.self_le_rpow_of_one_le (by exact_mod_cast h) hα
  refine ⟨?_, ?_⟩
  · intro α hα
    refine ⟨1 / α, by positivity, 16, by norm_num, 1, fun n hn => ?_⟩
    beta_reduce
    rw [worst_eq, show α * (1 / α) = 1 by field_simp, Real.rpow_one]
    have := W256.clause1_bound n ⌊(n : ℝ) ^ α⌋₊ hn
    exact_mod_cast this
  intro α ζ hζ hζα
  have hα : 1 ≤ α := le_trans hζ hζα
  set g0 : ℝ → ℝ := fun x => (2 : ℝ) ^ ((max x 0) ^ ζ) with hg0
  have hg0n : ∀ n : ℕ, g0 n = (2 : ℝ) ^ ((n : ℝ) ^ ζ) := by
    intro n; simp only [hg0]; rw [max_eq_left (by positivity)]
  have adm0 : admissible g0 ζ := by
    refine ⟨?_, fun n => le_of_eq (hg0n n), 1, fun n hn => ?_⟩
    · intro x y hxy
      simp only [hg0]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact Real.rpow_le_rpow (le_max_right _ _) (max_le_max hxy le_rfl) (by linarith)
    · rw [hg0n]
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ζ := Real.one_le_rpow (by exact_mod_cast hn) (by linarith)
      calc (2 : ℝ) = 2 ^ (1 : ℝ) := by norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  have nb : ∀ γ : ℝ, ¬ boundedByPower (variableWorst α g0) (α * γ) := by
    rintro γ ⟨K, hK, N, hN⟩
    have hlow : ∀ n : ℕ, 2 ≤ n → (2 : ℝ) ^ (n - 2) ≤ (variableWorst α g0 n : ℝ) := by
      intro n hn
      have hg : (2 : ℝ) ^ n ≤ g0 n := by
        rw [hg0n, ← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        exact Real.self_le_rpow_of_one_le (by exact_mod_cast (show 1 ≤ n by omega)) hζ
      have := W256.lb2 n ⌊(n : ℝ) ^ α⌋₊ hn (hfl n α hα) (g0 n) hg
      unfold variableWorst
      rw [worst_eq]
      exact_mod_cast this
    have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (α * γ) (Real.log 2)
      (Real.log_pos (by norm_num))
    have ht2 := ht.comp tendsto_natCast_atTop_atTop
    have hev := (ht2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (4 * K) by positivity)))
    obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hev
    set n := max N N2 + 2 with hn
    have h1 := hN n (by omega)
    have h2 := hN2 n (by omega)
    have h3 := hlow n (by omega)
    simp only [Function.comp] at h2
    have hexp : Real.exp (-Real.log 2 * n) * (2 : ℝ) ^ n = 1 := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
      simp
    have h4 : (4 : ℝ) * 2 ^ (n - 2) = 2 ^ n := by
      rw [show n = (n - 2) + 2 by omega, pow_add]; simp; ring
    have hp0 : (0 : ℝ) ≤ (n : ℝ) ^ (α * γ) := by positivity
    have h5 : (n : ℝ) ^ (α * γ) * (4 * K) < 2 ^ n := by
      have hx : (n : ℝ) ^ (α * γ) * Real.exp (-Real.log 2 * n) * (4 * K) < 1 := by
        rw [lt_div_iff₀ (by positivity)] at h2; linarith
      have h2n : (0 : ℝ) < 2 ^ n := by positivity
      calc (n : ℝ) ^ (α * γ) * (4 * K)
          = (n : ℝ) ^ (α * γ) * Real.exp (-Real.log 2 * n) * (4 * K) * 2 ^ n := by
            rw [show (n : ℝ) ^ (α * γ) * Real.exp (-Real.log 2 * n) * (4 * K) * 2 ^ n
              = (n : ℝ) ^ (α * γ) * (4 * K) * (Real.exp (-Real.log 2 * n) * 2 ^ n) by ring, hexp,
              mul_one]
        _ < 1 * 2 ^ n := by gcongr
        _ = 2 ^ n := one_mul _
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨γ, -, h⟩; exact nb γ (h g0 adm0)
  · intro h; obtain ⟨γ, -, hb⟩ := h g0 adm0; exact nb γ hb
  · intro h
    set g1 : ℝ → ℝ := fun x => max 1 ((Nat.log 2 (Nat.log 2 ⌊x⌋₊) : ℕ) : ℝ) with hg1
    have adm1 : admissible g1 ζ := by
      refine ⟨?_, fun n => ?_, 16, fun n hn => ?_⟩
      · intro x y hxy
        simp only [hg1]
        apply max_le_max le_rfl
        exact_mod_cast Nat.log_mono_right (Nat.log_mono_right (Nat.floor_mono hxy))
      · simp only [hg1, Nat.floor_natCast]
        apply max_le
        · exact Real.one_le_rpow (by norm_num) (by positivity)
        · have a1 : Nat.log 2 (Nat.log 2 n) ≤ n :=
            le_trans (Nat.log_le_self _ _) (Nat.log_le_self _ _)
          have a2 : n < 2 ^ n := Nat.lt_two_pow_self
          have a3 : ((Nat.log 2 (Nat.log 2 n) : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
            exact_mod_cast (show Nat.log 2 (Nat.log 2 n) ≤ 2 ^ n by omega)
          refine le_trans a3 ?_
          rw [← Real.rpow_natCast]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          rcases Nat.eq_zero_or_pos n with h0 | h0
          · subst h0; simp only [Nat.cast_zero]; exact Real.rpow_nonneg le_rfl _
          · exact Real.self_le_rpow_of_one_le (by exact_mod_cast h0) hζ
      · simp only [hg1, Nat.floor_natCast]
        have b1 : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
        have b2 : 2 ≤ Nat.log 2 (Nat.log 2 n) := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
        exact le_trans (by exact_mod_cast b2) (le_max_right _ _)
    have tend1 : Filter.Tendsto g1 Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop]
      intro b
      filter_upwards [Filter.eventually_ge_atTop ((2 : ℝ) ^ (2 ^ ⌈b⌉₊))] with x hx
      have c1 : 2 ^ (2 ^ ⌈b⌉₊) ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
      have c2 : 2 ^ ⌈b⌉₊ ≤ Nat.log 2 ⌊x⌋₊ := Nat.le_log_of_pow_le (by norm_num) c1
      have c3 : ⌈b⌉₊ ≤ Nat.log 2 (Nat.log 2 ⌊x⌋₊) := Nat.le_log_of_pow_le (by norm_num) c2
      simp only [hg1]
      refine le_trans (Nat.le_ceil b) (le_trans ?_ (le_max_right _ _))
      exact_mod_cast c3
    have hd := h g1 adm1 tend1 (3 / α) (by positivity) 2 (by norm_num)
    obtain ⟨N, hN⟩ := hd
    set i := max N 3 with hi
    have hi1 : i < 2 ^ i := Nat.lt_two_pow_self
    have hi2 : 2 ^ i < 2 ^ (2 ^ i) := Nat.lt_two_pow_self
    have hgi : g1 ((2 ^ (2 ^ i) : ℕ) : ℝ) = (i : ℝ) := by
      simp only [hg1, Nat.floor_natCast, Nat.log_pow (by norm_num : 1 < 2)]
      exact max_eq_right (by exact_mod_cast (show 1 ≤ i by omega))
    have hc := hN (2 ^ (2 ^ i)) (by omega)
    unfold variableWorst at hc
    rw [hgi, worst_eq] at hc
    have hb := W256.ub4 i ⌊(((2 ^ (2 ^ i) : ℕ) : ℝ)) ^ α⌋₊ (by omega) (hfl _ α hα)
    have hb' : (W256.W (2 ^ ⌊(((2 ^ (2 ^ i) : ℕ) : ℝ)) ^ α⌋₊) (2 ^ (2 ^ i)) (1 / 2 + 1 / (i : ℝ)) : ℝ)
        ≤ 2 * (((2 ^ (2 ^ i) : ℕ) : ℝ)) ^ 3 := by exact_mod_cast hb
    rw [show α * (3 / α) = ((3 : ℕ) : ℝ) by field_simp; norm_num, Real.rpow_natCast] at hc
    linarith
