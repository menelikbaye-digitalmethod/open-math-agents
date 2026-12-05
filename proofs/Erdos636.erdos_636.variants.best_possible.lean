import FormalConjectures.ErdosProblems.«636»

/-!
Random-graph construction by a weighted first-moment count over all edge labelings
`f : Sym2 (Fin n) → Bool`. For each vertex set `S` we use product weights
`∏ (1 + c σ(e))` over the non-diagonal pairs of `S` (σ = ±1 the edge label): with
`c = ±1/√n` and weight `exp (-2n)` they control the edge-count deviation of every `S`
(Chernoff via `log (1+y) ≥ y - 2y²`), and with `c = ±1` and weight `2^-(k choose 2)` on
`k`-sets (`k = 2 log₂ n + 6`) they exclude cliques and independent sets of size `k`.
Every such product sums to `2^|Sym2|` over labelings, so the total weight is below one
and some labeling makes every term smaller than 1. Distinct induced subgraphs inject into
the box (size, 2·edges - (size choose 2)) of size O(n^(5/2)).

Reused from the incumbent (credit @Genbox): the biased product weights and the
averaging over labelings, the lower bound for `log` via `one_sub_inv_le_log_of_pos`,
the edge count of an induced subgraph via `card_filter_edgeFinset_toFinset_subset`,
cliques via `exists_isNClique_cliqueNum` and `exists_subset_card_eq`, and the injection of
the family into a product of a range and an integer interval.
-/

open Finset SimpleGraph Real Filter

set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @Erdos636.erdos_636.variants.best_possible := by
  classical
  refine ⟨10, by norm_num, 40, ?_⟩
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  set L := Nat.log 2 n
  set k := 2 * L + 6 with hk'
  obtain ⟨ρ, hρr⟩ : ∃ ρ : ℝ, ρ = √(n:ℝ) := ⟨_, rfl⟩
  have hsq : ρ ^ 2 = n := by rw [hρr, sq_sqrt (by positivity)]
  have hρ : 2 ≤ ρ := by nlinarith only [hsq, hn', (by rw [hρr]; positivity : (0:ℝ) ≤ ρ)]
  obtain ⟨τ, hτd⟩ : ∃ τ : ℝ, τ = ρ⁻¹ := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτd]; positivity
  have hτ : τ ≤ 1/2 := by rw [one_div, hτd]; exact inv_anti₀ (by norm_num) hρ
  have hτρ : τ * ρ = 1 := by rw [hτd]; exact inv_mul_cancel₀ (by positivity)
  let P : Finset (Fin n) → Finset (Sym2 (Fin n)) := fun S => S.sym2.filter (¬·.IsDiag)
  have hP : ∀ S, #(P S) = (#S).choose 2 := fun S => by
    rw [← Sym2.card_image_offDiag, ← Sym2.filter_image_mk_not_isDiag, ← sym2_eq_image]
  let σ : (Sym2 (Fin n) → Bool) → Sym2 (Fin n) → ℝ := fun f e => if f e then 1 else -1
  let c : Bool → Bool → ℝ := fun h b => (if h then 1 else τ) * (if b then 1 else -1)
  let w : Finset (Fin n) → Bool → ℝ := fun S h =>
    if h then (if #S = k then ((2:ℝ) ^ k.choose 2)⁻¹ else 0) else (exp (2*n))⁻¹
  let F : (Sym2 (Fin n) → Bool) → ℝ := fun f => ∑ i : Finset (Fin n) × Bool × Bool,
    w i.1 i.2.1 * ∏ e ∈ P i.1, (1 + c i.2.1 i.2.2 * σ f e)
  have hfac : ∀ f h b e, 0 ≤ 1 + c h b * σ f e := by
    intro f h b e; simp only [c, σ]; split_ifs <;> linarith
  have hw : ∀ S h, 0 ≤ w S h := by intro S h; simp only [w]; split_ifs <;> positivity
  have key : ∀ (Q : Finset (Sym2 (Fin n))) (a : ℝ),
      ∑ f : Sym2 (Fin n) → Bool, ∏ e ∈ Q, (1 + a * σ f e) = 2 ^ Fintype.card (Sym2 (Fin n)) := by
    intro Q a
    calc _ = ∏ e, ∑ b : Bool, (if e ∈ Q then 1 + a * (if b then 1 else -1) else (1:ℝ)) := by
          rw [Fintype.prod_sum]; simp [prod_ite_mem, σ]
      _ = _ := by
        refine (prod_congr rfl fun i _ => (?_ : _ = (2:ℝ))).trans (by simp)
        simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]; split_ifs <;> ring
  have hnat : 8 * n.choose k ≤ 2 ^ k.choose 2 :=
    calc 8 * n.choose k ≤ 2 ^ 3 * (2 ^ (L + 1)) ^ k := Nat.mul_le_mul (le_refl 8)
          ((Nat.choose_le_pow n k).trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two n).le k))
      _ = 2 ^ ((L + 1) * k + 3) := by ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by
        rw [Nat.choose_two_right, Nat.le_div_iff_mul_le two_pos, show k - 1 = 2 * L + 5 by omega, hk']
        nlinarith)
  have he : (2:ℝ) ^ (n + 2) ≤ exp (2 * n) :=
    (pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ exp 1 by linarith [exp_one_gt_d9]) _).trans
      (by rw [← exp_nat_mul, mul_one]; exact exp_le_exp.2 (by push_cast; linarith))
  have hW : ∑ i : Finset (Fin n) × Bool × Bool, w i.1 i.2.1 < 1 := by
    have h1 : (n.choose k : ℝ) * ((2:ℝ) ^ k.choose 2)⁻¹ ≤ 1/8 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have := (by exact_mod_cast hnat : (8:ℝ) * n.choose k ≤ 2 ^ k.choose 2); linarith
    have h2 : (2:ℝ) ^ n * (exp (2 * n))⁻¹ ≤ 1/4 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]; rw [pow_add] at he; linarith
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, w]
    simp [sum_add_distrib, sum_ite]
    linarith
  obtain ⟨f, -, hf⟩ := exists_lt_of_sum_lt (s := univ) (f := F) (g := fun _ => (1:ℝ)) (by
    simp only [F]; rw [sum_comm]; simp only [← mul_sum, key, ← sum_mul]
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, mul_one]
    push_cast; exact mul_lt_of_lt_one_left (by positivity) hW)
  have hterm : ∀ S h b, w S h * ∏ e ∈ P S, (1 + c h b * σ f e) < 1 := fun S h b =>
    (single_le_sum (f := fun i : Finset (Fin n) × Bool × Bool =>
      w i.1 i.2.1 * ∏ e ∈ P i.1, (1 + c i.2.1 i.2.2 * σ f e))
      (fun i _ => mul_nonneg (hw _ _) (prod_nonneg fun e _ => hfac f _ _ e))
      (mem_univ (S, h, b))).trans_lt hf
  have hexp : ∀ y : ℝ, y ^ 2 = τ ^ 2 → -1/2 ≤ y → exp (y - 2 * τ ^ 2) ≤ 1 + y := by
    intro y hy hy'
    have h1 : 0 < 1 + y := by linarith
    rw [← hy, ← le_log_iff_exp_le h1]
    have := one_sub_inv_le_log_of_pos h1
    have : (1 + y)⁻¹ ≤ 1 - y + 2 * y ^ 2 := by
      rw [inv_le_iff_one_le_mul₀' h1]; nlinarith [mul_nonneg (sq_nonneg y) (by linarith : 0 ≤ 1 + 2 * y)]
    linarith
  have hdev : ∀ S b, c false b * ∑ e ∈ P S, σ f e < 4 * n := by
    intro S b
    have hm : (#(P S) : ℝ) ≤ n ^ 2 := by
      rw [hP]
      exact_mod_cast (Nat.choose_le_pow _ 2).trans (Nat.pow_le_pow_left ((card_le_univ S).trans (by simp)) 2)
    have hlow : exp (c false b * ∑ e ∈ P S, σ f e - 2 * τ ^ 2 * #(P S)) ≤ ∏ e ∈ P S, (1 + c false b * σ f e) := by
      rw [show c false b * ∑ e ∈ P S, σ f e - 2 * τ ^ 2 * #(P S) = ∑ e ∈ P S, (c false b * σ f e - 2 * τ ^ 2) by
        rw [sum_sub_distrib, mul_sum, sum_const, nsmul_eq_mul]; ring, Real.exp_sum]
      exact prod_le_prod (fun _ _ => (exp_pos _).le) fun e _ => by
        simp only [c, σ, Bool.false_eq_true, ite_false]; split_ifs <;> exact hexp _ (by ring) (by linarith)
    have := (mul_le_mul_of_nonneg_left hlow (hw S false)).trans_lt (hterm S false b)
    simp only [w, Bool.false_eq_true, ite_false] at this
    rw [inv_mul_lt_iff₀ (exp_pos _), mul_one, exp_lt_exp] at this
    have : τ ^ 2 * #(P S) ≤ n := by
      have : τ ^ 2 * n = 1 := by rw [← hsq, ← mul_pow, hτρ, one_pow]
      nlinarith [mul_le_mul_of_nonneg_left hm (sq_nonneg τ), congrArg (· * (n:ℝ)) this]
    linarith
  let G : SimpleGraph (Fin n) := fromEdgeSet {e | f e}
  have hcl : ∀ (H : SimpleGraph (Fin n)) (b : Bool), (∀ x y, H.Adj x y → σ f s(x, y) = c true b) →
      H.cliqueNum < k := by
    intro H b hH
    by_contra! hk
    obtain ⟨U, hU⟩ := H.exists_isNClique_cliqueNum
    obtain ⟨S, hSU, hS⟩ := exists_subset_card_eq (hU.card_eq ▸ hk)
    have := hterm S true b
    rw [prod_congr rfl (g := fun _ => 2)] at this
    · simp [w, hS, hP] at this
    · intro e he
      induction e using Sym2.ind with | h x y => ?_
      simp only [P, mem_filter, mk_mem_sym2_iff, Sym2.mk_isDiag_iff] at he
      rw [hH x y (hU.isClique (hSU he.1.1) (hSU he.1.2) he.2)]
      cases b <;> norm_num [c]
  have hk : (k:ℝ) ≤ 10 * log n := by
    have h1 : 1 ≤ log n := by rw [le_log_iff_exp_le (by positivity)]; linarith [exp_one_lt_d9]
    have h2 := log_le_log (by positivity) (show ((2 ^ L : ℕ) : ℝ) ≤ n by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega))
    push_cast at h2; rw [log_pow] at h2
    simp only [k]; push_cast; nlinarith [log_two_gt_d9]
  refine ⟨G, (Nat.cast_lt.2 (hcl G true ?_)).trans_le hk, ?_, ?_⟩
  · intro x y h; simp_all [G, σ, c]
  · rw [← cliqueNum_compl]
    refine (Nat.cast_lt.2 (hcl Gᶜ false ?_)).trans_le hk
    intro x y h; simp only [G, compl_adj, fromEdgeSet_adj, Set.mem_ofPred_eq] at h
    simp [σ, c, show f s(x, y) = false by simpa [h.1] using h.2]
  rintro ⟨𝒮, hpair, hsize⟩
  let D := ⌈4 * n * ρ⌉₊
  have hD : 4 * n * ρ ≤ D := Nat.le_ceil _
  have hD' : (D:ℝ) < 4 * n * ρ + 1 := Nat.ceil_lt_add_one (by positivity)
  let tag : Set (Fin n) → ℕ × ℤ := fun s =>
    (s.ncard, 2 * ((G.induce s).edgeSet.ncard : ℤ) - (s.ncard.choose 2 : ℕ))
  have hInto : ∀ s ∈ 𝒮, tag s ∈ ((range (n + 1) ×ˢ Icc (-(D:ℤ)) D : Finset (ℕ × ℤ)) : Set (ℕ × ℤ)) := by
    intro s _
    obtain ⟨S, rfl⟩ : ∃ S : Finset (Fin n), ↑S = s := ⟨s.toFinset, by simp⟩
    have hE : (G.induce (S : Set (Fin n))).edgeSet.ncard = #((P S).filter (f ·)) := by
      rw [← coe_edgeFinset, Set.ncard_coe_finset, ← card_filter_edgeFinset_toFinset_subset,
        filter_edgeFinset_toFinset_subset]
      congr 1; ext e
      simp only [mem_inter, mem_edgeFinset, mem_filter, G, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq, Sym2.mem_diagSet, P]
      tauto
    have hsg : ∑ e ∈ P S, σ f e = 2 * #((P S).filter (f ·)) - #(P S) := by
      have := card_filter_add_card_filter_not (s := P S) (fun e => f e = true)
      simp only [σ, sum_ite, sum_const, nsmul_eq_mul, mul_one, mul_neg]
      rw [← this]; push_cast; ring
    have h1 := hdev S true
    have h2 := hdev S false
    simp only [c, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg] at h1 h2
    have hS : ∑ e ∈ P S, σ f e = τ * (∑ e ∈ P S, σ f e) * ρ := by rw [mul_right_comm, hτρ, one_mul]
    have : |(2 * #((P S).filter (f ·)) - #(P S) : ℝ)| < 4 * n * ρ := by
      rw [← hsg, abs_lt, hS]
      constructor <;> nlinarith [mul_lt_mul_of_pos_right h1 (by positivity : (0:ℝ) < ρ),
        mul_lt_mul_of_pos_right h2 (by positivity : (0:ℝ) < ρ)]
    refine mem_coe.2 (mem_product.2 ⟨mem_range.2 ?_, mem_Icc.2 (abs_le.1 ?_)⟩)
    · simp only [tag, Set.ncard_coe_finset]
      exact Nat.lt_succ_of_le ((card_le_univ S).trans_eq (Fintype.card_fin n))
    · simp only [tag, Set.ncard_coe_finset, hE]
      rw [← hP]
      exact_mod_cast (this.trans_le hD).le
  have hInj : Set.InjOn tag 𝒮 := by
    intro s hs t ht he
    by_contra hne
    simp only [tag, Prod.mk.injEq] at he
    rcases hpair hs ht hne with h | h
    · exact h he.1
    · rw [he.1] at he; omega
  have hcard := Set.ncard_le_ncard_of_injOn tag hInto hInj (finite_toSet _)
  rw [Set.ncard_coe_finset, card_product, card_range, Int.card_Icc,
    show ((D:ℤ) + 1 - -(D:ℤ)).toNat = 2 * D + 1 by omega] at hcard
  have hcard' : (𝒮.ncard : ℝ) ≤ (n + 1) * (2 * D + 1) := by exact_mod_cast hcard
  rw [rpow_div_two_eq_sqrt _ (by positivity), ← hρr, show (5:ℝ) = (5:ℕ) by norm_num, rpow_natCast] at hsize
  have hb : 2 * (D:ℝ) + 1 ≤ 9 * n * ρ := by nlinarith only [hD', hρ, hn']
  nlinarith only [hsize, hcard', mul_le_mul (by linarith : (n:ℝ) + 1 ≤ 2 * n) hb (by positivity) (by positivity),
    show (n:ℝ) ^ 2 * ρ = ρ ^ 5 by rw [← hsq]; ring, pow_pos (by linarith : (0:ℝ) < ρ) 5]
