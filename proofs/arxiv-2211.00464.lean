import OMAStatements.S_arxiv_2211_00464

open Finset OMA.S_arxiv_2211_00464

namespace HypergraphWitness

variable {V : Type} [Fintype V] [DecidableEq V]

private abbrev Pairs (V : Type) [Fintype V] [DecidableEq V] :=
  ↥((univ : Finset V).powersetCard 2)

private def triple (i : Pairs V) : Finset (V ⊕ Pairs V) :=
  i.val.disjSum {i}

private lemma pair_size (i : Pairs V) : i.val.card = 2 :=
  (mem_powersetCard.mp i.property).2

private lemma uniform (i : Pairs V) : (triple i).card = 3 := by
  simp [triple, pair_size]

private lemma linear (i j : Pairs V) (h : i ≠ j) :
    (triple i ∩ triple j).card ≤ 1 := by
  have lt : (i.val ∩ j.val).card < i.val.card := by
    apply card_lt_card
    refine ssubset_of_subset_of_ne inter_subset_left ?_
    intro eq
    have sub : i.val ⊆ j.val := eq ▸ inter_subset_right
    have same := eq_of_subset_of_card_le sub (by simp [pair_size])
    exact h (Subtype.ext same)
  have eq : triple i ∩ triple j = (i.val ∩ j.val).disjSum (∅ : Finset (Pairs V)) := by
    ext (v | e) <;> simp [triple] <;> grind
  rw [eq, card_disjSum, card_empty, add_zero]
  rw [pair_size] at lt
  omega

private lemma freeCount (A : Finset V) :
    (univ.filter (fun i : Pairs V => ¬ i.val ⊆ A)).card =
      (Fintype.card V).choose 2 - A.card.choose 2 := by
  classical
  let B := univ.filter (fun i : Pairs V => i.val ⊆ A)
  have hB : B.image Subtype.val = A.powersetCard 2 := by
    ext p
    simp only [B, mem_image, mem_filter, mem_univ, true_and, mem_powersetCard]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, pair_size i⟩
    · rintro ⟨hp,hc⟩
      exact ⟨⟨p, mem_powersetCard.mpr ⟨subset_univ _,hc⟩⟩, hp,rfl⟩
  have cb : B.card = A.card.choose 2 := by
    rw [← card_image_of_injective B Subtype.val_injective, hB, card_powersetCard]
  have := card_filter_add_card_filter_not (s := (univ : Finset (Pairs V)))
    (p := fun i => i.val ⊆ A)
  change B.card + _ = _ at this
  rw [cb, card_univ, Fintype.card_coe, card_powersetCard, card_univ] at this
  omega

private lemma degree {n : ℕ} (v : Fin n ⊕ Pairs (Fin n)) :
    (univ.filter (fun i : Pairs (Fin n) => v ∈ triple i)).card ≤ n + 1 := by
  classical
  cases v with
  | inr e =>
    have he : (univ.filter (fun i : Pairs (Fin n) => Sum.inr e ∈ triple i)) = {e} := by
      ext i
      simp [triple, eq_comm]
    rw [he, card_singleton]
    omega
  | inl a =>
    let f := fun i : Pairs (Fin n) => i.val
    let T := (univ : Finset (Fin n)).powersetCard 2
    have eq : (univ.filter (fun i : Pairs (Fin n) => Sum.inl a ∈ triple i)).image f =
        T.filter (fun s => {a} ⊆ s) := by
      ext s
      simp [f, triple, T, Finset.mem_image, Subtype.exists, and_comm, and_left_comm,
        and_assoc]
    rw [← card_image_of_injective _ (show Function.Injective f from Subtype.val_injective), eq]
    dsimp [T]
    rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) (by simp)]
    simp <;> omega

private lemma formula {R : Type} [CommSemiring R] (z : R) :
    independence (triple (V := V)) z =
      ∑ A : Finset V, z ^ A.card *
        (1+z) ^ ((Fintype.card V).choose 2 - A.card.choose 2) := by
  classical
  unfold independence
  rw [← Finset.sumEquiv.toEquiv.symm.sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro A _
  let F := univ.filter (fun i : Pairs V => ¬ i.val ⊆ A)
  have allowed (J : Finset (Pairs V)) :
      (∀ i : Pairs V, ¬ triple i ⊆ A.disjSum J) ↔ J ⊆ F := by
    have single (i : Pairs V) : triple i ⊆ A.disjSum J ↔ i.val ⊆ A ∧ i ∈ J := by
      unfold triple
      rw [Finset.disjSum_subset, toLeft_disjSum, toRight_disjSum, singleton_subset_iff]
    simp_rw [single]
    constructor
    · intro h i hi
      exact mem_filter.mpr ⟨mem_univ _, fun hs => h i ⟨hs,hi⟩⟩
    · intro h i hi
      exact (mem_filter.mp (h hi.2)).2 hi.1
  change (∑ J : Finset (Pairs V), if ∀ i, ¬ triple i ⊆ A.disjSum J then
    z ^ (A.disjSum J).card else 0) = _
  simp_rw [allowed, card_disjSum, pow_add, ← mul_ite_zero, ← Finset.mul_sum]
  congr 1
  rw [← freeCount A, ← Finset.sum_filter]
  have hf : (univ.filter (fun J : Finset (Pairs V) => J ⊆ F)) = F.powerset := by
    ext; simp
  rw [hf]
  symm
  simpa [F] using Finset.prod_one_add (f := fun _ : Pairs V => z) F

private lemma exponent_bound {m a : ℕ} (ha : a ≤ 2*m+1) :
    m * (2*m+1-a) ≤ (2*m+1).choose 2 - a.choose 2 := by
  have step (i : ℕ) : i.choose 2 + i = (i+1).choose 2 := by
    rw [Nat.choose_succ_succ]; simp [add_comm]
  -- The two triangular numbers differ by half the product of the gap and the sum minus one.
  have twice (i : ℕ) : 2 * i.choose 2 + i = i*i := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [← step]
      nlinarith
  have hsub := Nat.sub_add_cancel ha
  have hprod : m * (2*m+1-a) + a.choose 2 ≤ (2*m+1).choose 2 := by
    nlinarith [twice a, twice (2*m+1), Nat.mul_sub_left_distrib m (2*m+1) a,
      Nat.zero_le (a*(2*m+1-a)), congrArg (a * ·) hsub, congrArg (m * ·) hsub]
  omega

private lemma expansion {n : ℕ} (a b : ℝ) :
    (∑ S : Finset (Fin n), a^S.card * b^(n-S.card)) = (a+b)^n := by
  simpa [Finset.card_compl] using
    (Fintype.prod_add (fun _ : Fin n => a) (fun _ : Fin n => b)).symm

private lemma negative (m : ℕ) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (small : (a + (1-a)^m)^(2*m+1) < 2*a^(2*m+1)) :
    independence (triple (V := Fin (2*m+1))) (-a) < 0 := by
  classical
  let n := 2*m+1
  let b := (1-a)^m
  let term (S : Finset (Fin n)) :=
    (-a)^S.card * (1-a)^(n.choose 2 - S.card.choose 2)
  let wt (S : Finset (Fin n)) := a^S.card * b^(n-S.card)
  have term_le (S : Finset (Fin n)) : term S ≤ wt S := by
    have hs : S.card ≤ n := by simpa using S.card_le_univ
    dsimp [term, wt, b]
    calc
      _ ≤ |(-a)^S.card * (1-a)^(n.choose 2 - S.card.choose 2)| := le_abs_self _
      _ = a^S.card * (1-a)^(n.choose 2 - S.card.choose 2) := by
        rw [abs_mul, abs_pow, abs_neg, abs_of_pos ha, abs_of_nonneg (by positivity)]
      _ ≤ _ := by
        rw [← pow_mul]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by linarith) (by linarith) (exponent_bound hs)) (by positivity)
  have hwt := expansion (n := n) a b
  change (∑ S, wt S) = _ at hwt
  have hrest := Finset.sum_le_sum (s := (univ : Finset (Finset (Fin n))).erase univ)
    (fun S _ => term_le S)
  have h1 := sum_erase_add (s := (univ : Finset (Finset (Fin n)))) term (mem_univ univ)
  have h2 := sum_erase_add (s := (univ : Finset (Finset (Fin n)))) wt (mem_univ univ)
  have fullterm : term univ = -(a^n) := by
    simp [term, n, pow_add, pow_mul]
  have fullwt : wt univ = a^n := by simp [wt]
  rw [fullterm] at h1
  rw [fullwt, hwt] at h2
  rw [formula]
  simp only [Fintype.card_fin, ← sub_eq_add_neg]
  change (∑ S, term S) < 0
  change (a+b)^n < 2*a^n at small
  linarith

private lemma scale (c : ℝ) (hc : 0 < c) :
    ∃ (m : ℕ) (a : ℝ), 0 < a ∧ a ≤ 1 ∧
      a^2 * ((2*m+1+1 : ℕ) : ℝ) ≤ c ∧
      (a + (1-a)^m)^(2*m+1) < 2*a^(2*m+1) := by
  obtain ⟨q, hq⟩ := exists_nat_gt (max (1000000 : ℝ) (4/c))
  let Q : ℝ := q
  have hQ : 1000000 < Q := (le_max_left _ _).trans_lt hq
  have hQc : 4 / c < Q := (le_max_right _ _).trans_lt hq
  have hpos : 0 < Q := by linarith
  have hone : 1 ≤ Q := by linarith
  have hn : Q ≠ 0 := ne_of_gt hpos
  let a := 1/Q^3
  let m := q^4
  let N := 2*m+1
  let b := (1-a)^m
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by
    dsimp [a]
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) (one_le_pow₀ hone) |>.trans (by norm_num)
  have hN : (N : ℝ) = 2*Q^4+1 := by simp [N,m,Q]
  have hNle : (N : ℝ) ≤ 3*Q^4 := by rw [hN]; linarith [one_le_pow₀ (n := 4) hone]
  have hsmall : a^2 * ((N+1 : ℕ) : ℝ) ≤ c := by
    calc
      _ ≤ 4/Q := by
        rw [Nat.cast_add_one, hN]
        dsimp [a]
        field_simp
        nlinarith [one_le_pow₀ (n := 5) hone,
          pow_le_pow_right₀ hone (show 4 ≤ 5 by decide)]
      _ ≤ c := by
        apply (div_le_iff₀ hpos).2
        linarith [(div_lt_iff₀ hc).mp hQc]
  have hdecay : b ≤ Real.exp (-Q) := by
    have hq4 : Q ≤ (m : ℝ) := by
      dsimp [m]
      push_cast
      change Q ≤ Q^4
      simpa using pow_le_pow_right₀ hone (show 1 ≤ 4 by decide)
    have hx := Real.one_sub_div_pow_le_exp_neg (n := m) (t := Q) hq4
    have hdiv : Q / (m : ℝ) = a := by
      dsimp [m, a]
      push_cast
      change Q / Q^4 = 1/Q^3
      field_simp
    simpa only [hdiv] using hx
  have hb : b ≤ 40320/Q^8 := by
    apply hdecay.trans
    rw [Real.exp_neg]
    have ht := Real.pow_div_factorial_le_exp Q hpos.le 8
    norm_num [Nat.factorial] at ht
    rw [inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    simpa [div_eq_mul_inv, mul_comm] using ht
  have hb0 : 0 ≤ b := pow_nonneg (by linarith) _
  have hhalf : (N : ℝ)*(b/a) ≤ 1/2 := by
    calc
      _ ≤ (3*Q^4) * ((40320/Q^8)/a) := by gcongr
      _ = 120960/Q := by dsimp [a]; field_simp; ring
      _ ≤ 1/2 := by rw [div_le_iff₀ hpos]; linarith
  have he : (1+b/a)^N < 2 := by
    calc
      _ ≤ (Real.exp (b/a))^N :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (b/a)]) _
      _ = Real.exp (N*(b/a)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (1/2) := Real.exp_le_exp.mpr hhalf
      _ < 2 := by
        have h := Real.exp_bound_div_one_sub_of_interval' (x := 1/2) (by norm_num) (by norm_num)
        norm_num at h
        exact h
  refine ⟨m,a,ha,ha1,hsmall,?_⟩
  change (a+b)^N < 2*a^N
  rw [show a+b = (1+b/a)*a by field_simp, mul_pow]
  exact mul_lt_mul_of_pos_right he (pow_pos ha _)

end HypergraphWitness

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2211_00464.main) := by
  intro claim
  obtain ⟨c, hc, h⟩ := claim 3 (by decide)
  obtain ⟨m, a, ha, ha1, hr, hs⟩ := HypergraphWitness.scale c hc
  let n := 2*m+1
  let E := HypergraphWitness.triple (V := Fin n)
  let f := fun x : ℝ => independence E x
  have hneg : f (-a) < 0 := HypergraphWitness.negative m a ha ha1 hs
  have hf0 : f 0 = 1 := by
    rw [show f 0 = independence (HypergraphWitness.triple (V := Fin n)) (0:ℝ) by rfl,
      HypergraphWitness.formula]
    simp only [add_zero, one_pow, mul_one]
    rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
    · simp
    · intro S _ hn
      exact zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hn))
    · simp
  have cont : Continuous f := by
    simp only [f, E, HypergraphWitness.formula]
    fun_prop
  obtain ⟨x, hx, hz⟩ := intermediate_value_Icc (by linarith : -a ≤ 0) cont.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f (-a)) (f 0) from ⟨hneg.le, hf0 ▸ zero_le_one⟩)
  have hnorm : ‖(x : ℂ)‖ ≤ a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hx.2]
    linarith [hx.1]
  have hbound : ‖(x : ℂ)‖ ^ (3-1) * ((n+1 : ℕ) : ℝ) ≤ c := by
    apply le_trans _ hr
    gcongr
  apply h _ _ E (n+1) (Nat.succ_pos _) HypergraphWitness.uniform
    HypergraphWitness.linear HypergraphWitness.degree (x:ℂ) hbound
  change independence (HypergraphWitness.triple (V := Fin n)) (x:ℂ) = 0
  change independence (HypergraphWitness.triple (V := Fin n)) x = 0 at hz
  rw [HypergraphWitness.formula] at hz ⊢
  exact_mod_cast hz
