import OMAStatements.S_mo_131324

private lemma sum_powerset_neg_one {α : Type*} [DecidableEq α] (M : Finset α) :
    ∑ T ∈ M.powerset, (-1 : ℝ) ^ T.card = if M = ∅ then 1 else 0 := by
  induction M using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hcard : ∀ T ∈ s.powerset, (insert a T).card = T.card + 1 := fun T hT =>
          Finset.card_insert_of_notMem (fun h => ha (Finset.mem_powerset.mp hT h))
        have hsum : ∑ T ∈ s.powerset, (-1 : ℝ) ^ (insert a T).card =
            - ∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun T hT => ?_
          rw [hcard T hT, pow_succ, mul_neg_one]
        rw [hsum, add_neg_cancel, if_neg (Finset.insert_ne_empty a s)]
      · intro T₁ hT₁ T₂ hT₂ h
        have h1 : a ∉ T₁ := fun hmem => ha (Finset.mem_powerset.mp hT₁ hmem)
        have h2 : a ∉ T₂ := fun hmem => ha (Finset.mem_powerset.mp hT₂ hmem)
        have := congrArg (fun u => u.erase a) h
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · refine Finset.disjoint_left.mpr fun T hT₁ hT₂ => ?_
      rcases Finset.mem_image.mp hT₂ with ⟨U, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT₁ (Finset.mem_insert_self a U))

private lemma card_cover_eq {α : Type*} [Fintype α] [DecidableEq α] (N : ℕ) (S : Finset α) :
    ((Finset.univ.filter (fun X : Fin N → α => ∀ b ∈ S, ∃ i, X i = b)).card : ℝ) =
      ∑ j ∈ Finset.range (S.card + 1),
        (-1 : ℝ) ^ j * (S.card.choose j : ℝ) * ((Fintype.card α : ℝ) - j) ^ N := by
  have h1 : ((Finset.univ.filter (fun X : Fin N → α => ∀ b ∈ S, ∃ i, X i = b)).card : ℝ) =
      ∑ X : Fin N → α, ∑ T ∈ S.powerset, if ∀ i, X i ∉ T then (-1 : ℝ) ^ T.card else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun X _ => ?_
    let M : Finset α := S.filter (fun b => ∀ i, X i ≠ b)
    have hM : M.powerset = S.powerset.filter (fun T => ∀ i, X i ∉ T) := by
      ext T
      simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_iff, M]
      constructor
      · rintro h
        exact ⟨fun b hb => (h hb).1, fun i hb => (h hb).2 i rfl⟩
      · rintro ⟨hTS, hX⟩ b hb
        exact ⟨hTS hb, fun i hi => hX i (hi ▸ hb)⟩
    have hiff : (∀ b ∈ S, ∃ i, X i = b) ↔ M = ∅ := by
      simp only [M, Finset.filter_eq_empty_iff, not_forall, not_not]
    have hsum_ite : ((if ∀ b ∈ S, ∃ i, X i = b then 1 else 0 : ℕ) : ℝ) =
        if M = ∅ then 1 else 0 := by
      simp only [hiff]
      split_ifs <;> simp
    rw [← Finset.sum_filter, ← hM, sum_powerset_neg_one, ← hsum_ite]
  rw [h1, Finset.sum_comm]
  have h2 : ∑ T ∈ S.powerset, ∑ X : Fin N → α, (if ∀ i, X i ∉ T then (-1 : ℝ) ^ T.card else 0) =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ((Fintype.card α : ℝ) - T.card) ^ N := by
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_comm _ ((-1 : ℝ) ^ T.card)]
    congr 1
    have hcard : (Finset.univ.filter (fun X : Fin N → α => ∀ i, X i ∉ T)).card =
        (Fintype.card α - T.card) ^ N := by
      have hbij : (Finset.univ.filter (fun X : Fin N → α => ∀ i, X i ∉ T)).card =
          Fintype.card (Fin N → {a : α // a ∉ T}) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij
          (fun X hX i => ⟨X i, (Finset.mem_filter.mp hX).2 i⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun X₁ _ X₂ _ h => funext fun i => congrArg Subtype.val (congrFun h i))
          (fun Y _ => ⟨fun i => (Y i).1,
            by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact fun i => (Y i).2,
            funext fun i => Subtype.ext rfl⟩)
      rw [hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe]
    rw [hcard, Nat.cast_pow, Nat.cast_sub (Finset.card_le_univ T)]
  rw [h2]
  have h3 := Finset.sum_fiberwise_of_maps_to
    (s := S.powerset) (t := Finset.range (S.card + 1)) (g := Finset.card)
    (fun T hT => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hT))))
    (fun T => (-1 : ℝ) ^ T.card * ((Fintype.card α : ℝ) - T.card) ^ N)
  rw [← h3]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hfilt : S.powerset.filter (fun T => T.card = j) = S.powersetCard j := by
    ext T; simp [Finset.mem_powersetCard]
  rw [hfilt]
  calc ∑ T ∈ S.powersetCard j, (-1 : ℝ) ^ T.card * ((Fintype.card α : ℝ) - T.card) ^ N
      = ∑ _T ∈ S.powersetCard j, (-1 : ℝ) ^ j * ((Fintype.card α : ℝ) - j) ^ N := by
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [(Finset.mem_powersetCard.mp hT).2]
    _ = (S.card.choose j : ℝ) * ((-1 : ℝ) ^ j * ((Fintype.card α : ℝ) - j) ^ N) := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    _ = (-1 : ℝ) ^ j * (S.card.choose j : ℝ) * ((Fintype.card α : ℝ) - j) ^ N := by ring

private lemma prob_cover_eq (m N : ℕ) (hm : 0 < m) (S : Finset (Fin m)) :
    ((Finset.univ.filter (fun X : Fin N → Fin m => ∀ b ∈ S, ∃ i, X i = b)).card : ℝ) /
        (m : ℝ) ^ N =
      ∑ j ∈ Finset.range (S.card + 1),
        (-1 : ℝ) ^ j * (S.card.choose j : ℝ) * (1 - (j : ℝ) / m) ^ N := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hc : ((Finset.univ.filter (fun X : Fin N → Fin m => ∀ b ∈ S, ∃ i, X i = b)).card : ℝ) =
      ∑ j ∈ Finset.range (S.card + 1),
        (-1 : ℝ) ^ j * (S.card.choose j : ℝ) * ((m : ℝ) - j) ^ N := by
    have hcov := card_cover_eq N S
    rw [Fintype.card_fin] at hcov
    convert hcov
  rw [hc, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hdiv : ((m : ℝ) - j) ^ N / (m : ℝ) ^ N = (1 - (j : ℝ) / m) ^ N := by
    rw [← div_pow, sub_div, div_self hm0]
  rw [mul_div_assoc, hdiv]

private lemma cover_succ_count (m N : ℕ) (S : Finset (Fin m)) :
    (Finset.univ.filter (fun X : Fin (N + 1) → Fin m => ∀ b ∈ S, ∃ i, X i = b)).card +
        S.card * (Finset.univ.filter (fun X : Fin N → Fin m => ∀ b ∈ S, ∃ i, X i = b)).card =
      m * (Finset.univ.filter (fun X : Fin N → Fin m => ∀ b ∈ S, ∃ i, X i = b)).card +
        ∑ b ∈ S, (Finset.univ.filter
          (fun X : Fin N → Fin m => ∀ c ∈ S.erase b, ∃ i, X i = c)).card := by
  have hLHS : (Finset.univ.filter (fun X : Fin (N + 1) → Fin m => ∀ b ∈ S, ∃ i, X i = b)).card =
      ∑ X' : Fin N → Fin m, (Finset.univ.filter (fun y : Fin m =>
        ∀ b ∈ S, (∃ i, X' i = b) ∨ y = b)).card := by
    calc (Finset.univ.filter (fun X : Fin (N + 1) → Fin m => ∀ b ∈ S, ∃ i, X i = b)).card
        = (Finset.univ.sigma (fun X' : Fin N → Fin m =>
            Finset.univ.filter (fun y : Fin m => ∀ b ∈ S, (∃ i, X' i = b) ∨ y = b))).card := by
          refine Finset.card_bij
            (fun X _ => ⟨Fin.init X, X (Fin.last N)⟩)
            (fun X hX => by
              simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
              intro b hb
              rcases (Finset.mem_filter.mp hX).2 b hb with ⟨i, hi⟩
              cases i using Fin.lastCases with
              | last => right; exact hi
              | cast j => left; exact ⟨j, hi⟩)
            (fun X₁ _ X₂ _ h => by
              have hinit : Fin.init X₁ = Fin.init X₂ := congrArg Sigma.fst h
              have hlast : X₁ (Fin.last N) = X₂ (Fin.last N) :=
                eq_of_heq (Sigma.ext_iff.mp h).2
              funext i
              cases i using Fin.lastCases with
              | last => exact hlast
              | cast j => exact congrFun hinit j)
            (fun s hs => by
              refine ⟨Fin.snoc s.1 s.2, ?_, Sigma.ext (by dsimp; funext i; simp)
                (by dsimp; simp)⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              intro b hb
              rcases (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2 b hb with ⟨i, hi⟩ | rfl
              · exact ⟨i.castSucc, by simpa using hi⟩
              · exact ⟨Fin.last N, by simp⟩)
      _ = ∑ X' : Fin N → Fin m, (Finset.univ.filter (fun y : Fin m =>
            ∀ b ∈ S, (∃ i, X' i = b) ∨ y = b)).card := Finset.card_sigma _ _
  rw [hLHS]
  have hRHS_eq : ∀ X' : Fin N → Fin m,
      (Finset.univ.filter (fun y : Fin m => ∀ b ∈ S, (∃ i, X' i = b) ∨ y = b)).card +
          (if ∀ b ∈ S, ∃ i, X' i = b then S.card else 0) =
        (if ∀ b ∈ S, ∃ i, X' i = b then m else 0) +
          ∑ b ∈ S, (if ∀ c ∈ S.erase b, ∃ i, X' i = c then 1 else 0) := by
    intro X'
    let miss : Finset (Fin m) := S.filter (fun b => ∀ i, X' i ≠ b)
    have hmiss_sub : miss ⊆ S := Finset.filter_subset _ _
    by_cases hcov : ∀ b ∈ S, ∃ i, X' i = b
    · have hy : Finset.univ.filter (fun y : Fin m => ∀ b ∈ S, (∃ i, X' i = b) ∨ y = b) =
          Finset.univ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact fun b hb => Or.inl (hcov b hb)
      have hb : ∀ b ∈ S, ∀ c ∈ S.erase b, ∃ i, X' i = c := fun b _ c hc =>
        hcov c (Finset.erase_subset b S hc)
      rw [hy, Finset.card_univ, Fintype.card_fin, if_pos hcov, if_pos hcov]
      have hsum : ∑ b ∈ S, (if ∀ c ∈ S.erase b, ∃ i, X' i = c then 1 else 0) = S.card := by
        rw [Finset.sum_congr rfl (fun b hmem => if_pos (hb b hmem))]
        simp
      rw [hsum]
    · have hne : miss.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.filter_eq_empty_iff]
        simpa [not_forall] using hcov
      rw [if_neg hcov, if_neg hcov, add_zero, zero_add]
      rcases lt_trichotomy miss.card 1 with hm0 | hm1 | hm2
      · exfalso; exact hne.ne_empty (Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hm0))
      · rcases Finset.card_eq_one.mp hm1 with ⟨b₀, hb₀⟩
        have hb₀S : b₀ ∈ S := hmiss_sub (hb₀ ▸ Finset.mem_singleton_self b₀)
        have hb₀_miss : ∀ i, X' i ≠ b₀ :=
          (Finset.mem_filter.mp (hb₀ ▸ Finset.mem_singleton_self b₀)).2
        have hy : Finset.univ.filter (fun y : Fin m => ∀ b ∈ S, (∃ i, X' i = b) ∨ y = b) =
            {b₀} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hy
            rcases hy b₀ hb₀S with ⟨i, hi⟩ | rfl
            · exact absurd hi (hb₀_miss i)
            · rfl
          · intro hy b hb
            rw [hy]
            by_cases hbe : b = b₀
            · right; exact hbe.symm
            · left
              by_contra hno
              push Not at hno
              have hmem : b ∈ miss := Finset.mem_filter.mpr ⟨hb, hno⟩
              rw [hb₀, Finset.mem_singleton] at hmem
              exact hbe hmem
        rw [hy, Finset.card_singleton]
        have hsum : ∑ b ∈ S, (if ∀ c ∈ S.erase b, ∃ i, X' i = c then 1 else 0) = 1 := by
          rw [← Finset.add_sum_erase S _ hb₀S]
          have h1 : ∀ c ∈ S.erase b₀, ∃ i, X' i = c := by
            intro c hc
            by_contra hno
            push Not at hno
            have hmem : c ∈ miss := Finset.mem_filter.mpr ⟨Finset.erase_subset _ _ hc, hno⟩
            rw [hb₀, Finset.mem_singleton] at hmem
            exact (Finset.mem_erase.mp hc).1 hmem
          have h2 : ∑ b ∈ S.erase b₀,
              (if ∀ c ∈ S.erase b, ∃ i, X' i = c then 1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun b hb => if_neg ?_
            push Not
            exact ⟨b₀, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1.symm, hb₀S⟩, hb₀_miss⟩
          rw [if_pos h1, h2, add_zero]
        exact hsum.symm
      · have hy : Finset.univ.filter (fun y : Fin m => ∀ b ∈ S, (∃ i, X' i = b) ∨ y = b) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          obtain ⟨b₁, hb₁, b₂, hb₂, hne12⟩ := Finset.one_lt_card.mp hm2
          have h1 := Finset.mem_filter.mp hb₁
          have h2 := Finset.mem_filter.mp hb₂
          rcases hy b₁ h1.1 with ⟨i, hi⟩ | rfl
          · exact h1.2 i hi
          · rcases hy b₂ h2.1 with ⟨i, hi⟩ | hye
            · exact h2.2 i hi
            · exact hne12 hye
        have hsum : ∑ b ∈ S, (if ∀ c ∈ S.erase b, ∃ i, X' i = c then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun b _ => if_neg ?_
          push Not
          obtain ⟨b₁, hb₁, b₂, hb₂, hne12⟩ := Finset.one_lt_card.mp hm2
          by_cases hbb₁ : b₁ = b
          · refine ⟨b₂, Finset.mem_erase.mpr ⟨?_, (Finset.mem_filter.mp hb₂).1⟩,
              (Finset.mem_filter.mp hb₂).2⟩
            rintro rfl; exact hne12 hbb₁
          · exact ⟨b₁, Finset.mem_erase.mpr ⟨hbb₁, (Finset.mem_filter.mp hb₁).1⟩,
              (Finset.mem_filter.mp hb₁).2⟩
        rw [hy, Finset.card_empty, hsum]
  have hL : (∑ X' : Fin N → Fin m,
        (Finset.univ.filter (fun y : Fin m => ∀ b ∈ S, (∃ i, X' i = b) ∨ y = b)).card) +
      S.card * (Finset.univ.filter (fun x : Fin N → Fin m => ∀ b ∈ S, ∃ i, x i = b)).card =
      ∑ X' : Fin N → Fin m,
        ((Finset.univ.filter (fun y : Fin m => ∀ b ∈ S, (∃ i, X' i = b) ∨ y = b)).card +
          (if ∀ b ∈ S, ∃ i, X' i = b then S.card else 0)) := by
    rw [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X' _ => ?_
    split_ifs <;> simp
  have hR : m * (Finset.univ.filter (fun x : Fin N → Fin m => ∀ b ∈ S, ∃ i, x i = b)).card +
      ∑ b ∈ S, (Finset.univ.filter
        (fun x : Fin N → Fin m => ∀ c ∈ S.erase b, ∃ i, x i = c)).card =
      ∑ X' : Fin N → Fin m,
        ((if ∀ b ∈ S, ∃ i, X' i = b then m else 0) +
          ∑ b ∈ S, (if ∀ c ∈ S.erase b, ∃ i, X' i = c then 1 else 0)) := by
    simp only [Finset.card_filter, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X' _ => ?_
    split_ifs <;> simp
  rw [hL, hR]
  exact Finset.sum_congr rfl fun X' _ => hRHS_eq X'

private lemma bernoulli_pow_two_terms {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    a ^ (n + 1) + ((n : ℝ) + 1) * a ^ n * b ≤ (a + b) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : 0 ≤ a ^ n := pow_nonneg ha n
    have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
    calc a ^ (n + 1 + 1) + (((n + 1 : ℕ) : ℝ) + 1) * a ^ (n + 1) * b
        ≤ (a ^ (n + 1) + ((n : ℝ) + 1) * a ^ n * b) * (a + b) := by
          have hexp : (a ^ (n + 1) + ((n : ℝ) + 1) * a ^ n * b) * (a + b) -
              (a ^ (n + 1 + 1) + (((n + 1 : ℕ) : ℝ) + 1) * a ^ (n + 1) * b) =
              ((n : ℝ) + 1) * a ^ n * b ^ 2 := by push_cast; ring
          nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) hpow) hb2]
      _ ≤ (a + b) ^ (n + 1) * (a + b) :=
          mul_le_mul_of_nonneg_right ih (add_nonneg ha hb)
      _ = (a + b) ^ (n + 1 + 1) := by ring

private lemma prob_cover_le (m N : ℕ) (hm : 0 < m) (S : Finset (Fin m)) :
    ((Finset.univ.filter (fun X : Fin N → Fin m => ∀ b ∈ S, ∃ i, X i = b)).card : ℝ) /
        (m : ℝ) ^ N ≤
      (1 - (1 - 1 / (m : ℝ)) ^ N) ^ S.card := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  induction N generalizing S with
  | zero =>
    by_cases hS : S = ∅
    · subst hS; simp
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
      rcases hne with ⟨b, hb⟩
      have hemp : Finset.univ.filter (fun X : Fin 0 → Fin m => ∀ c ∈ S, ∃ i, X i = c) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro X hX
        rcases (Finset.mem_filter.mp hX).2 b hb with ⟨i, _⟩
        exact Fin.elim0 i
      rw [hemp, Finset.card_empty]
      simp [Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS)]
  | succ N ih =>
    by_cases hS : S = ∅
    · subst hS; simp [div_self (pow_ne_zero (N + 1) hm0)]
    have hk_pos : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    have hk_le : S.card ≤ m := by simpa using Finset.card_le_univ S
    have hcnt := congrArg (Nat.cast (R := ℝ)) (cover_succ_count m N S)
    push_cast at hcnt
    have hdiv : ((Finset.univ.filter
        (fun X : Fin (N + 1) → Fin m => ∀ b ∈ S, ∃ i, X i = b)).card : ℝ) / (m : ℝ) ^ (N + 1) =
        (1 - (S.card : ℝ) / m) *
          (((Finset.univ.filter (fun X : Fin N → Fin m => ∀ b ∈ S, ∃ i, X i = b)).card : ℝ) /
            (m : ℝ) ^ N) +
          (1 / (m : ℝ)) * ∑ b ∈ S,
            (((Finset.univ.filter
              (fun X : Fin N → Fin m => ∀ c ∈ S.erase b, ∃ i, X i = c)).card : ℝ) /
              (m : ℝ) ^ N) := by
      have hmN : (m : ℝ) ^ (N + 1) = (m : ℝ) * (m : ℝ) ^ N := by ring
      rw [hmN, ← Finset.sum_div]
      field_simp [hm0, pow_ne_zero N hm0]
      linarith
    rw [hdiv]
    set q : ℝ := 1 - (1 - 1 / (m : ℝ)) ^ N
    have hc1 : 0 ≤ 1 - (S.card : ℝ) / m := by
      rw [sub_nonneg, div_le_one hm_pos]
      exact_mod_cast hk_le
    have hIH_S := ih S
    have hIH_erase : ∑ b ∈ S,
        (((Finset.univ.filter
          (fun X : Fin N → Fin m => ∀ c ∈ S.erase b, ∃ i, X i = c)).card : ℝ) / (m : ℝ) ^ N) ≤
        (S.card : ℝ) * q ^ (S.card - 1) := by
      calc ∑ b ∈ S, (((Finset.univ.filter
            (fun X : Fin N → Fin m => ∀ c ∈ S.erase b, ∃ i, X i = c)).card : ℝ) / (m : ℝ) ^ N)
          ≤ ∑ b ∈ S, q ^ (S.erase b).card := Finset.sum_le_sum fun b _ => ih (S.erase b)
        _ = ∑ _b ∈ S, q ^ (S.card - 1) := by
            refine Finset.sum_congr rfl fun b hb => ?_
            rw [Finset.card_erase_of_mem hb]
        _ = (S.card : ℝ) * q ^ (S.card - 1) := by simp
    have hbound : (1 - (S.card : ℝ) / m) *
          (((Finset.univ.filter (fun X : Fin N → Fin m => ∀ b ∈ S, ∃ i, X i = b)).card : ℝ) /
            (m : ℝ) ^ N) +
        (1 / (m : ℝ)) * ∑ b ∈ S,
          (((Finset.univ.filter
            (fun X : Fin N → Fin m => ∀ c ∈ S.erase b, ∃ i, X i = c)).card : ℝ) / (m : ℝ) ^ N) ≤
        q ^ S.card + (S.card : ℝ) * q ^ (S.card - 1) * ((1 - q) / m) := by
      have hA := mul_le_mul_of_nonneg_left hIH_S hc1
      have hB := mul_le_mul_of_nonneg_left hIH_erase (by positivity : (0 : ℝ) ≤ 1 / m)
      have hqpow : q ^ S.card = q ^ (S.card - 1) * q := by
        conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ]
      calc (1 - (S.card : ℝ) / m) *
            (((Finset.univ.filter (fun X : Fin N → Fin m => ∀ b ∈ S, ∃ i, X i = b)).card : ℝ) /
              (m : ℝ) ^ N) +
          (1 / (m : ℝ)) * ∑ b ∈ S,
            (((Finset.univ.filter
              (fun X : Fin N → Fin m => ∀ c ∈ S.erase b, ∃ i, X i = c)).card : ℝ) / (m : ℝ) ^ N)
          ≤ (1 - (S.card : ℝ) / m) * q ^ S.card +
            (1 / (m : ℝ)) * ((S.card : ℝ) * q ^ (S.card - 1)) := add_le_add hA hB
        _ = q ^ S.card + (S.card : ℝ) * q ^ (S.card - 1) * ((1 - q) / m) := by
            rw [hqpow]; ring
    refine le_trans hbound ?_
    set r : ℝ := (1 - 1 / (m : ℝ)) ^ N
    have hr0 : 0 ≤ r := pow_nonneg (sub_nonneg.mpr (div_le_self zero_le_one (by exact_mod_cast hm))) _
    have hr1 : r ≤ 1 := pow_le_one₀ (sub_nonneg.mpr (div_le_self zero_le_one (by exact_mod_cast hm)))
      (sub_le_self 1 (by positivity))
    have hq_nonneg : 0 ≤ q := sub_nonneg.mpr hr1
    have h1q : 1 - q = r := by dsimp [q, r]; ring
    have hq_succ : 1 - (1 - 1 / (m : ℝ)) ^ (N + 1) = q + r / m := by
      dsimp [q, r]
      rw [pow_succ]
      ring
    rw [hq_succ, h1q]
    have hber := bernoulli_pow_two_terms hq_nonneg (div_nonneg hr0 hm_pos.le) (S.card - 1)
    rw [Nat.sub_add_cancel hk_pos] at hber
    have hcast : ((S.card - 1 : ℕ) : ℝ) + 1 = (S.card : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hk_pos
    rw [hcast] at hber
    linarith

private lemma prob_with_replacement_eq (m N k : ℕ) (hm : 0 < m) :
    ((Finset.univ.filter
        (fun p : (Fin N → Fin m) × (Fin k → Fin m) => ∀ j, ∃ i, p.1 i = p.2 j)).card : ℝ) /
        (m : ℝ) ^ (N + k) =
      ∑ r ∈ Finset.range (m + 1),
        (m.choose r : ℝ) *
          (∑ j ∈ Finset.range (r + 1),
            (-1 : ℝ) ^ j * (r.choose j : ℝ) * (((r : ℝ) - j) / m) ^ N) *
          ((r : ℝ) / m) ^ k := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hcnt : ((Finset.univ.filter
      (fun p : (Fin N → Fin m) × (Fin k → Fin m) => ∀ j, ∃ i, p.1 i = p.2 j)).card : ℝ) =
      ∑ X : Fin N → Fin m, ((Finset.image X Finset.univ).card : ℝ) ^ k := by
    have hcard_eq : (Finset.univ.filter
        (fun p : (Fin N → Fin m) × (Fin k → Fin m) => ∀ j, ∃ i, p.1 i = p.2 j)).card =
        ∑ X : Fin N → Fin m, (Finset.image X Finset.univ).card ^ k := by
      calc (Finset.univ.filter
            (fun p : (Fin N → Fin m) × (Fin k → Fin m) => ∀ j, ∃ i, p.1 i = p.2 j)).card
          = (Finset.univ.sigma (fun X : Fin N → Fin m =>
              Finset.univ.filter (fun q : Fin k → Fin m =>
                ∀ j, q j ∈ Finset.image X Finset.univ))).card := by
            refine Finset.card_bij
              (fun p _ => ⟨p.1, p.2⟩)
              (fun p hp => by
                simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
                intro j
                rcases (Finset.mem_filter.mp hp).2 j with ⟨i, hi⟩
                exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
              (fun p₁ _ p₂ _ h => by cases p₁; cases p₂; simp_all)
              (fun s hs => by
                refine ⟨(s.1, s.2), ?_, rfl⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                intro j
                have hj := (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2 j
                rcases Finset.mem_image.mp hj with ⟨i, _, hi⟩
                exact ⟨i, hi⟩)
        _ = ∑ X : Fin N → Fin m,
              (Finset.univ.filter (fun q : Fin k → Fin m =>
                ∀ j, q j ∈ Finset.image X Finset.univ)).card := Finset.card_sigma _ _
        _ = ∑ X : Fin N → Fin m, (Finset.image X Finset.univ).card ^ k := by
            refine Finset.sum_congr rfl fun X _ => ?_
            have hbij : (Finset.univ.filter (fun q : Fin k → Fin m =>
                ∀ j, q j ∈ Finset.image X Finset.univ)).card =
                Fintype.card (Fin k → {b : Fin m // b ∈ Finset.image X Finset.univ}) := by
              rw [← Finset.card_univ]
              refine Finset.card_bij
                (fun q hq j => ⟨q j, (Finset.mem_filter.mp hq).2 j⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun q₁ _ q₂ _ h => funext fun j => congrArg Subtype.val (congrFun h j))
                (fun r _ => ⟨fun j => (r j).1, by
                  have hmem : ∀ j, ∃ a, X a = (r j).1 := fun j => by
                    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (r j).2
                    exact ⟨a, ha⟩
                  simpa using hmem, funext fun j => Subtype.ext rfl⟩)
            rw [hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    rw [hcard_eq, Nat.cast_sum]
    refine Finset.sum_congr rfl fun X _ => by simp
  rw [hcnt]
  let P := (Finset.univ : Finset (Fin m)).powerset
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin N → Fin m))) (t := P)
    (g := fun X => Finset.image X Finset.univ)
    (fun X _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
    (fun X => ((Finset.image X Finset.univ).card : ℝ) ^ k)
  rw [← hfib]
  have hR : ∑ R ∈ P, ∑ X ∈ Finset.univ.filter (fun X : Fin N → Fin m =>
        Finset.image X Finset.univ = R), ((Finset.image X Finset.univ).card : ℝ) ^ k =
      ∑ R ∈ P, (∑ j ∈ Finset.range (R.card + 1),
        (-1 : ℝ) ^ j * (R.card.choose j : ℝ) * ((R.card : ℝ) - j) ^ N) * (R.card : ℝ) ^ k := by
    refine Finset.sum_congr rfl fun R _ => ?_
    have hterm : ∑ X ∈ Finset.univ.filter (fun X : Fin N → Fin m =>
        Finset.image X Finset.univ = R), ((Finset.image X Finset.univ).card : ℝ) ^ k =
        ((Finset.univ.filter (fun X : Fin N → Fin m =>
          Finset.image X Finset.univ = R)).card : ℝ) * (R.card : ℝ) ^ k := by
      rw [Finset.sum_congr rfl (fun X hX => by rw [(Finset.mem_filter.mp hX).2])]
      simp [nsmul_eq_mul]
    rw [hterm]
    congr 1
    have hcardR : (Finset.univ.filter (fun X : Fin N → Fin m =>
        Finset.image X Finset.univ = R)).card =
        (Finset.univ.filter (fun Y : Fin N → {b : Fin m // b ∈ R} =>
          ∀ b ∈ (Finset.univ : Finset {b : Fin m // b ∈ R}), ∃ i, Y i = b)).card := by
      refine Finset.card_bij
        (fun X hX i => ⟨X i, by
          have him : Finset.image X Finset.univ = R := (Finset.mem_filter.mp hX).2
          exact him ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
        (fun X hX => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro b _
          have him : Finset.image X Finset.univ = R := (Finset.mem_filter.mp hX).2
          have hb : b.1 ∈ Finset.image X Finset.univ := him.symm ▸ b.2
          rcases Finset.mem_image.mp hb with ⟨i, _, hi⟩
          exact ⟨i, Subtype.ext hi⟩)
        (fun X₁ _ X₂ _ h => funext fun i => congrArg Subtype.val (congrFun h i))
        (fun Y hY => by
          refine ⟨fun i => (Y i).1, ?_, funext fun i => Subtype.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          ext b
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩; exact (Y i).2
          · intro hb
            rcases (Finset.mem_filter.mp hY).2 ⟨b, hb⟩ (Finset.mem_univ _) with ⟨i, hi⟩
            exact ⟨i, congrArg Subtype.val hi⟩)
    rw [hcardR, card_cover_eq, Finset.card_univ, Fintype.card_coe]
  rw [hR]
  have hfib2 := Finset.sum_fiberwise_of_maps_to
    (s := P) (t := Finset.range (m + 1)) (g := Finset.card)
    (fun R hR => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (by simpa using Finset.card_le_card (Finset.mem_powerset.mp hR))))
    (fun R => (∑ j ∈ Finset.range (R.card + 1),
      (-1 : ℝ) ^ j * (R.card.choose j : ℝ) * ((R.card : ℝ) - j) ^ N) * (R.card : ℝ) ^ k)
  rw [← hfib2, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hfilt : P.filter (fun R => R.card = r) = (Finset.univ : Finset (Fin m)).powersetCard r := by
    ext R; simp [P, Finset.mem_powersetCard]
  rw [hfilt]
  have hsum : ∑ R ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
      (∑ j ∈ Finset.range (R.card + 1),
        (-1 : ℝ) ^ j * (R.card.choose j : ℝ) * ((R.card : ℝ) - j) ^ N) * (R.card : ℝ) ^ k =
      (m.choose r : ℝ) * (∑ j ∈ Finset.range (r + 1),
        (-1 : ℝ) ^ j * (r.choose j : ℝ) * ((r : ℝ) - j) ^ N) * (r : ℝ) ^ k := by
    have hc : ∀ R ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
        (∑ j ∈ Finset.range (R.card + 1),
          (-1 : ℝ) ^ j * (R.card.choose j : ℝ) * ((R.card : ℝ) - j) ^ N) * (R.card : ℝ) ^ k =
        (∑ j ∈ Finset.range (r + 1),
          (-1 : ℝ) ^ j * (r.choose j : ℝ) * ((r : ℝ) - j) ^ N) * (r : ℝ) ^ k := by
      intro R hR
      rw [(Finset.mem_powersetCard.mp hR).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  rw [hsum, pow_add]
  have hdivN : ∑ j ∈ Finset.range (r + 1),
      (-1 : ℝ) ^ j * (r.choose j : ℝ) * (((r : ℝ) - j) / m) ^ N =
      (∑ j ∈ Finset.range (r + 1),
        (-1 : ℝ) ^ j * (r.choose j : ℝ) * ((r : ℝ) - j) ^ N) / (m : ℝ) ^ N := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_pow, mul_div_assoc]
  rw [hdivN, div_pow]
  ring

private lemma deriv_N_pos {v : ℝ} (hv : 1 ≤ v) :
    0 < Real.log v - Real.log (1 + v) + 2 / (1 + v) := by
  have hv_pos : 0 < v := by linarith
  have hv1_pos : 0 < 1 + v := by linarith
  have hlog : Real.log (1 + v) - Real.log v < 1 / v := by
    rw [← Real.log_div hv1_pos.ne' hv_pos.ne']
    have hx : 1 + v ≠ v := by linarith
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hv1_pos hv_pos) (fun h => hx (div_eq_one_iff_eq hv_pos.ne' |>.mp h))
    have hsub : (1 + v) / v - 1 = 1 / v := by field_simp; ring
    linarith
  have hfrac : 1 / v ≤ 2 / (1 + v) := by
    rw [div_le_div_iff₀ hv_pos hv1_pos]
    linarith
  linarith

private lemma N_pos_of_gt_one {v : ℝ} (hv : 1 < v) :
    0 < v * Real.log v + (1 - v) * Real.log (1 + v) := by
  let N : ℝ → ℝ := fun u => u * Real.log u + (1 - u) * Real.log (1 + u)
  have hderiv : ∀ u ∈ Set.Ici (1 : ℝ),
      HasDerivAt N (Real.log u - Real.log (1 + u) + 2 / (1 + u)) u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
    have hu0 : u ≠ 0 := hu_pos.ne'
    have hu1 : 1 + u ≠ 0 := by linarith
    have hA : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log u + u * u⁻¹) u :=
      (hasDerivAt_id u).fun_mul (Real.hasDerivAt_log hu0)
    have hB : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 + x))
        ((-1) * Real.log (1 + u) + (1 - u) * ((1 + u)⁻¹ * 1)) u := by
      have hlin1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
      have hlin2 : HasDerivAt (fun x : ℝ => 1 + x) 1 u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id u)
      exact hlin1.fun_mul ((Real.hasDerivAt_log hu1).comp u hlin2)
    have hsum := hA.fun_add hB
    have heq : 1 * Real.log u + u * u⁻¹ + ((-1) * Real.log (1 + u) + (1 - u) * ((1 + u)⁻¹ * 1)) =
        Real.log u - Real.log (1 + u) + 2 / (1 + u) := by
      rw [mul_inv_cancel₀ hu0]
      field_simp [hu1]
      ring
    exact heq ▸ hsum
  have hmono : StrictMonoOn N (Set.Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
    · intro u hu
      exact (hderiv u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      rw [(hderiv u (Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hu)))).deriv]
      exact deriv_N_pos (le_of_lt (Set.mem_Ioi.mp hu))
  have hN1 : N 1 = 0 := by simp [N]
  exact hN1 ▸ hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt hv)) hv

private lemma g_min_log_two {t : ℝ} (ht : 0 < t) :
    -(Real.log 2) ^ 2 ≤ t * Real.log (1 - Real.exp (-t)) ∧
      (t * Real.log (1 - Real.exp (-t)) = -(Real.log 2) ^ 2 ↔ t = Real.log 2) := by
  let g : ℝ → ℝ := fun x => x * Real.log (1 - Real.exp (-x))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hg_val : g (Real.log 2) = -(Real.log 2) ^ 2 := by
    dsimp [g]
    rw [Real.exp_neg, Real.exp_log two_pos]
    have hhalf : (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
    rw [hhalf, Real.log_inv]
    ring
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g (Real.log (1 - Real.exp (-x)) + x * Real.exp (-x) / (1 - Real.exp (-x))) x := by
    intro x hx
    have hexp_lt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
    have hsub_pos : 0 < 1 - Real.exp (-x) := sub_pos.mpr hexp_lt
    have h1 : HasDerivAt (fun y : ℝ => 1 - Real.exp (-y)) (Real.exp (-x)) x := by
      have h0 := (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id x).fun_neg.exp)
      exact (by ring : 0 - Real.exp (-x) * -1 = Real.exp (-x)) ▸ h0
    have h2 : HasDerivAt (fun y : ℝ => Real.log (1 - Real.exp (-y)))
        (Real.exp (-x) / (1 - Real.exp (-x))) x :=
      h1.log hsub_pos.ne'
    have hg' := (hasDerivAt_id x).fun_mul h2
    exact (by ring : 1 * Real.log (1 - Real.exp (-x)) + x * (Real.exp (-x) / (1 - Real.exp (-x))) =
      Real.log (1 - Real.exp (-x)) + x * Real.exp (-x) / (1 - Real.exp (-x))) ▸ hg'
  have hformula : ∀ x : ℝ, 0 < x →
      let u := Real.exp x - 1
      0 < u ∧
      Real.log (1 - Real.exp (-x)) + x * Real.exp (-x) / (1 - Real.exp (-x)) =
        (u * Real.log u + (1 - u) * Real.log (1 + u)) / u := by
    intro x hx
    set u := Real.exp x - 1
    have hu : 0 < u := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
    have hu1 : 1 + u = Real.exp x := by ring
    have hx_eq : x = Real.log (1 + u) := by rw [hu1, Real.log_exp]
    have hexp_neg : Real.exp (-x) = 1 / (1 + u) := by rw [Real.exp_neg, hu1, one_div]
    have hsub : 1 - Real.exp (-x) = u / (1 + u) := by
      rw [hexp_neg]
      have hu1_pos : (0 : ℝ) < 1 + u := by linarith
      field_simp [hu1_pos.ne']
      ring
    refine ⟨hu, ?_⟩
    rw [hsub, hexp_neg, hx_eq, Real.log_div hu.ne' (by linarith)]
    have hu1_pos : (0 : ℝ) < 1 + u := by linarith
    field_simp [hu.ne', hu1_pos.ne']
    ring
  have hAnti : StrictAntiOn g (Set.Ioc 0 (Real.log 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (Real.log 2)) ?_ ?_
    · intro x hx
      exact (hderiv x hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rcases hformula x hx.1 with ⟨hu, heq⟩
      rw [(hderiv x hx.1).deriv, heq]
      have hu_lt : Real.exp x - 1 < 1 := by
        have : Real.exp x < 2 := by
          calc Real.exp x < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hx.2
            _ = 2 := Real.exp_log two_pos
        linarith
      have hinv : 1 < 1 / (Real.exp x - 1) := one_lt_one_div hu hu_lt
      have hN_neg : (Real.exp x - 1) * Real.log (Real.exp x - 1) +
          (1 - (Real.exp x - 1)) * Real.log (1 + (Real.exp x - 1)) < 0 := by
        set u := Real.exp x - 1
        have hN := N_pos_of_gt_one hinv
        have hid : u * Real.log u + (1 - u) * Real.log (1 + u) =
            -u * ((1 / u) * Real.log (1 / u) + (1 - 1 / u) * Real.log (1 + 1 / u)) := by
          have hu1_pos : (0 : ℝ) < 1 + u := by linarith
          rw [one_div, Real.log_inv]
          have h1u : 1 + u⁻¹ = (1 + u) / u := by field_simp [hu.ne']; ring
          rw [h1u, Real.log_div hu1_pos.ne' hu.ne']
          field_simp [hu.ne']
          ring
        rw [hid]
        nlinarith
      exact div_neg_of_neg_of_pos hN_neg hu
  have hMono : StrictMonoOn g (Set.Ici (Real.log 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (Real.log 2)) ?_ ?_
    · intro x hx
      exact (hderiv x (lt_of_lt_of_le hlog2 hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := lt_trans hlog2 hx
      rcases hformula x hx0 with ⟨hu, heq⟩
      rw [(hderiv x hx0).deriv, heq]
      have hu_gt : 1 < Real.exp x - 1 := by
        have : 2 < Real.exp x := by
          calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
            _ < Real.exp x := Real.exp_lt_exp.mpr hx
        linarith
      exact div_pos (N_pos_of_gt_one hu_gt) hu
  rcases lt_trichotomy t (Real.log 2) with hlt | rfl | hgt
  · have hstrict : g (Real.log 2) < g t :=
      hAnti ⟨ht, le_of_lt hlt⟩ ⟨hlog2, le_rfl⟩ hlt
    rw [hg_val] at hstrict
    exact ⟨le_of_lt hstrict, ⟨fun h => absurd h hstrict.ne', fun h => absurd h hlt.ne⟩⟩
  · have heq_val : Real.log 2 * Real.log (1 - Real.exp (-Real.log 2)) = -(Real.log 2) ^ 2 := by
      simpa [g] using hg_val
    rw [heq_val]
    exact ⟨le_rfl, ⟨fun _ => rfl, fun _ => rfl⟩⟩
  · have hstrict : g (Real.log 2) < g t :=
      hMono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt hgt)) hgt
    rw [hg_val] at hstrict
    exact ⟨le_of_lt hstrict, ⟨fun h => absurd h hstrict.ne', fun h => absurd h hgt.ne'⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_131324.main := by
  refine ⟨prob_cover_eq, prob_cover_le, prob_with_replacement_eq, ?_⟩
  intro c k hc hk
  have ht : 0 < c * k := mul_pos hc hk
  have hsub : 0 < 1 - Real.exp (-c * k) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hlhs : (1 / 2 : ℝ) ^ (Real.log 2 / c) = Real.exp ((1 / c) * (-(Real.log 2) ^ 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    congr 1
    have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [hhalf]
    ring
  have hrhs : (1 - Real.exp (-c * k)) ^ k =
      Real.exp ((1 / c) * ((c * k) * Real.log (1 - Real.exp (-(c * k))))) := by
    rw [Real.rpow_def_of_pos hsub]
    congr 1
    field_simp [hc.ne']
  rw [hlhs, hrhs]
  have hg := g_min_log_two ht
  refine ⟨Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hg.1 (by positivity)), ?_⟩
  rw [Real.exp_eq_exp, mul_right_inj' (one_div_ne_zero hc.ne'), hg.2, eq_div_iff hc.ne', mul_comm]
