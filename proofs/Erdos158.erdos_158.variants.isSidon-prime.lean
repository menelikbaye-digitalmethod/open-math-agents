import FormalConjectures.ErdosProblems.«158»

/-! Shorter proof of Erdős 158 for infinite Sidon sets via dyadic summation by parts. -/

namespace Erdos158Short

open Filter Real Finset
open scoped Classical

private lemma sidon_diff_inj {A : Set ℕ} (hA : IsSidon A) {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₂ : b₂ ∈ A)
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (heq : b₁ - a₁ = b₂ - a₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  rcases hA b₁ hb₁ b₂ hb₂ a₂ ha₂ a₁ ha₁ (by omega) with ⟨hb, ha⟩ | ⟨_, _⟩
  · exact ⟨ha.symm, hb⟩
  · omega

private lemma card_lt_pairs (S : Finset ℕ) :
    2 * ((S ×ˢ S).filter fun p => p.1 < p.2).card = S.card * (S.card - 1) := by
  let P := (S ×ˢ S).filter fun p => p.1 < p.2
  let Q := (S ×ˢ S).filter fun p => p.2 < p.1
  have hdisj : Disjoint P Q := Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
  have hunion : P ∪ Q = S.offDiag := by
    ext ⟨a, b⟩; simp only [P, Q, mem_union, mem_filter, mem_product, mem_offDiag]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb]
  have hPQ : P.card = Q.card := Finset.card_bij (fun p _ => (p.2, p.1))
    (fun p hp => by simp only [P, Q, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
    (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun q hq => ⟨(q.2, q.1), by simp only [P, Q, mem_filter, mem_product] at hq ⊢; exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩)
  have hcard : P.card + Q.card = S.offDiag.card := by rw [← card_union_of_disjoint hdisj, hunion]
  have hoff := Finset.offDiag_card S
  change 2 * P.card = S.card * (S.card - 1)
  rw [Nat.mul_sub_left_distrib, mul_one]; omega

private noncomputable def sc (A : Set ℕ) (n : ℕ) : ℕ := ((Icc 1 n).filter (· ∈ A)).card

private lemma sc_mul_pred {A : Set ℕ} (hA : IsSidon A) (n : ℕ) :
    sc A n * (sc A n - 1) ≤ 2 * n := by
  let S := (Icc 1 n).filter (· ∈ A)
  let P := (S ×ˢ S).filter fun p => p.1 < p.2
  have hP : P.card ≤ n := by
    have hle := Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.2 - p.1)
      (s := P) (t := Icc 1 n)
      (fun p hp => by simp only [mem_coe, P, S, mem_filter, mem_product, mem_Icc] at hp ⊢; omega)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        simp only [mem_coe, P, S, mem_filter, mem_product] at hp₁ hp₂
        have ⟨h1, h2⟩ := sidon_diff_inj hA hp₁.1.1.2 hp₁.1.2.2 hp₂.1.1.2 hp₂.1.2.2 hp₁.2 hp₂.2 heq
        exact Prod.ext h1 h2)
    simpa using hle
  have h2P : 2 * P.card = S.card * (S.card - 1) := card_lt_pairs S
  change S.card * (S.card - 1) ≤ 2 * n; omega

private lemma sc_le_two_sqrt {A : Set ℕ} (hA : IsSidon A) (n : ℕ) (hn : 1 ≤ n) :
    (sc A n : ℝ) ≤ 2 * √n := by
  have h1 := sc_mul_pred hA n
  have hsq : sc A n ^ 2 ≤ 4 * n := by
    rcases Nat.lt_or_ge (sc A n) 2 with h | h
    · nlinarith
    · have : sc A n ≤ 2 * (sc A n - 1) := by omega
      nlinarith
  have hsqR : (sc A n : ℝ) ^ 2 ≤ (2 * √n) ^ 2 := by
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg n)]; norm_num; exact_mod_cast hsq
  nlinarith [sqrt_nonneg n]

private lemma window_sq_sum {A : Set ℕ} (hA : IsSidon A) {r : ℕ} (hr : 1 ≤ r) :
    ∑ j ∈ Icc 1 (r ^ 2), (((Ioc j (j + r)).filter (· ∈ A)).card) ^ 2 ≤ 5 * r ^ 2 := by
  let W j := (Ioc j (j + r)).filter (· ∈ A)
  let P j := (W j ×ˢ W j).filter fun p => p.1 < p.2
  have hP : ∑ j ∈ Icc 1 (r ^ 2), (P j).card ≤ r ^ 2 := by
    rw [← card_sigma]
    have hle := Finset.card_le_card_of_injOn (fun x : Σ _ : ℕ, ℕ × ℕ => (x.2.2 - x.2.1, x.2.1 - x.1))
      (s := (Icc 1 (r ^ 2)).sigma P) (t := Icc 1 r ×ˢ Icc 1 r)
      (fun x hx => by
        simp only [mem_coe, mem_sigma, P, W, mem_filter, mem_product, mem_Ioc, mem_Icc] at hx ⊢
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
      (fun x₁ hx₁ x₂ hx₂ heq => by
        simp only [mem_coe, mem_sigma, P, W, mem_filter, mem_product, mem_Ioc] at hx₁ hx₂
        have ⟨ha, hb⟩ := sidon_diff_inj hA hx₁.2.1.1.2 hx₁.2.1.2.2 hx₂.2.1.1.2 hx₂.2.1.2.2
          hx₁.2.2 hx₂.2.2 (congrArg Prod.fst heq)
        have hj : x₁.1 = x₂.1 := by
          have hshift : x₁.2.1 - x₁.1 = x₂.2.1 - x₂.1 := congrArg Prod.snd heq; omega
        cases x₁; cases x₂; simp only at ha hb hj; subst hj; exact congrArg (Sigma.mk _) (Prod.ext ha hb))
    simpa [sq] using hle
  have hL : ∑ j ∈ Icc 1 (r ^ 2), (W j).card ≤ sc A (r ^ 2 + r) * r := by
    rw [← card_sigma]
    let S := (Icc 1 (r ^ 2 + r)).filter (· ∈ A)
    have hle := Finset.card_le_card_of_injOn (fun x : Σ _ : ℕ, ℕ => (x.2, x.2 - x.1))
      (s := (Icc 1 (r ^ 2)).sigma W) (t := S ×ˢ Icc 1 r)
      (fun x hx => by
        simp only [mem_coe, mem_sigma, W, S, mem_filter, mem_product, mem_Ioc, mem_Icc] at hx ⊢
        exact ⟨⟨⟨by omega, by omega⟩, hx.2.2⟩, ⟨by omega, by omega⟩⟩)
      (fun x₁ hx₁ x₂ hx₂ heq => by
        simp only [mem_coe, mem_sigma, W, mem_filter, mem_Ioc] at hx₁ hx₂
        have ha : x₁.2 = x₂.2 := congrArg Prod.fst heq
        have hj : x₁.1 = x₂.1 := by
          have hshift : x₁.2 - x₁.1 = x₂.2 - x₂.1 := congrArg Prod.snd heq; omega
        cases x₁; cases x₂; simp only at ha hj; subst hj; subst ha; rfl)
    simpa [sc, S] using hle
  have hcnt : sc A (r ^ 2 + r) ≤ 3 * r := by
    have h1 := sc_mul_pred hA (r ^ 2 + r)
    have hr2 : r ≤ r ^ 2 := Nat.le_self_pow (by decide) r
    by_contra hgt
    have : (3 * r + 1) * (3 * r) ≤ sc A (r ^ 2 + r) * (sc A (r ^ 2 + r) - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hsq : ∀ j, (W j).card ^ 2 = 2 * (P j).card + (W j).card := fun j => by
    have h1 := card_lt_pairs (W j); have h2 := Nat.le_mul_self (W j).card
    change 2 * (P j).card = (W j).card * ((W j).card - 1) at h1
    rw [sq]; rw [Nat.mul_sub_left_distrib, mul_one] at h1; omega
  change ∑ j ∈ Icc 1 (r ^ 2), (W j).card ^ 2 ≤ 5 * r ^ 2
  simp_rw [hsq, sum_add_distrib, ← mul_sum]
  have : ∑ j ∈ Icc 1 (r ^ 2), (W j).card ≤ 3 * r ^ 2 := by
    calc _ ≤ sc A (r ^ 2 + r) * r := hL
      _ ≤ (3 * r) * r := Nat.mul_le_mul_right r hcnt
      _ = 3 * r ^ 2 := by ring
  omega

private lemma dyadic_harm (s : ℕ) :
    ∑ j ∈ (Icc (2 ^ s) (2 ^ (2 * s)) : Finset ℕ), (1 / (j : ℝ)) ≤ s + 1 := by
  have h1 : Icc (2 ^ s) (2 ^ (2 * s)) = insert (2 ^ (2 * s)) (Ico (2 ^ s) (2 ^ (2 * s))) := by
    ext x; simp only [mem_Icc, mem_insert, mem_Ico]; have : 2 ^ s ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by decide) (by omega); omega
  rw [h1, sum_insert (by simp)]
  have hlast : (1 : ℝ) / (2 ^ (2 * s) : ℕ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_pow (2 * s) 2 (by decide)) (by positivity)
  have hbiU : Ico (2 ^ s) (2 ^ (2 * s)) = (Ico s (2 * s)).biUnion fun t => Ico (2 ^ t) (2 ^ (t + 1)) := by
    ext x; simp only [mem_Ico, mem_biUnion]
    constructor
    · intro ⟨hlo, hhi⟩
      have hx0 : x ≠ 0 := by have := Nat.one_le_pow s 2 (by decide); omega
      refine ⟨Nat.log 2 x, ⟨Nat.le_log_of_pow_le (by decide) hlo,
        (Nat.log_lt_iff_lt_pow (by decide) hx0).2 hhi⟩,
        Nat.pow_log_le_self 2 hx0,
        Nat.lt_pow_succ_log_self (by decide) x⟩
    · rintro ⟨t, ⟨ht1, ht2⟩, hx1, hx2⟩
      exact ⟨(Nat.pow_le_pow_right (by decide) ht1).trans hx1,
        hx2.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have hdisj : ((Ico s (2 * s)) : Set ℕ).PairwiseDisjoint fun t => Ico (2 ^ t) (2 ^ (t + 1)) := fun a _ b _ hab => by
    rw [Function.onFun, disjoint_left]; intro x ha hb; simp only [mem_Ico] at ha hb
    rcases lt_or_gt_of_ne hab with h | h
    · have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h; omega
    · have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) h; omega
  have hblk : ∀ t ∈ Ico s (2 * s), ∑ j ∈ (Ico (2 ^ t) (2 ^ (t + 1)) : Finset ℕ), (1 / (j : ℝ)) ≤ 1 := fun t _ => by
    calc ∑ j ∈ (Ico (2 ^ t) (2 ^ (t + 1)) : Finset ℕ), (1 / (j : ℝ))
        ≤ ∑ _j ∈ (Ico (2 ^ t) (2 ^ (t + 1)) : Finset ℕ), (1 / (2 ^ t : ℝ)) :=
          sum_le_sum fun j hj => one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (mem_Ico.1 hj).1)
      _ = 1 := by
          rw [sum_const, Nat.card_Ico, show 2 ^ (t + 1) - 2 ^ t = 2 ^ t by rw [pow_succ]; omega, nsmul_eq_mul]
          push_cast; field_simp
  rw [hbiU, sum_biUnion hdisj]
  have hsum : ∑ t ∈ Ico s (2 * s), ∑ j ∈ (Ico (2 ^ t) (2 ^ (t + 1)) : Finset ℕ), (1 / (j : ℝ)) ≤ s := by
    calc _ ≤ ∑ _t ∈ Ico s (2 * s), (1 : ℝ) := sum_le_sum hblk
      _ = s := by rw [sum_const, Nat.card_Ico, show 2 * s - s = s by omega, nsmul_eq_mul, mul_one]
  linarith

private lemma abel_Ico (f c : ℕ → ℝ) (a b : ℕ) (hab : a + 1 ≤ b) :
    ∑ t ∈ Ico a b, (f (t + 1) - f t) * c (t + 1) =
      f b * c b - f a * c (a + 1) + ∑ t ∈ Ico (a + 1) b, f t * (c t - c (t + 1)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have h1 : Ico a (a + 1) = {a} := by ext x; simp only [mem_Ico, mem_singleton]; omega
    rw [h1, sum_singleton, Ico_self, sum_empty]; ring
  | succ b hab ih =>
    have h1 : Ico a (b + 1) = insert b (Ico a b) := by ext x; simp only [mem_Ico, mem_insert]; omega
    have h2 : Ico (a + 1) (b + 1) = insert b (Ico (a + 1) b) := by ext x; simp only [mem_Ico, mem_insert]; omega
    rw [h1, sum_insert (by simp), ih, h2, sum_insert (by simp)]; ring

end Erdos158Short

theorem OMA.solution : type_of% @Erdos158.erdos_158.variants.isSidon' := by
  open Erdos158Short Filter Real Finset in
  intro A _ hA
  classical
  let B := Nat.succ '' A
  have hB : IsSidon B := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ he
    rcases hA a ha b hb c hc d hd (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg Nat.succ h1, congrArg Nat.succ h2⟩
    · exact Or.inr ⟨congrArg Nat.succ h1, congrArg Nat.succ h2⟩
  have hnc (n : ℕ) : (A ∩ Set.Iio n).ncard = sc B n := by
    have h1 : B ∩ Set.Icc 1 n = Nat.succ '' (A ∩ Set.Iio n) := by
      ext x; constructor
      · rintro ⟨⟨z, hz, rfl⟩, _, hz'⟩; exact ⟨z, ⟨hz, hz'⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩; exact ⟨⟨z, hz, rfl⟩, Nat.succ_pos _, hz'⟩
    rw [← Set.ncard_image_of_injective _ Nat.succ_injective, ← h1, sc, ← Set.ncard_coe_finset]
    congr 1; ext x; simp only [mem_coe, mem_filter, mem_Icc, Set.mem_inter_iff, Set.mem_Icc]; tauto
  refine lt_of_le_of_lt (b := ENNReal.ofReal 100) ?_ ENNReal.ofReal_lt_top
  apply Filter.liminf_le_of_frequently_le'
  rw [Filter.frequently_atTop]
  intro N₀; by_contra hno; push Not at hno
  have hgt : ∀ n ≥ max N₀ 2, 100 * √n / √(log n) < (sc B n : ℝ) := fun n hn => by
    have hlt := hno n (le_trans (le_max_left _ _) hn)
    have hltR : (100 : ℝ) < (A ∩ Set.Iio n).ncard * (n : ℝ) ^ (-1 / 2 : ℝ) * log n ^ (1 / 2 : ℝ) := by
      by_contra hle; push Not at hle; exact hlt.not_ge (ENNReal.ofReal_le_ofReal hle)
    rw [hnc, show (-1 / 2 : ℝ) = -(1 / 2) by ring, rpow_neg (Nat.cast_nonneg n),
      ← sqrt_eq_rpow, ← sqrt_eq_rpow] at hltR
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hlog : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
    have hsn : 0 < √n := sqrt_pos.2 (Nat.cast_pos.2 (by omega))
    have hsl : 0 < √(log n) := sqrt_pos.2 hlog
    rw [div_lt_iff₀ hsl]
    have hm := mul_lt_mul_of_pos_right hltR hsn
    have heq : (sc B n : ℝ) * (√n)⁻¹ * √(log n) * √n = (sc B n : ℝ) * √(log n) := by field_simp
    linarith
  let s : ℕ := max N₀ 6
  have hs6 : 6 ≤ s := le_max_right _ _
  let r : ℕ := 2 ^ s
  have hr_ge : max N₀ 2 ≤ r := by
    have h1 : s < 2 ^ s := Nat.lt_two_pow_self
    have : N₀ ≤ s := le_max_left _ _
    omega
  have hr1 : 1 ≤ r := by omega
  have hr2_eq : r ^ 2 = 2 ^ (2 * s) := by dsimp [r]; rw [← pow_mul, mul_comm]
  have h2r_eq : 2 * r = 2 ^ (s + 1) := by dsimp [r]; rw [pow_succ']
  let W j := (Ioc j (j + r)).filter (· ∈ B)
  have hswap : (r : ℝ) * ∑ a ∈ (Ioc (2 * r) (r ^ 2)).filter (· ∈ B), (1 / √a) ≤
      ∑ j ∈ Icc r (r ^ 2), ((W j).card : ℝ) / √j := by
    have h1 : ∑ j ∈ Icc r (r ^ 2), ((W j).card : ℝ) / √j =
        ∑ j ∈ Icc r (r ^ 2), ∑ a ∈ W j, (1 / √j) := sum_congr rfl fun j _ => by simp [div_eq_mul_inv]
    rw [h1]
    have h2 : ∑ j ∈ Icc r (r ^ 2), ∑ a ∈ (Ioc (2 * r) (r ^ 2)).filter (· ∈ B), (if a ∈ W j then 1 / √j else 0) ≤
        ∑ j ∈ Icc r (r ^ 2), ∑ a ∈ W j, (1 / √j) := sum_le_sum fun j _ => by
      rw [← sum_filter]; exact sum_le_sum_of_subset_of_nonneg (fun a ha => (mem_filter.1 ha).2) (fun _ _ _ => by positivity)
    rw [sum_comm] at h2; refine le_trans ?_ h2; rw [mul_sum]
    refine sum_le_sum fun a ha => ?_
    simp only [mem_filter, mem_Ioc] at ha
    have hsub : Ico (a - r) a ⊆ (Icc r (r ^ 2)).filter fun j => a ∈ W j := fun j hj => by
      simp only [mem_Ico] at hj; simp only [mem_filter, mem_Icc, W, mem_Ioc]; exact ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, ha.2⟩⟩
    calc (r : ℝ) * (1 / √a)
        = ∑ _j ∈ Ico (a - r) a, (1 / √a) := by rw [sum_const, Nat.card_Ico, show a - (a - r) = r by omega, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Ico (a - r) a, (1 / √j) := sum_le_sum fun j hj =>
          one_div_le_one_div_of_le (sqrt_pos.2 (Nat.cast_pos.2 (by simp only [mem_Ico] at hj; omega)))
            (sqrt_le_sqrt (by exact_mod_cast (mem_Ico.1 hj).2.le))
      _ ≤ ∑ j ∈ (Icc r (r ^ 2)).filter fun j => a ∈ W j, (1 / √j) := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = _ := by rw [sum_filter]
  let c (t : ℕ) : ℝ := 1 / √((2 ^ t : ℕ) : ℝ)
  have hc_step (t : ℕ) : c (t + 1) = c t / √2 := by
    dsimp [c]; push_cast; rw [pow_succ, sqrt_mul (by positivity)]; field_simp
  have hdyad : ∑ t ∈ Ico (s + 1) (2 * s), ((sc B (2 ^ (t + 1)) : ℝ) - sc B (2 ^ t)) * c (t + 1) ≤
      ∑ a ∈ (Ioc (2 * r) (r ^ 2)).filter (· ∈ B), (1 / √a) := by
    have hbiU : (Ioc (2 * r) (r ^ 2)).filter (· ∈ B) =
        (Ico (s + 1) (2 * s)).biUnion fun t => (Ioc (2 ^ t) (2 ^ (t + 1))).filter (· ∈ B) := by
      ext a; simp only [mem_filter, mem_Ioc, mem_biUnion, mem_Ico, h2r_eq, hr2_eq]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, haB⟩
        have hpos : 0 < a - 1 := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ s + 1 by omega); omega
        refine ⟨Nat.log 2 (a - 1), ⟨Nat.le_log_of_pow_le (by decide) (by omega),
          (Nat.log_lt_iff_lt_pow (by decide) (by omega)).2 (by omega)⟩,
          ⟨by have := Nat.pow_log_le_self 2 (by omega : a - 1 ≠ 0); omega,
           by have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (a - 1); omega⟩, haB⟩
      · rintro ⟨t, ⟨ht1, ht2⟩, ⟨ha1, ha2⟩, haB⟩
        exact ⟨⟨(Nat.pow_le_pow_right (by decide) ht1).trans_lt ha1,
          ha2.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩, haB⟩
    have hdisj : ((Ico (s + 1) (2 * s)) : Set ℕ).PairwiseDisjoint fun t => (Ioc (2 ^ t) (2 ^ (t + 1))).filter (· ∈ B) :=
      fun a _ b _ hab => by
        rw [Function.onFun, disjoint_left]; intro x ha hb; simp only [mem_filter, mem_Ioc] at ha hb
        rcases lt_or_gt_of_ne hab with h | h
        · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h; omega
        · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h; omega
    rw [hbiU, sum_biUnion hdisj]
    refine sum_le_sum fun t ht => ?_
    have hdiff : ((Ioc (2 ^ t) (2 ^ (t + 1))).filter (· ∈ B)).card + sc B (2 ^ t) = sc B (2 ^ (t + 1)) := by
      dsimp [sc]
      rw [← card_union_of_disjoint (Finset.disjoint_left.2 fun x hx1 hx2 => by
        simp only [mem_filter, mem_Ioc, mem_Icc] at hx1 hx2; omega)]
      congr 1; ext x; simp only [mem_union, mem_filter, mem_Ioc, mem_Icc]
      have h1 := Nat.one_le_pow t 2 (by decide)
      have h2 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_succ t)
      by_cases hxB : x ∈ B <;> simp [hxB]; omega
    have hsub_eq : (sc B (2 ^ (t + 1)) : ℝ) - sc B (2 ^ t) = ((Ioc (2 ^ t) (2 ^ (t + 1))).filter (· ∈ B)).card := by
      have : (((Ioc (2 ^ t) (2 ^ (t + 1))).filter (· ∈ B)).card : ℝ) + sc B (2 ^ t) = sc B (2 ^ (t + 1)) := by exact_mod_cast hdiff
      linarith
    rw [hsub_eq]
    calc (((Ioc (2 ^ t) (2 ^ (t + 1))).filter (· ∈ B)).card : ℝ) * c (t + 1)
        = ∑ _a ∈ (Ioc (2 ^ t) (2 ^ (t + 1))).filter (· ∈ B), c (t + 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ (Ioc (2 ^ t) (2 ^ (t + 1))).filter (· ∈ B), (1 / √a) := sum_le_sum fun a ha =>
          one_div_le_one_div_of_le (sqrt_pos.2 (Nat.cast_pos.2 (by simp only [mem_filter, mem_Ioc] at ha; omega)))
            (sqrt_le_sqrt (by exact_mod_cast (mem_Ioc.1 (mem_filter.1 ha).1).2))
  have hlow : 7 * √s ≤ ∑ a ∈ (Ioc (2 * r) (r ^ 2)).filter (· ∈ B), (1 / √a) := by
    have hab := abel_Ico (fun t => (sc B (2 ^ t) : ℝ)) c (s + 1) (2 * s) (by omega)
    have htail : 0 ≤ (sc B (2 ^ (2 * s)) : ℝ) * c (2 * s) := by positivity
    have hhead : (sc B (2 ^ (s + 1)) : ℝ) * c (s + 2) ≤ 2 := by
      have h1 := sc_le_two_sqrt hB (2 ^ (s + 1)) (Nat.one_le_pow _ _ (by decide))
      have hc2 : c (s + 2) ≤ c (s + 1) := by
        rw [hc_step]; exact div_le_self (by positivity) (by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num)
      calc (sc B (2 ^ (s + 1)) : ℝ) * c (s + 2) ≤ (2 * √((2 ^ (s + 1) : ℕ) : ℝ)) * c (s + 1) :=
            mul_le_mul h1 hc2 (by positivity) (by positivity)
        _ = 2 := by dsimp [c]; field_simp
    have hterm : ∀ t ∈ Ico (s + 2) (2 * s), 25 / √(2 * (s : ℝ)) ≤ (sc B (2 ^ t) : ℝ) * (c t - c (t + 1)) := fun t ht => by
      simp only [mem_Ico] at ht
      have hge : max N₀ 2 ≤ 2 ^ t := hr_ge.trans (Nat.pow_le_pow_right (by decide) (by omega))
      have h1 := hgt (2 ^ t) hge
      have hlog : log ((2 ^ t : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by
        push_cast; rw [log_pow]
        have hl2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hts : (t : ℝ) ≤ 2 * s := by exact_mod_cast ht.2.le
        nlinarith [log_pos (by norm_num : (1 : ℝ) < 2)]
      have hlog_pos : 0 < log ((2 ^ t : ℕ) : ℝ) := log_pos (by exact_mod_cast (show 1 < 2 ^ t by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ t by omega); omega))
      have hsc_lo : 100 / √(2 * (s : ℝ)) ≤ (sc B (2 ^ t) : ℝ) * c t := by
        have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 100 * √((2 ^ t : ℕ) : ℝ))
          (sqrt_pos.2 hlog_pos) (sqrt_le_sqrt hlog)
        have h2 : 100 * √((2 ^ t : ℕ) : ℝ) / √(2 * (s : ℝ)) ≤ (sc B (2 ^ t) : ℝ) := hdiv.trans h1.le
        have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ c t)
        have hsimpl : 100 * √((2 ^ t : ℕ) : ℝ) / √(2 * (s : ℝ)) * c t = 100 / √(2 * (s : ℝ)) := by
          dsimp [c]; have : 0 < √((2 ^ t : ℕ) : ℝ) := sqrt_pos.2 (by positivity); field_simp
        linarith
      have hcdiff : (1 / 4 : ℝ) * c t ≤ c t - c (t + 1) := by
        rw [hc_step]
        have hs2 : (4 / 3 : ℝ) ≤ √2 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
        have hinv : 1 / √2 ≤ 3 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
        have : c t / √2 ≤ (3 / 4) * c t := by rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul_of_nonneg_right (by simpa using hinv) (by positivity)
        linarith
      calc 25 / √(2 * (s : ℝ)) = (1 / 4) * (100 / √(2 * (s : ℝ))) := by ring
        _ ≤ (1 / 4) * ((sc B (2 ^ t) : ℝ) * c t) := mul_le_mul_of_nonneg_left hsc_lo (by norm_num)
        _ = (sc B (2 ^ t) : ℝ) * ((1 / 4) * c t) := by ring
        _ ≤ (sc B (2 ^ t) : ℝ) * (c t - c (t + 1)) := mul_le_mul_of_nonneg_left hcdiff (Nat.cast_nonneg _)
    have hsum_lo : ((s - 2 : ℕ) : ℝ) * (25 / √(2 * (s : ℝ))) ≤
        ∑ t ∈ Ico (s + 2) (2 * s), (sc B (2 ^ t) : ℝ) * (c t - c (t + 1)) := by
      calc _ = ∑ _t ∈ Ico (s + 2) (2 * s), (25 / √(2 * (s : ℝ))) := by
            rw [sum_const, Nat.card_Ico, show 2 * s - (s + 2) = s - 2 by omega, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum hterm
    have hs_ge : (s : ℝ) / 2 ≤ ((s - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ s), Nat.cast_ofNat]
      have h6 : (6 : ℝ) ≤ s := by exact_mod_cast hs6
      linarith
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    have hsqs : √s ^ 2 = s := sq_sqrt hs_pos.le
    have hstep1 : 8 * √s ≤ ((s - 2 : ℕ) : ℝ) * (25 / √(2 * (s : ℝ))) := by
      have hmul := mul_le_mul_of_nonneg_right hs_ge (by positivity : 0 ≤ 25 / √(2 * (s : ℝ)))
      refine le_trans ?_ hmul
      have h1 : √(2 * (s : ℝ)) = √2 * √s := sqrt_mul (by norm_num) _
      have h2 : √2 < 25 / 16 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hden : 0 < 2 * (√2 * √s) := by positivity
      rw [h1, div_mul_div_comm, le_div_iff₀ hden]
      have h3 : 8 * √s * (2 * (√2 * √s)) = 16 * √2 * (√s ^ 2) := by ring
      rw [h3, hsqs]; nlinarith
    have h2le : (2 : ℝ) ≤ √s := by
      rw [le_sqrt (by norm_num) hs_pos.le]; exact_mod_cast (show 4 ≤ s by omega)
    linarith [hdyad, hab]
  have hL : 7 * (r : ℝ) * √s ≤ ∑ j ∈ Icc r (r ^ 2), ((W j).card : ℝ) / √j := by
    have := mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg r); linarith
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Icc r (r ^ 2)) (fun j => ((W j).card : ℝ)) (fun j => 1 / √j)
  have hlhs : ∑ j ∈ Icc r (r ^ 2), ((W j).card : ℝ) * (1 / √j) = ∑ j ∈ Icc r (r ^ 2), ((W j).card : ℝ) / √j :=
    sum_congr rfl fun _ _ => by ring
  have hrhs : ∑ j ∈ Icc r (r ^ 2), (1 / √j) ^ 2 = ∑ j ∈ Icc r (r ^ 2), (1 / (j : ℝ)) :=
    sum_congr rfl fun j _ => by rw [div_pow, one_pow, sq_sqrt (Nat.cast_nonneg j)]
  rw [hlhs, hrhs] at hCS
  have hsq_b : ∑ j ∈ Icc r (r ^ 2), ((W j).card : ℝ) ^ 2 ≤ 5 * (r : ℝ) ^ 2 :=
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc hr1 le_rfl) fun _ _ _ => sq_nonneg _).trans
      (by exact_mod_cast window_sq_sum hB hr1)
  have hharm_b : ∑ j ∈ Icc r (r ^ 2), (1 / (j : ℝ)) ≤ 2 * (s : ℝ) := by
    have h1 := dyadic_harm s; rw [← hr2_eq] at h1
    have : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    linarith
  have hLHS2 : 49 * (r : ℝ) ^ 2 * s ≤ (∑ j ∈ Icc r (r ^ 2), ((W j).card : ℝ) / √j) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hL 2
    have h2 : (7 * (r : ℝ) * √s) ^ 2 = 49 * (r : ℝ) ^ 2 * s := by
      rw [mul_pow, mul_pow, sq_sqrt (Nat.cast_nonneg s)]; ring
    linarith
  have hRHS2 : (∑ j ∈ Icc r (r ^ 2), ((W j).card : ℝ) ^ 2) * ∑ j ∈ Icc r (r ^ 2), (1 / (j : ℝ)) ≤
      10 * (r : ℝ) ^ 2 * s := by
    have := mul_le_mul hsq_b hharm_b (sum_nonneg fun _ _ => by positivity) (by positivity)
    linarith
  have hpos_rs : 0 < (r : ℝ) ^ 2 * s := by
    have : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
    have : (0 : ℝ) < s := Nat.cast_pos.2 (by omega)
    positivity
  linarith
