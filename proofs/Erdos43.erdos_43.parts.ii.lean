import FormalConjectures.ErdosProblems.«43»

/-! Barreto's negative answer to Erdős Problem 43 (ii) via Ruzsa Sidon split and window-sum Sidon bound. -/

open Finset
open scoped Pointwise

private lemma card_lt_offDiag (S : Finset ℕ) :
    2 * (S.offDiag.filter fun p => p.2 < p.1).card = S.card * (S.card - 1) := by
  let P := S.offDiag.filter fun p => p.2 < p.1
  let Q := S.offDiag.filter fun p => ¬ p.2 < p.1
  have hc : P.card = Q.card := card_bij (fun p _ => (p.2, p.1))
    (fun _ hp => by simp only [P, Q, mem_filter, mem_offDiag] at hp ⊢; exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, by omega⟩)
    (fun _ _ _ _ h => Prod.ext (Prod.ext_iff.1 h).2 (Prod.ext_iff.1 h).1)
    fun q hq => by simp only [P, Q, mem_filter, mem_offDiag] at hq ⊢; exact ⟨(q.2, q.1), ⟨⟨hq.1.2.1, hq.1.1, hq.1.2.2.symm⟩, by omega⟩, rfl⟩
  have h1 : S.offDiag.card = S.card * (S.card - 1) := by
    rw [offDiag_card]; rcases S.card with _ | k <;> simp [Nat.succ_mul, Nat.mul_succ]
  have h2 := S.offDiag.card_filter_add_card_filter_not fun p => p.2 < p.1
  change P.card + Q.card = S.offDiag.card at h2; change 2 * P.card = S.card * (S.card - 1); omega

private lemma sidon_window_bound {N L : ℕ} (hL : 0 < L) {A : Finset ℕ} (hA : A ⊆ Icc 1 N)
    (hS : IsSidon (A : Set ℕ)) :
    L * A.card ^ 2 ≤ (N + L) * (L + A.card) ∧ A.card * (A.card - 1) ≤ 2 * N := by
  let P := A.offDiag.filter fun p => p.2 < p.1
  have hP2 := card_lt_offDiag A
  have hPdiff : Set.InjOn (fun p : ℕ × ℕ => p.1 - p.2) P := fun ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 he => by
    simp only [P, mem_coe, mem_filter, mem_offDiag] at h1 h2
    have := Finset.IsSidon.eq_of_tsub hS h1.1.1 h1.1.2.1 h2.1.1 h2.1.2.1 h1.2 h2.2 he
    exact Prod.ext this.1 this.2
  have hP_le : P.card ≤ N := by
    rw [← card_image_of_injOn hPdiff]
    refine (card_le_card (t := Icc 1 N) fun d hd => ?_).trans (by rw [Nat.card_Icc]; omega)
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.1 hd
    simp only [P, mem_filter, mem_offDiag] at hp
    have := (mem_Icc.1 (hA hp.1.1)).2
    have := (mem_Icc.1 (hA hp.1.2.1)).1
    exact mem_Icc.2 ⟨by omega, by omega⟩
  refine ⟨?_, by dsimp [P] at hP_le; omega⟩
  let W (t : ℕ) := A.filter fun a => a ≤ t ∧ t < a + L
  have hsum1 : ∑ t ∈ range (N + L), (W t).card = L * A.card := by
    calc ∑ t ∈ range (N + L), (W t).card
        = ∑ t ∈ range (N + L), ∑ a ∈ A, (if a ≤ t ∧ t < a + L then 1 else 0) := by
            simp only [W, card_eq_sum_ones, sum_filter]
      _ = ∑ a ∈ A, ∑ t ∈ range (N + L), (if a ≤ t ∧ t < a + L then 1 else 0) := sum_comm
      _ = ∑ a ∈ A, L := sum_congr rfl fun a ha => by
            have := (mem_Icc.1 (hA ha)).2
            rw [← sum_filter, show (range (N + L)).filter (fun t => a ≤ t ∧ t < a + L) = Ico a (a + L) by
              ext t; simp [mem_Ico]; omega, sum_const, Nat.card_Ico]; simp
      _ = L * A.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsum2 : ∑ t ∈ range (N + L), (W t).card * ((W t).card - 1) ≤ L * (L - 1) := by
    simp_rw [← card_lt_offDiag, ← mul_sum]
    have hswap : ∑ t ∈ range (N + L), ((W t).offDiag.filter fun p => p.2 < p.1).card =
        ∑ p ∈ P, ((range (N + L)).filter fun t => p.1 ≤ t ∧ t < p.2 + L).card := by
      have hpt : ∀ t, ((W t).offDiag.filter fun p => p.2 < p.1).card =
          ∑ p ∈ P, if p.1 ≤ t ∧ t < p.2 + L then 1 else 0 := fun t => by
        rw [← sum_filter, card_eq_sum_ones]; refine sum_congr ?_ fun _ _ => rfl
        ext ⟨a, b⟩; simp only [P, W, mem_filter, mem_offDiag]
        exact ⟨fun ⟨⟨⟨ha, _, _⟩, ⟨hb, _, htb⟩, hne⟩, hba⟩ => ⟨⟨⟨ha, hb, hne⟩, hba⟩, by omega, htb⟩,
          fun ⟨⟨⟨ha, hb, hne⟩, hba⟩, hat, htb⟩ => ⟨⟨⟨ha, hat, by omega⟩, ⟨hb, by omega, htb⟩, hne⟩, hba⟩⟩
      simp only [hpt]; simp only [card_eq_sum_ones, sum_filter]; exact sum_comm
    rw [hswap]
    have hsub : ∑ p ∈ P, ((range (N + L)).filter fun t => p.1 ≤ t ∧ t < p.2 + L).card ≤
        ∑ d ∈ Ico 1 L, (L - d) := by
      have hterm : ∀ p ∈ P, ((range (N + L)).filter fun t => p.1 ≤ t ∧ t < p.2 + L).card ≤
          L - (p.1 - p.2) := fun ⟨a, b⟩ hp => by
        simp only [P, mem_filter, mem_offDiag] at hp
        refine (card_le_card (t := Ico a (b + L)) fun t ht => ?_).trans (by rw [Nat.card_Ico]; omega)
        simp only [mem_filter, mem_Ico] at ht ⊢; omega
      refine (sum_le_sum hterm).trans ?_
      have hsubI : (P.filter fun p => p.1 - p.2 < L).image (fun p => p.1 - p.2) ⊆ Ico 1 L := by
        intro d hd; obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.1 hd
        simp only [P, mem_filter, mem_offDiag] at hp; exact mem_Ico.2 ⟨by omega, hp.2⟩
      have hpos : ∑ p ∈ P, (L - (p.1 - p.2)) =
          ∑ p ∈ P.filter fun p => p.1 - p.2 < L, (L - (p.1 - p.2)) := by
        rw [← sum_filter_add_sum_filter_not P (fun p => p.1 - p.2 < L)]
        have hz : ∑ p ∈ P.filter (fun p => ¬ p.1 - p.2 < L), (L - (p.1 - p.2)) = 0 :=
          sum_eq_zero fun p hp => by have := (mem_filter.1 hp).2; omega
        omega
      rw [hpos, ← sum_image (f := fun d => L - d) (fun _ h1 _ h2 =>
        hPdiff (mem_coe.2 (filter_subset _ _ (mem_coe.1 h1)))
          (mem_coe.2 (filter_subset _ _ (mem_coe.1 h2))))]
      exact sum_le_sum_of_subset hsubI
    have htri : 2 * ∑ d ∈ Ico 1 L, (L - d) = L * (L - 1) := by
      have hrev : ∑ d ∈ Ico 1 L, (L - d) = ∑ d ∈ Ico 1 L, d := by
        refine sum_bij (fun d _ => L - d)
          (fun d hd => mem_Ico.2 ⟨by have := (mem_Ico.1 hd).2; omega, by have := (mem_Ico.1 hd).1; omega⟩)
          (fun d1 h1 d2 h2 e => by have := (mem_Ico.1 h1).2; have := (mem_Ico.1 h2).2; omega)
          (fun i hi => ⟨L - i, mem_Ico.2 ⟨by have := (mem_Ico.1 hi).2; omega, by have := (mem_Ico.1 hi).1; omega⟩,
            by have := (mem_Ico.1 hi).2; omega⟩)
          (fun _ _ => rfl)
      have h2 : ∑ d ∈ Ico 1 L, (L - d) + ∑ d ∈ Ico 1 L, d = ∑ _d ∈ Ico 1 L, L := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun d hd => by have := (mem_Ico.1 hd).2; omega
      rw [sum_const, Nat.card_Ico, smul_eq_mul, hrev] at h2
      linarith [mul_comm (L - 1) L]
    exact le_trans (Nat.mul_le_mul_left 2 hsub) htri.le
  have hcs := sq_sum_le_card_mul_sum_sq (s := range (N + L)) (f := fun t => ((W t).card : ℤ))
  simp only [card_range] at hcs
  have hs1 : (∑ t ∈ range (N + L), ((W t).card : ℤ)) = (L : ℤ) * A.card := by exact_mod_cast hsum1
  have hs2 : ∑ t ∈ range (N + L), ((W t).card : ℤ) ^ 2 ≤ (L : ℤ) * (L + A.card) := by
    have hle : ∑ t ∈ range (N + L), (W t).card ^ 2 ≤ L * (L - 1) + L * A.card := by
      have : ∀ t, (W t).card ^ 2 = (W t).card * ((W t).card - 1) + (W t).card := fun t => by
        rcases (W t).card with _ | k <;> simp; ring
      simp_rw [this, sum_add_distrib]
      omega
    have hle' : ∑ t ∈ range (N + L), (W t).card ^ 2 ≤ L * (L + A.card) := by
      have : L * (L - 1) ≤ L * L := Nat.mul_le_mul_left L (Nat.sub_le _ _)
      nlinarith
    exact_mod_cast hle'
  rw [hs1] at hcs
  have hcs' : ((L : ℤ) * A.card) ^ 2 ≤ (N + L : ℤ) * ((L : ℤ) * (L + A.card)) :=
    hcs.trans (mul_le_mul_of_nonneg_left hs2 (by positivity))
  have hZ : (L : ℤ) * (L * A.card ^ 2) ≤ (L : ℤ) * ((N + L) * (L + A.card)) := by linarith
  exact_mod_cast le_of_mul_le_mul_left hZ (by exact_mod_cast hL)

private lemma ruzsa_split (m : ℕ) (hm : 1 ≤ m) (hp : (2 * m + 1).Prime) :
    ∃ A B : Finset ℕ, A ⊆ Icc 1 (m * (2 * m + 1)) ∧ B ⊆ Icc 1 (m * (2 * m + 1)) ∧
      IsSidon (A : Set ℕ) ∧ IsSidon (B : Set ℕ) ∧ A.card = m ∧ B.card = m ∧
      (A - A) ∩ (B - B) = {0} := by
  have : Fact (2 * m + 1).Prime := ⟨hp⟩
  have : IsCyclic (ZMod (2 * m + 1))ˣ := ZMod.isCyclic_units_prime hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod (2 * m + 1))ˣ)
  have hord : orderOf g = 2 * m := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]; omega
  have hco : Nat.Coprime (2 * m) (2 * m + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
  let x (i : ℕ) : ℕ := (Nat.chineseRemainder hco i ((g ^ i : (ZMod (2 * m + 1))ˣ) : ZMod (2 * m + 1)).val : ℕ)
  have hx1 (i) : x i ≡ i [MOD 2 * m] := (Nat.chineseRemainder hco i _).2.1
  have hx2 (i) : x i ≡ ((g ^ i : (ZMod (2 * m + 1))ˣ) : ZMod (2 * m + 1)).val [MOD 2 * m + 1] :=
    (Nat.chineseRemainder hco i _).2.2
  have hpar (i) : x i % 2 = i % 2 := Nat.ModEq.of_dvd (dvd_mul_right 2 m) (hx1 i)
  have hS (i₁ i₂ i₃ i₄ : ℕ) (h1 : i₁ < 2 * m) (h2 : i₂ < 2 * m) (h3 : i₃ < 2 * m) (h4 : i₄ < 2 * m)
      (hs : x i₁ + x i₂ = x i₃ + x i₄) : (i₁ = i₃ ∧ i₂ = i₄) ∨ (i₁ = i₄ ∧ i₂ = i₃) := by
    have hA : i₁ + i₂ ≡ i₃ + i₄ [MOD 2 * m] := ((hx1 i₁).add (hx1 i₂)).symm.trans (hs ▸ (hx1 i₃).add (hx1 i₄))
    have hB := ((hx2 i₁).add (hx2 i₂)).symm.trans (hs ▸ (hx2 i₃).add (hx2 i₄))
    have hsumG : ((g ^ i₁ : _) : ZMod (2 * m + 1)) + ((g ^ i₂ : _) : ZMod (2 * m + 1)) =
        ((g ^ i₃ : _) : ZMod (2 * m + 1)) + ((g ^ i₄ : _) : ZMod (2 * m + 1)) := by
      have := (ZMod.natCast_eq_natCast_iff _ _ _).2 hB
      simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using this
    have hprodG : ((g ^ i₁ : _) : ZMod (2 * m + 1)) * ((g ^ i₂ : _) : ZMod (2 * m + 1)) =
        ((g ^ i₃ : _) : ZMod (2 * m + 1)) * ((g ^ i₄ : _) : ZMod (2 * m + 1)) := by
      have hpow : g ^ (i₁ + i₂) = g ^ (i₃ + i₄) := by rw [pow_eq_pow_iff_modEq, hord]; exact hA
      rw [← Units.val_mul, ← Units.val_mul, ← pow_add, ← pow_add, hpow]
    have hpair : ((g ^ i₁ : _) : ZMod (2 * m + 1)) = ((g ^ i₃ : _) : ZMod (2 * m + 1)) ∧
        ((g ^ i₂ : _) : ZMod (2 * m + 1)) = ((g ^ i₄ : _) : ZMod (2 * m + 1)) ∨
        ((g ^ i₁ : _) : ZMod (2 * m + 1)) = ((g ^ i₄ : _) : ZMod (2 * m + 1)) ∧
        ((g ^ i₂ : _) : ZMod (2 * m + 1)) = ((g ^ i₃ : _) : ZMod (2 * m + 1)) := by
      have hz : ((g ^ i₁ : _) : ZMod (2 * m + 1)) - ((g ^ i₃ : _) : ZMod (2 * m + 1)) = 0 ∨
          ((g ^ i₁ : _) : ZMod (2 * m + 1)) - ((g ^ i₄ : _) : ZMod (2 * m + 1)) = 0 :=
        mul_eq_zero.1 (by linear_combination ((g ^ i₁ : _) : ZMod (2 * m + 1)) * hsumG - hprodG)
      rcases hz with h | h
      · exact Or.inl ⟨by linear_combination h, by linear_combination hsumG - h⟩
      · exact Or.inr ⟨by linear_combination h, by linear_combination hsumG - h⟩
    have hinj (a b) (ha : a < 2 * m) (hb : b < 2 * m)
        (he : ((g ^ a : _) : ZMod (2 * m + 1)) = ((g ^ b : _) : ZMod (2 * m + 1))) : a = b :=
      pow_injOn_Iio_orderOf (by rw [hord]; exact ha) (by rw [hord]; exact hb) (Units.ext he)
    rcases hpair with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨hinj _ _ h1 h3 e1, hinj _ _ h2 h4 e2⟩
    · exact Or.inr ⟨hinj _ _ h1 h4 e1, hinj _ _ h2 h3 e2⟩
  have hlt (i) : x i < 2 * (m * (2 * m + 1)) := by
    rw [← mul_assoc]; exact Nat.chineseRemainder_lt_mul hco _ _ (by omega) (by omega)
  have hxinj (i j) (hi : i < 2 * m) (hj : j < 2 * m) (h : x i = x j) : i = j := by
    rcases hS i i j j hi hi hj hj (by rw [h]) with ⟨e, _⟩ | ⟨e, _⟩ <;> exact e
  refine ⟨(range m).image fun j => x (2 * j) / 2 + 1, (range m).image fun j => x (2 * j + 1) / 2 + 1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha; obtain ⟨j, _, rfl⟩ := mem_image.1 ha; have := hlt (2 * j); rw [mem_Icc]; constructor <;> omega
  · intro a ha; obtain ⟨j, _, rfl⟩ := mem_image.1 ha; have := hlt (2 * j + 1); rw [mem_Icc]; constructor <;> omega
  · intro a1 ha1 b1 hb1 a2 ha2 b2 hb2 hs
    simp only [mem_coe, mem_image, mem_range] at ha1 hb1 ha2 hb2
    obtain ⟨k1, hk1, rfl⟩ := ha1; obtain ⟨l1, hl1, rfl⟩ := hb1
    obtain ⟨k2, hk2, rfl⟩ := ha2; obtain ⟨l2, hl2, rfl⟩ := hb2
    have e1 := hpar (2 * k1); have e2 := hpar (2 * l1); have e3 := hpar (2 * k2); have e4 := hpar (2 * l2)
    rcases hS (2 * k1) (2 * k2) (2 * l1) (2 * l2) (by omega) (by omega) (by omega) (by omega) (by omega)
      with ⟨e, e'⟩ | ⟨e, e'⟩
    · obtain rfl : k1 = l1 := by omega
      obtain rfl : k2 = l2 := by omega
      exact Or.inl ⟨rfl, rfl⟩
    · obtain rfl : k1 = l2 := by omega
      obtain rfl : k2 = l1 := by omega
      exact Or.inr ⟨rfl, rfl⟩
  · intro a1 ha1 b1 hb1 a2 ha2 b2 hb2 hs
    simp only [mem_coe, mem_image, mem_range] at ha1 hb1 ha2 hb2
    obtain ⟨k1, hk1, rfl⟩ := ha1; obtain ⟨l1, hl1, rfl⟩ := hb1
    obtain ⟨k2, hk2, rfl⟩ := ha2; obtain ⟨l2, hl2, rfl⟩ := hb2
    have e1 := hpar (2 * k1 + 1); have e2 := hpar (2 * l1 + 1)
    have e3 := hpar (2 * k2 + 1); have e4 := hpar (2 * l2 + 1)
    rcases hS (2 * k1 + 1) (2 * k2 + 1) (2 * l1 + 1) (2 * l2 + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      with ⟨e, e'⟩ | ⟨e, e'⟩
    · obtain rfl : k1 = l1 := by omega
      obtain rfl : k2 = l2 := by omega
      exact Or.inl ⟨rfl, rfl⟩
    · obtain rfl : k1 = l2 := by omega
      obtain rfl : k2 = l1 := by omega
      exact Or.inr ⟨rfl, rfl⟩
  · rw [card_image_of_injOn, card_range]; intro j1 h1 j2 h2 hj
    dsimp only at hj; have e1 := hpar (2 * j1); have e2 := hpar (2 * j2)
    have := hxinj (2 * j1) (2 * j2) (by simp at h1; omega) (by simp at h2; omega) (by omega); omega
  · rw [card_image_of_injOn, card_range]; intro j1 h1 j2 h2 hj
    dsimp only at hj; have e1 := hpar (2 * j1 + 1); have e2 := hpar (2 * j2 + 1)
    have := hxinj (2 * j1 + 1) (2 * j2 + 1) (by simp at h1; omega) (by simp at h2; omega) (by omega); omega
  · ext d; rw [mem_inter, mem_singleton]
    constructor
    · intro hd; refine Classical.byContradiction fun hne => ?_
      simp only [mem_sub, mem_image, mem_range] at hd
      rcases hd with ⟨⟨_, ⟨k1, hk1, rfl⟩, _, ⟨k2, hk2, rfl⟩, hd1⟩,
        ⟨_, ⟨l1, hl1, rfl⟩, _, ⟨l2, hl2, rfl⟩, hd2⟩⟩
      have e1 := hpar (2 * k1); have e2 := hpar (2 * k2); have e3 := hpar (2 * l1 + 1); have e4 := hpar (2 * l2 + 1)
      rcases hS (2 * k1) (2 * l2 + 1) (2 * l1 + 1) (2 * k2) (by omega) (by omega) (by omega) (by omega)
        (by omega) with ⟨h, _⟩ | ⟨h, _⟩
      · omega
      · obtain rfl : k1 = k2 := by omega
        omega
    · rintro rfl
      have h0 := mem_image_of_mem (fun j => x (2 * j) / 2 + 1) (mem_range.2 hm)
      have h1 := mem_image_of_mem (fun j => x (2 * j + 1) / 2 + 1) (mem_range.2 hm)
      exact ⟨mem_sub.2 ⟨_, h0, _, h0, Nat.sub_self _⟩, mem_sub.2 ⟨_, h1, _, h1, Nat.sub_self _⟩⟩

theorem OMA.solution : type_of% @Erdos43.erdos_43.parts.ii := by
  rintro ⟨c, hc, o, ho, hev⟩
  let c0 := min c 1
  have hc0 : 0 < c0 := lt_min hc one_pos
  have hc1 : c0 ≤ 1 := min_le_right _ _
  have ho' : ∀ᶠ N in Filter.atTop, |o N| ≤ c0 / 2 := by
    filter_upwards [ho.def (show (0 : ℝ) < c0 / 2 by positivity)] with N hN; simpa using hN
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 (hev.and ho')
  obtain ⟨M0, hM0⟩ := exists_nat_gt ((20 / c0) ^ 2 + N0 + 10)
  have hM0_nat : N0 + 10 < M0 := by
    exact_mod_cast (show (N0 : ℝ) + 10 < M0 from
      lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg _)) (by rw [← add_assoc]; exact hM0))
  obtain ⟨p, hpg, hpp⟩ := Nat.exists_infinite_primes (2 * M0 + 1)
  obtain ⟨m, rfl⟩ : Odd p := hpp.odd_of_ne_two (by omega)
  have hm : M0 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  obtain ⟨A, B, hA, hB, hSA, hSB, hcA, hcB, hdisj⟩ := ruzsa_split m hm1 hpp
  let N := m * (2 * m + 1)
  obtain ⟨hb, hoN⟩ := hN0 N (by dsimp [N]; nlinarith only [hm, hM0_nat])
  have key := hb A B hA hB hSA hSB (hcA.trans hcB.symm) hdisj
  rw [hcA, hcB] at key
  have ht : 1 - c + o N ≤ 1 - c0 / 2 := by
    have := (abs_le.1 hoN).2; have : c0 ≤ c := min_le_left _ _; linarith
  obtain ⟨F, hF, hFeq⟩ := exists_mem_eq_sup
    ((Icc 1 N).powerset.filter fun B : Finset ℕ => IsSidon (B : Set ℕ)) ⟨∅, by simp [IsSidon]⟩ card
  obtain ⟨hFN, hFS⟩ := by simpa [mem_filter, mem_powerset] using hF
  have hFc : F.card = Erdos43.f N := by dsimp [Erdos43.f, maxSidonSubsetCard]; exact hFeq.symm
  let s := Nat.sqrt m + 1
  have hs0 : 0 < s := by positivity
  have hm_lt : m < s ^ 2 := by simpa [s, sq] using Nat.lt_succ_sqrt m
  have hs_le : s ≤ Nat.sqrt m + 1 := le_rfl
  have hs_sq : (s - 1) ^ 2 ≤ m := by simpa [s, sq] using Nat.sqrt_le m
  obtain ⟨hwin, htriv⟩ := sidon_window_bound (L := m * s) (by positivity) hFN hFS
  obtain ⟨f, hf⟩ : ∃ f, F.card = f := ⟨_, rfl⟩
  rw [hf] at hwin htriv
  rw [← hFc, hf] at key
  have hf_le : f ≤ 2 * m + 1 := by
    by_contra! hbig
    have hmul : (2 * m + 2) * (2 * m + 1) ≤ f * (f - 1) := Nat.mul_le_mul hbig (by omega)
    nlinarith only [htriv, hmul, show N = m * (2 * m + 1) from rfl]
  have h1 : (s : ℝ) * (f : ℝ) ^ 2 ≤ (2 * (m : ℝ) + 1 + s) * (m * s + f) := by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < m)
    have hw : ((m * s * f ^ 2 : ℕ) : ℝ) ≤ (((N + m * s) * (m * s + f) : ℕ) : ℝ) := by exact_mod_cast hwin
    push_cast [N] at hw
    linarith only [hw, show (m : ℝ) * (s * f ^ 2) = m * s * f ^ 2 by ring,
      show (m : ℝ) * ((2 * m + 1 + s) * (m * s + f)) = (m * (2 * m + 1) + m * s) * (m * s + f) by ring]
  have h2 : 2 * (m : ℝ) * (m - 1) ≤ (1 - c0 / 2) * (f : ℝ) ^ 2 := by
    have hM : ((m.choose 2 + m.choose 2 : ℕ) : ℝ) = m * (m - 1) := by push_cast [Nat.cast_choose_two]; ring
    have hC : ((f.choose 2 : ℕ) : ℝ) = f * (f - 1) / 2 := Nat.cast_choose_two ℝ f
    have hk := key.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
    rw [hM, hC] at hk
    have hff : (f : ℝ) * (f - 1) ≤ (f : ℝ) ^ 2 := by nlinarith only [show (0 : ℝ) ≤ f from Nat.cast_nonneg _]
    have h1c : 0 ≤ 1 - c0 / 2 := by linarith only [hc1]
    calc 2 * (m : ℝ) * (m - 1) ≤ (1 - c0 / 2) * ((f : ℝ) * (f - 1)) := by
          linarith only [hk, show (1 - c0 / 2) * ((f : ℝ) * (f - 1) / 2) = (1 - c0 / 2) * (f * (f - 1)) / 2 by ring]
      _ ≤ (1 - c0 / 2) * (f : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hff h1c
  have hm_ltR : (m : ℝ) < s ^ 2 := by exact_mod_cast hm_lt
  have hs_sqR : ((s : ℝ) - 1) ^ 2 ≤ m := by rw [← Nat.cast_one, ← Nat.cast_sub hs0]; exact_mod_cast hs_sq
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs0
  have hfR : (f : ℝ) ≤ 2 * m + 1 := by exact_mod_cast hf_le
  have hc0_s : 20 < c0 * s := by
    have hm_gt : (20 / c0) ^ 2 < (m : ℝ) := by
      have hN0le : (0 : ℝ) ≤ N0 := Nat.cast_nonneg _
      have hM0m : (M0 : ℝ) ≤ m := by exact_mod_cast hm
      linarith only [hM0, hN0le, hM0m]
    have h20 : c0 * (20 / c0) < c0 * s :=
      mul_lt_mul_of_pos_left (lt_of_pow_lt_pow_left₀ 2 hsR.le (hm_gt.trans hm_ltR)) hc0
    rwa [mul_div_cancel₀ _ hc0.ne'] at h20
  have hs20 : (20 : ℝ) < s := by nlinarith only [hc0_s, hc1, hsR]
  have hs2m : (s : ℝ) ^ 2 ≤ 2 * m := by nlinarith only [hs_sqR, hs20]
  have hsm : (s : ℝ) ≤ m := by nlinarith only [hs20, hs2m]
  have hrhs : (2 * (m : ℝ) + 1 + s) * (m * s + f) ≤ 2 * m ^ 2 * s + 14 * m ^ 2 := by
    have h1a : (2 * (m : ℝ) + 1 + s) * (m * s + f) ≤ (2 * m + 1 + s) * (m * s + 2 * m + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hfR]) (by positivity)
    have hm20 : 20 * (m : ℝ) ≤ m ^ 2 := by nlinarith only [hs20, hsm]
    have hms2 : (m : ℝ) * s ^ 2 ≤ 2 * m ^ 2 := by nlinarith only [hs2m, hmR]
    have hms : (m : ℝ) * s ≤ m ^ 2 := by nlinarith only [hsm, hmR]
    linarith only [h1a, hm20, hms2, hms, hs20, hsm,
      show (2 * (m : ℝ) + 1 + s) * (m * s + 2 * m + 1) =
        2 * m ^ 2 * s + m * s ^ 2 + 4 * m ^ 2 + 3 * m * s + 4 * m + s + 1 by ring]
  have hcomb : 2 * (s : ℝ) * m * (m - 1) ≤ (1 - c0 / 2) * (2 * m ^ 2 * s + 14 * m ^ 2) := by
    have h1c : 0 ≤ 1 - c0 / 2 := by linarith only [hc1]
    calc 2 * (s : ℝ) * m * (m - 1) = s * (2 * m * (m - 1)) := by ring
      _ ≤ s * ((1 - c0 / 2) * (f : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h2 hsR.le
      _ = (1 - c0 / 2) * (s * (f : ℝ) ^ 2) := by ring
      _ ≤ (1 - c0 / 2) * (2 * m ^ 2 * s + 14 * m ^ 2) := mul_le_mul_of_nonneg_left (h1.trans hrhs) h1c
  have hneg : c0 * (m : ℝ) ^ 2 * s ≤ 14 * m ^ 2 + 2 * m * s := by
    linarith only [hcomb,
      show 2 * (s : ℝ) * m * (m - 1) = 2 * m ^ 2 * s - 2 * m * s by ring,
      show (1 - c0 / 2) * (2 * (m : ℝ) ^ 2 * s + 14 * m ^ 2) =
        2 * m ^ 2 * s + 14 * m ^ 2 - c0 * m ^ 2 * s - 7 * c0 * m ^ 2 by ring,
      show 0 ≤ 7 * c0 * (m : ℝ) ^ 2 by positivity]
  have hcs : c0 * (s : ℝ) ≤ 16 := le_of_mul_le_mul_left (by
    linarith only [hneg, mul_le_mul_of_nonneg_left hsm (by positivity : (0 : ℝ) ≤ 2 * m),
      show (m : ℝ) ^ 2 * (c0 * s) = c0 * m ^ 2 * s by ring,
      show (m : ℝ) ^ 2 * 16 = 16 * m ^ 2 by ring]) (by positivity : (0 : ℝ) < m ^ 2)
  linarith only [hcs, hc0_s]
