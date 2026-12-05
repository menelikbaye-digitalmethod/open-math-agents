import OMAStatements.S_oeis_a130519

-- Credit: @BulletproofXXII

namespace OMA.R_oeis_a130519_R1

open Finset OMA.S_oeis_a130519

private theorem a_add_four (n : ℕ) : a (n + 4) = a n + (n + 1) := by
  unfold a
  rw [show n + 4 + 1 = 4 + (n + 1) by omega, sum_range_add]
  have hsmall : ∑ k ∈ range 4, k / 4 = 0 := by decide
  rw [hsmall, zero_add]
  simp_rw [show ∀ k : ℕ, (4 + k) / 4 = k / 4 + 1 by omega]
  rw [sum_add_distrib]
  simp

private theorem a_close (g : ℕ) : a (g + 2) = (g + 1) ^ 2 / 8 := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    by_cases hg : g < 4
    · interval_cases g <;> decide
    have he : g = (g - 4) + 4 := by omega
    calc
      a (g + 2) = a (g - 4 + 2) + (g - 4 + 3) := by
        rw [show g + 2 = (g - 4 + 2) + 4 by omega, a_add_four]
      _ = (g - 4 + 1) ^ 2 / 8 + (g - 4 + 3) := by
        rw [ih (g - 4) (by omega)]
      _ = (g + 1) ^ 2 / 8 := by
        have hh : (g + 1) ^ 2 = (g - 4 + 1) ^ 2 + 8 * (g - 4 + 3) := by
          conv_lhs => rw [he]
          ring
        rw [hh]
        omega

private theorem area_bound (q t : ℕ) : q * t ≤ (q + 2 * t) ^ 2 / 8 := by
  have h : 8 * (q * t) ≤ (q + 2 * t) ^ 2 := by
    exact_mod_cast (show (8 : ℤ) * ((q : ℤ) * t) ≤ ((q : ℤ) + 2 * t) ^ 2 by
      nlinarith [sq_nonneg ((q : ℤ) - 2 * t)])
  omega

private theorem attaining_area (g : ℕ) :
    let t := (g + 3) / 4
    (g + 1 - 2 * t) * t = (g + 1) ^ 2 / 8 := by
  dsimp only
  let t := (g + 3) / 4
  let q := g + 1 - 2 * t
  have ht : 4 * t ≤ g + 3 ∧ g + 3 < 4 * t + 4 := by dsimp [t]; omega
  have hqt : q + 2 * t = g + 1 := by dsimp only [q]; omega
  change q * t = (g + 1) ^ 2 / 8
  have hlo : q * t ≤ (g + 1) ^ 2 / 8 := hqt ▸ area_bound q t
  have hhi : (g + 1) ^ 2 < 8 * (q * t + 1) := by
    rw [← hqt]
    exact_mod_cast (show ((q : ℤ) + 2 * t) ^ 2 < 8 * ((q : ℤ) * t + 1) by
      have hl : (0 : ℤ) ≤ (q : ℤ) - 2 * t + 2 := by omega
      have hr : (0 : ℤ) ≤ 2 - ((q : ℤ) - 2 * t) := by omega
      nlinarith [mul_nonneg hl hr])
  omega

open Classical in
private noncomputable def generatorsBelow (G : Finset ℕ) (b : ℕ) : Finset ℕ :=
  (range b).filter (fun j => IsMinGen G j)

private theorem ewt_sum (G : Finset ℕ) : ewt G = ∑ b ∈ G, (generatorsBelow G b).card := rfl

private theorem positive_nongap_ge {G : Finset ℕ} {m j : ℕ} (h : Ico 1 m ⊆ G)
    (hj : 0 < j) (hG : j ∉ G) : m ≤ j := by
  by_contra! hlt
  exact hG (h (mem_Ico.mpr ⟨hj, hlt⟩))

private theorem generatorsBelow_lower_empty {G : Finset ℕ} {m b : ℕ} (h : Ico 1 m ⊆ G)
    (hb : b < m) : generatorsBelow G b = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  have ⟨hlt, hgen⟩ := mem_filter.mp hj
  have hge := positive_nongap_ge h hgen.1 hgen.2.1
  have := mem_range.mp hlt
  omega

private theorem generators_distinct_mod {G : Finset ℕ} {m : ℕ} (hG : IsGapSet G) (hmG : m ∉ G)
    {x y : ℕ} (hx : IsMinGen G x) (hy : IsMinGen G y) (hm : x % m = y % m) : x = y := by
  have mult : ∀ k : ℕ, m * k ∉ G := by
    intro k
    induction k with
    | zero => simpa using hG.1
    | succ k ih =>
      rw [Nat.mul_succ]
      exact hG.2 _ _ ih hmG
  have distinguish {a b : ℕ} (ha : IsMinGen G a) (hb : IsMinGen G b)
      (hab : a < b) (he : a % m = b % m) : False := by
    have hd : m ∣ b - a := (Nat.modEq_iff_dvd' hab.le).mp he
    obtain ⟨k, h⟩ := hd
    exact hb.2.2 ⟨a, b - a, ha.1, by omega, ha.2.1, h.symm ▸ mult k, by omega⟩
  rcases lt_trichotomy x y with h | h | h
  · exact (distinguish hx hy h hm).elim
  · exact h
  · exact (distinguish hy hx h hm.symm).elim

private theorem multiplicity_bound {G : Finset ℕ} {m : ℕ} (hG : IsGapSet G) (hm : 0 < m)
    (hmG : m ∉ G) (hL : Ico 1 m ⊆ G) : ewt G ≤ m * (G.card + 1 - m) := by
  classical
  let L := Ico 1 m
  let B := G \ L
  have hsplit : L ∪ B = G := union_sdiff_of_subset hL
  have hdis : Disjoint L B := disjoint_sdiff
  have hB : B.card = G.card + 1 - m := by
    have h := card_mono hL
    rw [Nat.card_Ico] at h
    rw [card_sdiff_of_subset hL, Nat.card_Ico]
    omega
  rw [ewt_sum]
  conv_lhs => enter [1]; rw [← hsplit]
  rw [sum_union hdis]
  have hzero : (∑ b ∈ L, (generatorsBelow G b).card) = 0 := by
    exact sum_eq_zero (fun b hb => by simp [generatorsBelow_lower_empty hL (mem_Ico.mp hb).2])
  rw [hzero, zero_add]
  calc
    (∑ b ∈ B, (generatorsBelow G b).card) ≤ ∑ b ∈ B, m := by
      apply sum_le_sum
      intro b _
      have hmaps : ∀ j ∈ generatorsBelow G b, j % m ∈ range m :=
        fun j _ => mem_range.mpr (Nat.mod_lt j hm)
      have hinj : Set.InjOn (fun j => j % m) (generatorsBelow G b : Set ℕ) := by
        intro x hx y hy he
        exact generators_distinct_mod hG hmG (mem_filter.mp (mem_coe.mp hx)).2
          (mem_filter.mp (mem_coe.mp hy)).2 he
      simpa only [card_range] using card_le_card_of_injOn (fun j => j % m) hmaps hinj
    _ = m * (G.card + 1 - m) := by simp [hB, Nat.mul_comm]

private theorem begins_below_twice (G : Finset ℕ) (m : ℕ) (hm : 0 < m)
    (hL : Ico 1 m ⊆ G) (hzero : 0 ∉ G) (hU : ∀ b ∈ G, b < 2 * m) :
    ewt G ≤ a (G.card + 2) := by
  classical
  let L := Ico 1 m
  let I := Ico m (2 * m)
  let B := G ∩ I
  let A := I \ B
  have hdecomp : G = L ∪ B := by
    ext b
    constructor
    · intro hb
      have hb0 : 0 < b := by
        by_contra! h
        have he : b = 0 := by omega
        exact hzero (he ▸ hb)
      by_cases hbm : b < m
      · exact mem_union_left _ (mem_Ico.mpr ⟨hb0, hbm⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hb, mem_Ico.mpr ⟨by omega, hU b hb⟩⟩)
    · rw [mem_union]
      exact fun h => h.elim (fun hb => hL hb) (fun hb => (mem_inter.mp hb).1)
  have hdis : Disjoint L B := by
    apply disjoint_left.mpr
    intro b hb hB
    exact (not_lt_of_ge (mem_Ico.mp (mem_inter.mp hB).2).1) (mem_Ico.mp hb).2
  have hG : G.card = m - 1 + B.card := by
    rw [hdecomp, card_union_of_disjoint hdis, Nat.card_Ico]
  have hI : I.card = m := by
    simp only [I, Nat.card_Ico]
    omega
  have hA : A.card = m - B.card := by
    rw [card_sdiff_of_subset inter_subset_right, hI]
  have hb : B.card ≤ m := hI ▸ card_mono (show B ⊆ I from inter_subset_right)
  have hcount : ewt G ≤ B.card * A.card := by
    rw [ewt_sum]
    conv_lhs => enter [1]; rw [hdecomp]
    rw [sum_union hdis]
    have hLsum : (∑ b ∈ L, (generatorsBelow G b).card) = 0 := by
      apply sum_eq_zero
      intro b hb
      simp [generatorsBelow_lower_empty hL (mem_Ico.mp hb).2]
    rw [hLsum, zero_add]
    calc
      (∑ b ∈ B, (generatorsBelow G b).card) ≤ ∑ b ∈ B, A.card := by
        apply sum_le_sum
        intro b hb
        apply card_mono
        intro j hj
        have ⟨hlt, hgen⟩ := mem_filter.mp hj
        have hge := positive_nongap_ge hL hgen.1 hgen.2.1
        have hjlt := mem_range.mp hlt
        have hb2 := (mem_Ico.mp (mem_inter.mp hb).2).2
        exact mem_sdiff.mpr ⟨mem_Ico.mpr ⟨hge, by omega⟩,
          fun hjB => hgen.2.1 (mem_inter.mp hjB).1⟩
      _ = _ := by simp
  rw [a_close]
  have hd : A.card + 2 * B.card = G.card + 1 := by omega
  rw [← hd]
  exact hcount.trans (by simpa [Nat.mul_comm] using area_bound A.card B.card)

private def witness (m q : ℕ) : Finset ℕ := Ico 1 m ∪ Ico (m + q) (2 * m)

private theorem witness_isGapSet (m q : ℕ) (hm : 0 < m) : IsGapSet (witness m q) := by
  constructor
  · simp [witness, mem_Ico, show ¬ m + q ≤ 0 by omega]
  · intro x y hx hy hxy
    have hL : Ico 1 m ⊆ witness m q := subset_union_left
    rcases eq_or_ne x 0 with rfl | hxn
    · exact hy (by simpa using hxy)
    rcases eq_or_ne y 0 with rfl | hyn
    · exact hx (by simpa using hxy)
    have hxm := positive_nongap_ge hL (Nat.pos_of_ne_zero hxn) hx
    have hym := positive_nongap_ge hL (Nat.pos_of_ne_zero hyn) hy
    simp only [witness, mem_union, mem_Ico] at hxy
    omega

private theorem witness_card (m q : ℕ) (hq : q ≤ m) :
    (witness m q).card = m - 1 + (m - q) := by
  have hdis : Disjoint (Ico 1 m) (Ico (m + q) (2 * m)) := by
    apply disjoint_left.mpr
    intro b hb hb'
    have := (mem_Ico.mp hb).2
    have := (mem_Ico.mp hb').1
    omega
  rw [witness, card_union_of_disjoint hdis, Nat.card_Ico, Nat.card_Ico]
  omega

private theorem witness_ewt (m q : ℕ) (hq : q ≤ m) :
    ewt (witness m q) = q * (m - q) := by
  classical
  have hL : Ico 1 m ⊆ witness m q := subset_union_left
  have hdis : Disjoint (Ico 1 m) (Ico (m + q) (2 * m)) := by
    apply disjoint_left.mpr
    intro b hb hb'
    have := (mem_Ico.mp hb).2
    have := (mem_Ico.mp hb').1
    omega
  rw [ewt_sum]
  conv_lhs => enter [1]; unfold witness
  rw [sum_union hdis]
  have hLsum : (∑ b ∈ Ico 1 m, (generatorsBelow (witness m q) b).card) = 0 := by
    apply sum_eq_zero
    intro b hb
    simp [generatorsBelow_lower_empty hL (mem_Ico.mp hb).2]
  rw [hLsum, zero_add]
  have hgen : ∀ b ∈ Ico (m + q) (2*m), generatorsBelow (witness m q) b = Ico m (m + q) := by
    intro b hb
    obtain ⟨hbl, hbu⟩ := mem_Ico.mp hb
    ext j
    change j ∈ (range b).filter (fun j => IsMinGen (witness m q) j) ↔ j ∈ Ico m (m + q)
    rw [mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨hj, hjg⟩
      have hge := positive_nongap_ge hL hjg.1 hjg.2.1
      refine ⟨hge, ?_⟩
      by_contra! hjm
      exact hjg.2.1 (mem_union_right _ (mem_Ico.mpr ⟨hjm, by omega⟩))
    · rintro ⟨hjl, hju⟩
      have hjG : j ∉ witness m q := by simp [witness, mem_Ico, not_lt_of_ge hjl, not_le_of_gt hju]
      refine ⟨by omega, by omega, hjG, ?_⟩
      rintro ⟨x, y, hx, hy, hxG, hyG, hxy⟩
      have hxm := positive_nongap_ge hL hx hxG
      have hym := positive_nongap_ge hL hy hyG
      omega
  calc
    (∑ b ∈ Ico (m + q) (2*m), (generatorsBelow (witness m q) b).card) =
        ∑ b ∈ Ico (m + q) (2*m), q := by
      apply sum_congr rfl
      intro b hb
      rw [hgen b hb]
      simp
    _ = _ := by
      simp only [sum_const, Nat.nsmul_eq_mul, Nat.card_Ico]
      rw [show 2 * m - (m + q) = m - q by omega, Nat.mul_comm]

private theorem attains (g : ℕ) : ∃ G : Finset ℕ,
    IsGapSet G ∧ G.card = g ∧ ewt G = a (g + 2) := by
  let t := (g + 3) / 4
  let m := g + 1 - t
  let q := g + 1 - 2 * t
  have ht : 4 * t ≤ g + 3 := by dsimp [t]; omega
  have hm : 0 < m := by dsimp only [m]; omega
  have hq : q ≤ m := by dsimp only [q, m]; omega
  have hqt : m - q = t := by dsimp only [m, q]; omega
  refine ⟨witness m q, witness_isGapSet m q hm, ?_, ?_⟩
  · rw [witness_card m q hq, hqt]
    dsimp only [m]
    omega
  · rw [witness_ewt m q hq, hqt, a_close]
    exact attaining_area g

private theorem exists_multiplicity (G : Finset ℕ) :
    ∃ m : ℕ, 0 < m ∧ m ∉ G ∧ Ico 1 m ⊆ G := by
  have hex : ∃ m : ℕ, 0 < m ∧ m ∉ G := by
    refine ⟨G.sup id + 1, by omega, fun hg => ?_⟩
    have h := Finset.le_sup (f := id) hg
    dsimp at h
    omega
  let m := Nat.find hex
  have hm := Nat.find_spec hex
  refine ⟨m, hm.1, hm.2, fun j hj => ?_⟩
  by_contra hjG
  exact (Nat.find_min hex (mem_Ico.mp hj).2) ⟨(mem_Ico.mp hj).1, hjG⟩

namespace UpperGapInversions

open Finset

private abbrev truncatedSums (m : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (range m).filter (fun k => ∃ a ∈ A, ∃ b ∈ A, k = a + b)

private abbrev inversionPairs (m : ℕ) (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  ((range m \ A) ×ˢ A).filter (fun p => p.1 < p.2)

/-- Charge each upper gap against nonzero lower nongaps, using inverted lower pairs or bounded
exception sets. This is the finite-set inequality for numerical semigroups of depth three. -/
private theorem gap_charge (m : ℕ) (A V : Finset ℕ) (_ha : A ⊆ range m) (hv : V ⊆ range m)
    (h0 : 0 ∈ A) (havoid : ∀ k ∈ V, ∀ a ∈ A, ∀ b ∈ A, k ≠ a + b) :
    V.card * A.card ≤ (inversionPairs m A).card +
      V.card * (truncatedSums m A \ A).card + V.card * V.card := by
  classical
  let s := V.card
  let u := A.card
  let X := truncatedSums m A \ A
  let D := inversionPairs m A
  change s * u ≤ D.card + s * X.card + s * s
  by_cases hs : s = 0
  · simp [hs]
  have hspos : 0 < s := Nat.pos_of_ne_zero hs
  by_cases hsu : s ≤ u
  swap
  · exact (Nat.mul_le_mul_left s (by omega : u ≤ s)).trans (by omega)
  let v : Fin s ↪o ℕ := V.orderEmbOfFin rfl
  let a : Fin u ↪o ℕ := A.orderEmbOfFin rfl
  let shift (j : Fin s) : Fin u := ⟨u - s + j.val, by have := j.isLt; omega⟩
  let r (j : Fin s) : ℕ := a (shift j)
  have hrmono : StrictMono r := fun j k hj => a.strictMono (show shift j < shift k by
    change u - s + j.val < u - s + k.val
    exact Nat.add_lt_add_left hj _)
  have hvmem (j : Fin s) : v j ∈ V := V.orderEmbOfFin_mem rfl j
  have hrmem (j : Fin s) : r j ∈ A := A.orderEmbOfFin_mem rfl (shift j)
  have hexr {j : Fin s} {k : ℕ} (hk : k ∈ A) (hl : r j < k) : ∃ i : Fin s, r i = k := by
    obtain ⟨i, hi⟩ : ∃ i : Fin u, a i = k := by
      change k ∈ Set.range a
      rw [show Set.range a = A from A.range_orderEmbOfFin rfl]
      exact hk
    have hh : shift j < i := a.strictMono.lt_iff_lt.mp (hi ▸ hl)
    let i' : Fin s := ⟨i.val - (u - s), by
      have h := i.isLt
      change u - s + j.val < i.val at hh
      omega⟩
    refine ⟨i', ?_⟩
    have he : shift i' = i := by
      apply Fin.ext
      change u - s + (i.val - (u - s)) = i.val
      change u - s + j.val < i.val at hh
      omega
    change a (shift i') = k
    rw [he, hi]
  let _ : Nonempty (Fin s) := ⟨⟨0, hspos⟩⟩
  let iv : ℕ → Fin s := Function.invFun v
  let ir : ℕ → Fin s := Function.invFun r
  have hiv (j : Fin s) : iv (v j) = j := Function.leftInverse_invFun v.injective j
  have hir (j : Fin s) : ir (r j) = j := Function.leftInverse_invFun hrmono.injective j
  have heiv {k : ℕ} (hk : k ∈ V) : v (iv k) = k := by
    have hk' : k ∈ Set.range v := by
      rw [show Set.range v = V from V.range_orderEmbOfFin rfl]
      exact hk
    exact Function.invFun_eq hk'
  have heir {j : Fin s} {k : ℕ} (hk : k ∈ A) (hl : r j < k) : r (ir k) = k :=
    Function.invFun_eq (hexr hk hl)
  have hvnot (j : Fin s) : v j ∉ A := fun h => by
    exact havoid (v j) (hvmem j) 0 h0 (v j) h (by simp)
  let S : Finset (Fin s × ℕ) := univ ×ˢ A.erase 0
  let T : Finset ((ℕ × ℕ) ⊕ ((Fin s × ℕ) ⊕ (Fin s × Fin s))) :=
    D.disjSum ((univ ×ˢ X).disjSum (univ : Finset (Fin s)).offDiag)
  let charge (p : Fin s × ℕ) : (ℕ × ℕ) ⊕ ((Fin s × ℕ) ⊕ (Fin s × Fin s)) :=
    if v p.1 < p.2 then Sum.inl (v p.1, p.2)
    else if r p.1 + p.2 ≤ v p.1 then
      if r p.1 + p.2 ∈ A then Sum.inr (Sum.inr (p.1, ir (r p.1 + p.2)))
      else Sum.inr (Sum.inl (p.1, r p.1 + p.2))
    else if v p.1 - p.2 ∈ V then Sum.inr (Sum.inr (p.1, iv (v p.1 - p.2)))
    else Sum.inl (v p.1 - p.2, r p.1)
  let recover : ((ℕ × ℕ) ⊕ ((Fin s × ℕ) ⊕ (Fin s × Fin s))) → Fin s × ℕ
    | Sum.inl (b, c) =>
      if b ∈ V then (iv b, c) else (ir c, v (ir c) - b)
    | Sum.inr (Sum.inl (j, b)) => (j, b - r j)
    | Sum.inr (Sum.inr (j, k)) =>
      if j < k then (j, r k - r j) else (j, v j - v k)
  have proof (j : Fin s) (b : ℕ) (hb0 : b ≠ 0) (hbA : b ∈ A) :
      charge (j, b) ∈ T ∧ recover (charge (j, b)) = (j, b) := by
    by_cases hd : v j < b
    · simp only [charge, if_pos hd, T, inl_mem_disjSum, recover,
        hvmem, if_true, hiv]
      exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hv (hvmem j), hvnot j⟩, hbA⟩, hd⟩, trivial⟩
    have hbv : b ≤ v j := by omega
    by_cases hl : r j + b ≤ v j
    · by_cases hm : r j + b ∈ A
      · have he := heir hm (by omega : r j < r j + b)
        have hj : j < ir (r j + b) := hrmono.lt_iff_lt.mp (by rw [he]; omega)
        simp only [charge, if_neg hd, if_pos hl, if_pos hm, T, inr_mem_disjSum,
          mem_offDiag, mem_univ, true_and, recover, if_pos hj, he]
        exact ⟨ne_of_lt hj, by simp⟩
      · have hbX : r j + b ∈ X := by
          apply mem_sdiff.mpr
          refine ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ⟨r j, hrmem j, b, hbA, rfl⟩⟩, hm⟩
          have hi := mem_range.mp (hv (hvmem j))
          omega
        simp only [charge, if_neg hd, if_pos hl, if_neg hm, T, inr_mem_disjSum,
          inl_mem_disjSum, mem_product, mem_univ, true_and, recover]
        exact ⟨hbX, by simp⟩
    · have hvb : v j - b < r j := by omega
      have hnot : v j - b ∉ A := fun hm =>
        havoid (v j) (hvmem j) (v j - b) hm b hbA (by omega)
      by_cases hm : v j - b ∈ V
      · have he := heiv hm
        have hj : iv (v j - b) < j := v.strictMono.lt_iff_lt.mp (by rw [he]; omega)
        simp only [charge, if_neg hd, if_neg hl, if_pos hm, T, inr_mem_disjSum,
          mem_offDiag, mem_univ, true_and, recover, if_neg (not_lt_of_ge hj.le)]
        refine ⟨ne_of_gt hj, ?_⟩
        simpa only [show v j - (v j - b) = b by omega] using
          congrArg (fun z => (j, v j - z)) he
      · have hlt : v j - b ∈ range m := by
          have hi := mem_range.mp (hv (hvmem j))
          exact mem_range.mpr (by omega)
        simp only [charge, if_neg hd, if_neg hl, if_neg hm, T, inl_mem_disjSum,
          recover, hir]
        exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hlt, hnot⟩, hrmem j⟩, hvb⟩,
          by congr 1; omega⟩
  have hproof (p : Fin s × ℕ) (hp : p ∈ S) :
      charge p ∈ T ∧ recover (charge p) = p := by
    obtain ⟨_, hp⟩ := mem_product.mp hp
    exact proof p.1 p.2 (mem_erase.mp hp).1 (mem_erase.mp hp).2
  have hc : S.card ≤ T.card := by
    refine card_le_card_of_injOn charge (fun p hp => (hproof p hp).1) ?_
    intro p hp q hq he
    rw [← (hproof p hp).2, ← (hproof q hq).2, he]
  have hh : s * (u - 1) ≤ D.card + (s * X.card + (s * s - s)) := by
    simpa only [S, T, card_product, card_erase_of_mem h0, card_univ, Fintype.card_fin,
      card_disjSum, offDiag_card] using hc
  have hu : 0 < u := card_pos.mpr ⟨0, h0⟩
  have hmul : s * u = s * (u - 1) + s := by
    conv_lhs => rw [show u = (u - 1) + 1 by omega]
    rw [Nat.mul_add, Nat.mul_one]
  have hss := Nat.le_mul_of_pos_right (n := s) hspos
  omega

end UpperGapInversions

private def DepthThreeGoal : Prop :=
  ∀ (G : Finset ℕ) (m : ℕ), IsGapSet G → 0 < m → m ∉ G → Ico 1 m ⊆ G →
    (∃ b ∈ G, 2 * m ≤ b) → (∀ b ∈ G, b < 3 * m) →
    a (G.card + 2) < m * (G.card + 1 - m) → ewt G ≤ a (G.card + 2)

open Finset OMA.S_oeis_a130519

private theorem middleGenerator {G : Finset ℕ} {m j : ℕ}
    (hL : Ico 1 m ⊆ G) (hj : m ≤ j) (hj' : j < 2 * m) (hn : j ∉ G) :
    IsMinGen G j := by
  refine ⟨by omega, hn, ?_⟩
  rintro ⟨x, y, hx, hy, hxG, hyG, hxy⟩
  have hxm := positive_nongap_ge hL hx hxG
  have hym := positive_nongap_ge hL hy hyG
  omega

private theorem countLowerPairs (A U : Finset ℕ) :
    ((U ×ˢ A).filter (fun p => p.2 < p.1)).card =
      ∑ j ∈ U, (A.filter (fun k => k < j)).card := by
  let P := (U ×ˢ A).filter (fun p => p.2 < p.1)
  change P.card = _
  have hmap : (P : Set (ℕ × ℕ)).MapsTo Prod.fst U := by
    intro p hp
    exact mem_coe.mpr (mem_product.mp (mem_filter.mp (mem_coe.mp hp)).1).1
  rw [card_eq_sum_card_fiberwise hmap]
  apply sum_congr rfl
  intro j hj
  have hfiber : P.filter (fun p => p.1 = j) = (A.filter (fun k => k < j)).image (fun k => (j, k)) := by
    ext p
    rcases p with ⟨i, k⟩
    simp only [P, mem_filter, mem_product, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨_, hk⟩, hki⟩, rfl⟩
      exact ⟨k, ⟨hk, hki⟩, rfl, rfl⟩
    · rintro ⟨b, ⟨hb, hbj⟩, rfl, rfl⟩
      exact ⟨⟨⟨hj, hb⟩, hbj⟩, rfl⟩
  rw [hfiber, card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he)]

/-- The clipped rectangle bound preserves the unused inversions in both residue layers. -/
private theorem prefix_rectangle (G : Finset ℕ) (m : ℕ) (hG : IsGapSet G)
    (hm : 0 < m) (_hmG : m ∉ G) (hL : Ico 1 m ⊆ G) :
    let A := (range m).filter (fun j => m + j ∉ G)
    let U := range m \ A
    let V := (range m).filter (fun j => 2 * m + j ∈ G)
    let T := (range m).filter (fun k => ∃ x ∈ A, ∃ y ∈ A, k = x + y)
    let W := range m \ (T ∪ V)
    let D₁ := ((U ×ˢ A).filter (fun p => p.1 < p.2)).card
    let D₂ := ((V ×ˢ W).filter (fun p => p.1 < p.2)).card
    A.card + V.card + 2 * U.card = (G.filter (fun b => b < 3 * m)).card + 1 ∧
    (∑ b ∈ G.filter (fun b => b < 3 * m), (generatorsBelow G b).card) + D₁ + D₂ ≤
      A.card * U.card + V.card * (A.card + W.card) := by
  classical
  dsimp only
  let K := G.filter (fun b => b < 3 * m)
  let L := Ico 1 m
  let A := (range m).filter (fun j => m + j ∉ G)
  let U := range m \ A
  let V := (range m).filter (fun j => 2 * m + j ∈ G)
  let T := (range m).filter (fun k => ∃ x ∈ A, ∃ y ∈ A, k = x + y)
  let W := range m \ (T ∪ V)
  let B := U.image (fun j => m + j)
  let C := V.image (fun j => 2 * m + j)
  let P := (U ×ˢ A).filter (fun p => p.2 < p.1)
  let D := (U ×ˢ A).filter (fun p => p.1 < p.2)
  let P₂ := ((V ×ˢ W).filter (fun p => p.2 < p.1)).card
  let D₂ := ((V ×ˢ W).filter (fun p => p.1 < p.2)).card
  change A.card + V.card + 2 * U.card = K.card + 1 ∧
    (∑ b ∈ K, (generatorsBelow G b).card) + D.card + D₂ ≤
      A.card * U.card + V.card * (A.card + W.card)
  have hA : A ⊆ range m := filter_subset _ _
  have hV : V ⊆ range m := filter_subset _ _
  have hU {j : ℕ} : j ∈ U ↔ j < m ∧ m + j ∈ G := by
    simp only [U, A, mem_sdiff, mem_filter, mem_range]
    tauto
  have hpart : K = L ∪ B ∪ C := by
    ext b
    constructor
    · intro hb
      obtain ⟨hb, hlt⟩ := mem_filter.mp hb
      have hb0 : 0 < b := Nat.pos_of_ne_zero fun he => hG.1 (he ▸ hb)
      by_cases hbm : b < m
      · exact mem_union_left _ (mem_union_left _ (mem_Ico.mpr ⟨hb0, hbm⟩))
      by_cases hb2 : b < 2 * m
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
          ⟨b - m, hU.mpr ⟨by omega, by simpa only [show m + (b - m) = b by omega] using hb⟩,
            by omega⟩))
      · exact mem_union_right _ (mem_image.mpr ⟨b - 2 * m, mem_filter.mpr
          ⟨mem_range.mpr (by omega), by simpa only [show 2 * m + (b - 2 * m) = b by omega] using hb⟩,
            by omega⟩)
    · simp only [L, B, C, mem_union, mem_image]
      rintro ((h | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
      · exact mem_filter.mpr ⟨hL h, by have := (mem_Ico.mp h).2; omega⟩
      · exact mem_filter.mpr ⟨(hU.mp hj).2, by have := (hU.mp hj).1; omega⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp hj).2, by have := mem_range.mp (hV hj); omega⟩
  have hdisLB : Disjoint L B := disjoint_left.mpr fun b hb hb' => by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb'
    have hlt := (mem_Ico.mp hb).2
    omega
  have hdisABC : Disjoint (L ∪ B) C := disjoint_left.mpr fun b hb hb' => by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb'
    rcases mem_union.mp hb with h | h
    · have hlt := (mem_Ico.mp h).2
      omega
    · obtain ⟨i, hi, he⟩ := mem_image.mp h
      have hlt := (hU.mp hi).1
      omega
  have hgenus : A.card + V.card + 2 * U.card = K.card + 1 := by
    suffices hcount : K.card = m - 1 + U.card + V.card by
      have hsum : U.card + A.card = m := by
        simpa only [U, card_range] using card_sdiff_add_card_eq_card hA
      omega
    rw [hpart, card_union_of_disjoint hdisABC, card_union_of_disjoint hdisLB,
      card_image_of_injective _ (fun _ _ he => Nat.add_left_cancel he),
      card_image_of_injective _ (fun _ _ he => Nat.add_left_cancel he), Nat.card_Ico]
  have hmid (j : ℕ) (hj : j ∈ U) :
      generatorsBelow G (m + j) = (A.filter (fun k => k < j)).image (fun k => m + k) := by
    ext b
    constructor
    · intro hb
      obtain ⟨hlt, hg⟩ := mem_filter.mp hb
      have hbm := positive_nongap_ge hL hg.1 hg.2.1
      have hlt' := mem_range.mp hlt
      have hj' := (hU.mp hj).1
      have he : m + (b - m) = b := by omega
      exact mem_image.mpr ⟨b - m, mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), he.symm ▸ hg.2.1⟩, by omega⟩, he⟩
    · intro hb
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hb
      obtain ⟨hk, hkj⟩ := mem_filter.mp hk
      have hkm := mem_range.mp (hA hk)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),
        middleGenerator hL (by omega) (by omega) (mem_filter.mp hk).2⟩
  have hupp (j : ℕ) (hj : j ∈ V) :
      (generatorsBelow G (2 * m + j)).card ≤ A.card + (W.filter (fun k => k < j)).card := by
    calc
      _ ≤ ((A.image (fun k => m + k)) ∪ ((W.filter (fun k => k < j)).image (fun k => 2 * m + k))).card := by
        apply card_mono
        intro b hb
        obtain ⟨hlt, hg⟩ := mem_filter.mp hb
        have hbm := positive_nongap_ge hL hg.1 hg.2.1
        have hb3 := mem_range.mp hlt
        have hj' := mem_range.mp (hV hj)
        by_cases hb2 : b < 2 * m
        · have he : m + (b - m) = b := by omega
          exact mem_union_left _ (mem_image.mpr ⟨b - m, mem_filter.mpr
            ⟨mem_range.mpr (by omega), he.symm ▸ hg.2.1⟩, he⟩)
        · let k := b - 2 * m
          have he : 2 * m + k = b := by dsimp [k]; omega
          have hk : k < m := by dsimp [k]; omega
          have hkV : k ∉ V := fun hv => hg.2.1 (he ▸ (mem_filter.mp hv).2)
          have hkT : k ∉ T := by
            intro ht
            obtain ⟨x, hx, y, hy, hkxy⟩ := (mem_filter.mp ht).2
            exact hg.2.2 ⟨m + x, m + y, by omega, by omega,
              (mem_filter.mp hx).2, (mem_filter.mp hy).2, by omega⟩
          exact mem_union_right _ (mem_image.mpr ⟨k, mem_filter.mpr
            ⟨mem_sdiff.mpr ⟨mem_range.mpr hk, fun h => (mem_union.mp h).elim hkT hkV⟩,
              by omega⟩, he⟩)
      _ ≤ A.card + (W.filter (fun k => k < j)).card := (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have hmidTotal : (∑ j ∈ U, (generatorsBelow G (m + j)).card) = P.card := by
    rw [countLowerPairs A U]
    apply sum_congr rfl
    intro j hj
    rw [hmid j hj, card_image_of_injective _ (fun _ _ he => Nat.add_left_cancel he)]
  have hcount : (∑ b ∈ K, (generatorsBelow G b).card) ≤ P.card + V.card * A.card + P₂ := by
    have hs : (∑ b ∈ K, (generatorsBelow G b).card) =
        (∑ j ∈ U, (generatorsBelow G (m + j)).card) +
          ∑ j ∈ V, (generatorsBelow G (2 * m + j)).card := by
      conv_lhs => enter [1]; rw [hpart]
      rw [sum_union hdisABC, sum_union hdisLB]
      have hzero : (∑ b ∈ L, (generatorsBelow G b).card) = 0 := by
        apply sum_eq_zero
        intro b hb
        rw [generatorsBelow_lower_empty hL (mem_Ico.mp hb).2, card_empty]
      rw [hzero, zero_add]
      unfold B C
      rw [sum_image (fun _ _ _ _ he => Nat.add_left_cancel he),
        sum_image (fun _ _ _ _ he => Nat.add_left_cancel he)]
    rw [hs, hmidTotal, Nat.add_assoc]
    apply Nat.add_le_add_left
    refine (sum_le_sum hupp).trans_eq ?_
    rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul]
    unfold P₂
    rw [countLowerPairs W V]
  have hP₂D₂ : P₂ + D₂ = V.card * W.card := by
    have he : (V ×ˢ W).filter (fun p => p.1 < p.2) =
        (V ×ˢ W).filter (fun p => ¬ p.2 < p.1) := by
      ext p
      rcases p with ⟨j, k⟩
      simp only [mem_filter, mem_product]
      constructor
      · rintro ⟨h, hlt⟩
        exact ⟨h, by omega⟩
      · rintro ⟨⟨hj, hk⟩, hlt⟩
        have hne : j ≠ k := fun hjk => (mem_sdiff.mp hk).2 (mem_union_right _ (hjk ▸ hj))
        exact ⟨⟨hj, hk⟩, by omega⟩
    unfold P₂ D₂
    rw [he, card_filter_add_card_filter_not, card_product]
  have hPD : P.card + D.card = A.card * U.card := by
    have hD : D = (U ×ˢ A).filter (fun p => ¬ p.2 < p.1) := by
      ext p
      rcases p with ⟨j, k⟩
      simp only [D, mem_filter, mem_product]
      constructor
      · rintro ⟨h, hlt⟩
        exact ⟨h, by omega⟩
      · rintro ⟨⟨hj, hk⟩, hlt⟩
        have hne : j ≠ k := fun he => (mem_sdiff.mp hj).2 (he.symm ▸ hk)
        exact ⟨⟨hj, hk⟩, by omega⟩
    rw [hD]
    unfold P
    rw [card_filter_add_card_filter_not, card_product, Nat.mul_comm]
  refine ⟨hgenus, ?_⟩
  rw [Nat.mul_add]
  omega

/-- The depth-three target follows from the indicated inequality on the two residue layers. -/
private theorem depth_three_of_charging
    (charging : ∀ (m : ℕ) (A V : Finset ℕ), A ⊆ range m → V ⊆ range m → 0 ∈ A →
      (∀ v ∈ V, ∀ x ∈ A, ∀ y ∈ A, v ≠ x + y) →
      V.card * A.card ≤ (((range m \ A) ×ˢ A).filter (fun p => p.1 < p.2)).card +
        V.card * (((range m).filter (fun k => ∃ x ∈ A, ∃ y ∈ A, k = x + y)) \ A).card +
        V.card * V.card) : DepthThreeGoal := by
  classical
  intro G m hG hm hmG hL _ hBelow _
  let A := (range m).filter (fun j => m + j ∉ G)
  let U := range m \ A
  let V := (range m).filter (fun j => 2 * m + j ∈ G)
  let T := (range m).filter (fun k => ∃ x ∈ A, ∃ y ∈ A, k = x + y)
  let X := T \ A
  let W := range m \ (T ∪ V)
  let D := (U ×ˢ A).filter (fun p => p.1 < p.2)
  have hA : A ⊆ range m := filter_subset _ _
  have hV : V ⊆ range m := filter_subset _ _
  have hT : T ⊆ range m := filter_subset _ _
  have h0A : 0 ∈ A := mem_filter.mpr ⟨mem_range.mpr hm, by simpa using hmG⟩
  have hAT : A ⊆ T := fun j hj => mem_filter.mpr ⟨hA hj, 0, h0A, j, hj, by simp⟩
  have havoid (v : ℕ) (hv : v ∈ V) (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ A) :
      v ≠ x + y := by
    intro he
    have hn := hG.2 (m + x) (m + y) (mem_filter.mp hx).2 (mem_filter.mp hy).2
    apply hn
    rw [show m + x + (m + y) = 2 * m + v by omega]
    exact (mem_filter.mp hv).2
  have hdisTV : Disjoint T V := disjoint_left.mpr fun v hv hv' => by
    obtain ⟨x, hx, y, hy, he⟩ := (mem_filter.mp hv).2
    exact havoid v hv' x hx y hy he
  have hW : W.card + X.card + V.card = U.card := by
    have h1 := card_sdiff_add_card_eq_card hAT
    have h2 := card_sdiff_add_card_eq_card (union_subset hT hV)
    have h3 := card_sdiff_add_card_eq_card hA
    rw [card_union_of_disjoint hdisTV, card_range] at h2
    rw [card_range] at h3
    change X.card + A.card = T.card at h1
    change W.card + (T.card + V.card) = m at h2
    change U.card + A.card = m at h3
    omega
  have hK : G.filter (fun b => b < 3 * m) = G := filter_eq_self.mpr hBelow
  obtain ⟨hgenus, hraw⟩ := prefix_rectangle G m hG hm hmG hL
  rw [hK] at hgenus hraw
  rw [← ewt_sum] at hraw
  have hcharging : V.card * A.card ≤ D.card + V.card * X.card + V.card * V.card :=
    charging m A V hA hV h0A havoid
  have hmul : V.card * U.card = V.card * W.card + V.card * X.card + V.card * V.card := by
    rw [← hW, Nat.mul_add, Nat.mul_add]
  change A.card + V.card + 2 * U.card = G.card + 1 at hgenus
  change ewt G + D.card + _ ≤ A.card * U.card + V.card * (A.card + W.card) at hraw
  have htotal : ewt G ≤ (A.card + V.card) * U.card := by
    rw [Nat.add_mul]
    rw [Nat.mul_add] at hraw
    omega
  rw [a_close, ← hgenus]
  exact htotal.trans (area_bound _ _)

end OMA.R_oeis_a130519_R1

/-! A gap at least three times the multiplicity forces density at most one half
in the first residue layer. -/

namespace EffectiveWeightDeepGap

open Finset OMA.S_oeis_a130519

private theorem first_layer_at_most_half (G : Finset ℕ) (hG : IsGapSet G) {m g : ℕ}
    (hm : 0 < m) (hmG : m ∉ G) (hg : g ∈ G) (deep : 3 * m ≤ g) :
    2 * ((range m).filter (fun j => m + j ∉ G)).card ≤ m := by
  classical
  let A := (range m).filter fun j => m + j ∉ G
  let v := g % m
  let reflect (j : ℕ) : ℕ := if j ≤ v then v - j else v + m - j
  have vlt : v < m := Nat.mod_lt _ hm
  have third : 3 ≤ g / m := (Nat.le_div_iff_mul_le hm).mpr deep
  have representation : m * (g / m) + v = g := by
    have h := Nat.mod_add_div g m
    dsimp [v]
    omega
  have multiples (k : ℕ) : m * k ∉ G := by
    induction k with
    | zero => simpa using hG.1
    | succ k ih => rw [Nat.mul_succ]; exact hG.2 _ _ ih hmG
  have reflected_range : A.image reflect ⊆ range m := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have bound := mem_range.mp (mem_filter.mp hj).1
    apply mem_range.mpr
    by_cases h : j ≤ v
    · simp only [reflect, if_pos h]
      omega
    · simp only [reflect, if_neg h]
      omega
  have injective : Set.InjOn reflect A := by
    intro a ha b hb eq
    have ha' := mem_range.mp (mem_filter.mp ha).1
    have hb' := mem_range.mp (mem_filter.mp hb).1
    by_cases h1 : a ≤ v
    · by_cases h2 : b ≤ v
      · simp only [reflect, if_pos h1, if_pos h2] at eq
        omega
      · simp only [reflect, if_pos h1, if_neg h2] at eq
        omega
    · by_cases h2 : b ≤ v
      · simp only [reflect, if_neg h1, if_pos h2] at eq
        omega
      · simp only [reflect, if_neg h1, if_neg h2] at eq
        omega
  have apart : Disjoint A (A.image reflect) := by
    refine disjoint_left.mpr fun x hx himage => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp himage
    have jb := mem_range.mp (mem_filter.mp hj).1
    have first := (mem_filter.mp hj).2
    have second := (mem_filter.mp hx).2
    have add := hG.2 _ _ first second
    have fill (layer : ℕ) (next : layer ≤ g / m)
        (eq : (m + j) + (m + reflect j) = m * layer + v) : False := by
      rw [eq] at add
      apply hG.2 _ _ (multiples (g / m - layer)) add
      rw [← Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel next, representation]
      exact hg
    by_cases h : j ≤ v
    · apply fill 2 (by omega)
      simp only [reflect, if_pos h, Nat.mul_succ, Nat.mul_zero, zero_add]
      omega
    · apply fill 3 third
      simp only [reflect, if_neg h, Nat.mul_succ, Nat.mul_zero, zero_add]
      omega
  have within : A ∪ A.image reflect ⊆ range m :=
    union_subset (filter_subset _ _) reflected_range
  have size := card_le_card within
  rw [card_union_of_disjoint apart, card_image_of_injOn injective, card_range] at size
  change 2 * A.card ≤ m
  omega

end EffectiveWeightDeepGap

namespace EffectiveWeightDepthFour

private theorem charge_arithmetic {u x s r d₁ d₂ : ℕ} (hr : r ≤ s)
    (hinversions : (u - x) * (u - x - 1) ≤ 2 * d₁)
    (hreflect : r * u ≤ r * s + r * x + d₂) :
    (s + r) * u ≤ d₁ + d₂ + (s + r) * x + s * s + r * r := by
  by_cases hux : u ≤ x
  · have h := Nat.mul_le_mul_left (s + r) hux
    omega
  let a := u - x
  have hsum : u = a + x := by dsimp [a]; omega
  have posa : 0 < a := by dsimp [a]; omega
  have hprev : a = (a - 1) + 1 := by omega
  have triangle : (a : ℤ) * (a - 1) ≤ 2 * (d₁ : ℤ) := by
    change a * (a - 1) ≤ 2 * d₁ at hinversions
    have h := (show (a : ℤ) * ((a - 1 : ℕ) : ℤ) ≤ 2 * (d₁ : ℤ) by exact_mod_cast hinversions)
    rwa [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one] at h
  have reflected : r * a ≤ r * s + d₂ := by
    rw [hsum, Nat.mul_add] at hreflect
    omega
  rw [hsum, Nat.mul_add, Nat.add_mul s r a]
  suffices margin : s * a + r * a ≤ d₁ + d₂ + s * s + r * r by omega
  by_cases has : a ≤ s
  · have first : s * a ≤ s * s := Nat.mul_le_mul_left s has
    have second : r * a ≤ d₁ + r * r := by
      by_cases ha : a = 1
      · rw [ha, mul_one]
        cases r with
        | zero => omega
        | succ r =>
          have h := Nat.mul_le_mul_left (r + 1) (show 1 ≤ r + 1 by omega)
          rw [mul_one] at h
          omega
      have twice : (2 : ℤ) ≤ a := by omega
      have h₁ := sq_nonneg (2 * (r : ℤ) - a)
      have h₂ := mul_nonneg (show (0 : ℤ) ≤ a by omega) (sub_nonneg.mpr twice)
      exact_mod_cast (show (r : ℤ) * a ≤ d₁ + (r : ℤ) * r by nlinarith)
    omega
  · have enough : s * a + r * s ≤ d₁ + s * s + r * r := by
      by_cases ha : a < 3
      · have hs : s < a := by omega
        have htriangle : a * (a - 1) ≤ 2 * d₁ := hinversions
        interval_cases a <;> interval_cases s <;> interval_cases r <;> norm_num at * <;> omega
      have thrice : (3 : ℤ) ≤ a := by omega
      have h₁ := sq_nonneg (2 * (a : ℤ) - 3 * s)
      have h₂ := sq_nonneg ((s : ℤ) - 2 * r)
      have h₃ := mul_nonneg (show (0 : ℤ) ≤ a by omega) (sub_nonneg.mpr thrice)
      exact_mod_cast (show (s : ℤ) * a + (r : ℤ) * s ≤ d₁ + (s : ℤ) * s + (r : ℤ) * r by
        nlinarith)
    omega

end EffectiveWeightDepthFour

namespace PrefixInversion

open Finset

private theorem prefix_step (A : Finset ℕ) (k : ℕ) :
    (A.filter (fun a => a < k + 1)).card =
      (A.filter (fun a => a < k)).card + if k ∈ A then 1 else 0 := by
  classical
  let P := A.filter (fun a => a < k)
  by_cases hk : k ∈ A
  · have eq : A.filter (fun a => a < k + 1) = insert k P := by
      ext a
      simp only [P, mem_filter, mem_insert]
      by_cases he : a = k
      · subst a
        simp [hk]
      · have iff₀ : a < k + 1 ↔ a < k := by omega
        simp [he, iff₀]
    have hnot : k ∉ P := by simp [P]
    rw [eq, if_pos hk, card_insert_of_notMem hnot]
  · have eq : A.filter (fun a => a < k + 1) = P := by
      ext a
      simp only [P, mem_filter]
      by_cases he : a = k
      · subst a
        simp [hk]
      · have iff₀ : a < k + 1 ↔ a < k := by omega
        simp [iff₀]
    rw [eq, if_neg hk, Nat.add_zero]

private theorem sum_of_dense_prefix (A : Finset ℕ) {k : ℕ}
    (h : k + 1 < 2 * (A.filter (fun a => a < k)).card) :
    ∃ a ∈ A, ∃ b ∈ A, k = a + b := by
  classical
  let P := A.filter (fun a => a < k)
  let Q := P.image (fun a => k - a)
  have hinj : Set.InjOn (fun a => k - a) P := by
    intro a ha b hb he
    have hka := (mem_filter.mp (mem_coe.mp ha)).2
    have hkb := (mem_filter.mp (mem_coe.mp hb)).2
    change k - a = k - b at he
    omega
  have hs : P ∪ Q ⊆ range (k + 1) := by
    intro a ha
    rcases mem_union.mp ha with hm | hm
    · exact mem_range.mpr ((mem_filter.mp hm).2.trans (Nat.lt_succ_self k))
    · obtain ⟨b, _, rfl⟩ := mem_image.mp hm
      exact mem_range.mpr (by omega)
  by_contra hn
  have hd : Disjoint P Q := disjoint_left.mpr fun a ha ha' => by
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha'
    obtain ⟨hbA, hbK⟩ := mem_filter.mp hb
    exact hn ⟨k - b, (mem_filter.mp ha).1, b, hbA, by omega⟩
  have hc := card_le_card hs
  rw [card_union_of_disjoint hd, card_image_of_injOn hinj, card_range] at hc
  change k + 1 < 2 * P.card at h
  omega

/-- From a dense prefix, each step that drops the excess density contributes a new sum. -/
private theorem prefix_bound (m : ℕ) (A : Finset ℕ) (hA : A ⊆ range m) (half : 2 * A.card ≤ m)
    {k : ℕ} (hk : k ≤ m) :
    let T := (range m).filter (fun j => ∃ a ∈ A, ∃ b ∈ A, j = a + b)
    let X := T \ A
    2 * (A.filter (fun a => a < k)).card ≤
      k + (X.filter (fun a => k ≤ a)).card + 1 := by
  classical
  let T := (range m).filter (fun j => ∃ a ∈ A, ∃ b ∈ A, j = a + b)
  let X := T \ A
  change 2 * (A.filter (fun a => a < k)).card ≤ k + (X.filter (fun a => k ≤ a)).card + 1
  refine Nat.decreasingInduction (motive := fun k _ =>
    2 * (A.filter (fun a => a < k)).card ≤ k + (X.filter (fun a => k ≤ a)).card + 1)
    ?_ ?_ hk
  · intro n hn ih
    have asucc := prefix_step A n
    have xsucc := prefix_step X n
    have xcut₁ := card_filter_add_card_filter_not (s := X) (fun a => a < n)
    have xcut₂ := card_filter_add_card_filter_not (s := X) (fun a => a < n + 1)
    simp only [not_lt] at xcut₁ xcut₂
    by_cases hnA : n ∈ A
    · have hnX : n ∉ X := fun h => (mem_sdiff.mp h).2 hnA
      rw [if_pos hnA] at asucc
      rw [if_neg hnX] at xsucc
      omega
    · by_cases small : 2 * (A.filter (fun a => a < n)).card ≤ n + 1
      · omega
      · have hnX : n ∈ X := mem_sdiff.mpr
          ⟨mem_filter.mpr ⟨mem_range.mpr hn, sum_of_dense_prefix A (by omega)⟩, hnA⟩
        rw [if_neg hnA] at asucc
        rw [if_pos hnX] at xsucc
        omega
  · have he : A.filter (fun a => a < m) = A :=
      filter_eq_self.mpr fun a ha => mem_range.mp (hA ha)
    rw [he]
    omega

private theorem inversion_sum (A U : Finset ℕ) :
    ((U ×ˢ A).filter (fun p => p.1 < p.2)).card =
      ∑ a ∈ A, (U.filter (fun j => j < a)).card := by
  let I := (U ×ˢ A).filter (fun p => p.1 < p.2)
  change I.card = _
  have hmap : (I : Set (ℕ × ℕ)).MapsTo Prod.snd A := by
    intro p hp
    exact mem_coe.mpr (mem_product.mp (mem_filter.mp (mem_coe.mp hp)).1).2
  rw [card_eq_sum_card_fiberwise hmap]
  apply sum_congr rfl
  intro a ha
  have hfiber : I.filter (fun p => p.2 = a) = (U.filter (· < a)).image (fun j => (j, a)) := by
    ext p
    rcases p with ⟨i, j⟩
    simp only [I, mem_filter, mem_product, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hi, _⟩, hij⟩, rfl⟩
      exact ⟨i, ⟨hi, hij⟩, rfl, rfl⟩
    · rintro ⟨b, ⟨hb, hba⟩, rfl, rfl⟩
      exact ⟨⟨⟨hb, ha⟩, hba⟩, rfl⟩
  rw [hfiber, card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he)]

private theorem sum_tsub_range (u x : ℕ) :
    (∑ j ∈ range u, (j - x)) * 2 = (u - x) * (u - x - 1) := by
  by_cases h : x ≤ u
  · have e : u = x + (u - x) := by omega
    conv_lhs => rw [e]
    rw [sum_range_add]
    have hz : (∑ j ∈ range x, (j - x)) = 0 :=
      sum_eq_zero (fun j hj => Nat.sub_eq_zero_of_le (mem_range.mp hj).le)
    rw [hz, zero_add]
    simp only [Nat.add_sub_cancel_left, sum_range_id_mul_two]
  · have hz : (∑ j ∈ range u, (j - x)) = 0 :=
      sum_eq_zero (fun j hj => Nat.sub_eq_zero_of_le (by have := mem_range.mp hj; omega))
    rw [hz, Nat.sub_eq_zero_of_le (by omega : u ≤ x)]

/-- If the first layer has density at most one half, its deficits contribute at least
the triangular number of the first-layer count minus the new truncated sums. -/
private theorem triangular (m : ℕ) (A : Finset ℕ) (hA : A ⊆ range m) (half : 2 * A.card ≤ m) :
    let T := (range m).filter (fun j => ∃ a ∈ A, ∃ b ∈ A, j = a + b)
    let X := T \ A
    let D := ((range m \ A) ×ˢ A).filter (fun p => p.1 < p.2)
    (A.card - X.card) * (A.card - X.card - 1) ≤ 2 * D.card := by
  classical
  let T := (range m).filter (fun j => ∃ a ∈ A, ∃ b ∈ A, j = a + b)
  let X := T \ A
  let U := range m \ A
  let D := (U ×ˢ A).filter (fun p => p.1 < p.2)
  change (A.card - X.card) * (A.card - X.card - 1) ≤ 2 * D.card
  let a : Fin A.card ↪o ℕ := A.orderEmbOfFin rfl
  have card_le (i : Fin A.card) : i.val - X.card ≤ (U.filter (fun k => k < a i)).card := by
    have hiA : a i ∈ A := A.orderEmbOfFin_mem rfl i
    have him : a i < m := mem_range.mp (hA hiA)
    have elts : A.filter (fun k => k < a i) = (Iio i).image a := by
      ext k
      constructor
      · intro hk
        obtain ⟨hkA, hlt⟩ := mem_filter.mp hk
        have he : k ∈ Set.range a := by
          rw [show Set.range a = A from A.range_orderEmbOfFin rfl]
          exact hkA
        obtain ⟨l, rfl⟩ := he
        exact mem_image.mpr ⟨l, mem_Iio.mpr (a.lt_iff_lt.mp hlt), rfl⟩
      · intro hk
        obtain ⟨l, hl, rfl⟩ := mem_image.mp hk
        exact mem_filter.mpr ⟨A.orderEmbOfFin_mem rfl l, a.strictMono (mem_Iio.mp hl)⟩
    have hcard : (A.filter (fun k => k < a i)).card = i.val := by
      rw [elts, card_image_of_injective _ a.injective, Fin.card_Iio]
    have hsucc := prefix_step A (a i)
    rw [if_pos hiA, hcard] at hsucc
    have hn := prefix_bound m A hA half (Nat.succ_le_of_lt him)
    change 2 * (A.filter (fun k => k < a i + 1)).card ≤
      a i + 1 + (X.filter (fun k => a i + 1 ≤ k)).card + 1 at hn
    have ht := card_filter_le X (fun k => a i + 1 ≤ k)
    have hu : U.filter (fun k => k < a i) = range (a i) \ A.filter (fun k => k < a i) := by
      ext k
      simp only [U, mem_filter, mem_sdiff, mem_range]
      constructor <;> rintro ⟨h₁, h₂⟩
      · exact ⟨h₂, fun h => h₁.2 h.1⟩
      · exact ⟨⟨h₁.trans him, fun hk => h₂ ⟨hk, h₁⟩⟩, h₁⟩
    have hh := card_sdiff_add_card_eq_card
      (show A.filter (fun k => k < a i) ⊆ range (a i) from fun _ h =>
        mem_range.mpr (mem_filter.mp h).2)
    rw [← hu, card_range, hcard] at hh
    omega
  have sum_le : (∑ i : Fin A.card, (i.val - X.card)) ≤ D.card := by
    calc
      _ ≤ ∑ i : Fin A.card, (U.filter (fun k => k < a i)).card :=
        sum_le_sum (fun i _ => card_le i)
      _ = ∑ j ∈ (univ.image a), (U.filter (fun k => k < j)).card := by
        rw [sum_image (fun _ _ _ _ he => a.injective he)]
      _ = D.card := by
        rw [show univ.image a = A from A.image_orderEmbOfFin_univ rfl]
        exact (inversion_sum A U).symm
  rw [Fin.sum_univ_eq_sum_range (fun j => j - X.card)] at sum_le
  have htriangle := sum_tsub_range A.card X.card
  omega

end PrefixInversion

namespace EffectiveWeightLayerReflection

open Finset OMA.S_oeis_a130519

/-- Reflection about a gap in layer j+2 puts first-layer nongaps in layer j
gaps. Those that are not gaps in layer j+1 give ordered inversions in that layer. -/
private theorem penultimate_reflection (G : Finset ℕ) (m j : ℕ) (hG : IsGapSet G)
    (hmG : m ∉ G) :
    let A := (range m).filter (fun a => m + a ∉ G)
    let P := (range m).filter (fun p => j * m + p ∈ G)
    let S := (range m).filter (fun s => (j + 1) * m + s ∈ G)
    let R := (range m).filter (fun r => (j + 2) * m + r ∈ G)
    (R.Nonempty → A.card ≤ P.card) ∧
      R.card * A.card ≤ R.card * S.card + ((S ×ˢ (P \ S)).filter (fun q => q.1 < q.2)).card := by
  classical
  let A := (range m).filter (fun a => m + a ∉ G)
  let gaps (k : ℕ) := (range m).filter (fun r => k * m + r ∈ G)
  let P := gaps j
  let S := gaps (j + 1)
  let R := gaps (j + 2)
  let D := (S ×ˢ (P \ S)).filter (fun q => q.1 < q.2)
  change (R.Nonempty → A.card ≤ P.card) ∧ R.card * A.card ≤ R.card * S.card + D.card
  have nested (k : ℕ) : gaps (k + 1) ⊆ gaps k := by
    intro r hr
    obtain ⟨hr, hgap⟩ := mem_filter.mp hr
    refine mem_filter.mpr ⟨hr, ?_⟩
    by_contra hn
    have he : (k + 1) * m + r = m + (k * m + r) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact (hG.2 _ _ hmG hn) (he ▸ hgap)
  have hSP : S ⊆ P := nested j
  have hRS : R ⊆ S := nested (j + 1)
  let reflect (z a : ℕ) : ℕ := if a ≤ z then z - a else z + m - a
  have reflect_inj (z : ℕ) : Set.InjOn (reflect z) A := by
    intro a ha b hb he
    have ham := mem_range.mp (mem_filter.mp (mem_coe.mp ha)).1
    have hbm := mem_range.mp (mem_filter.mp (mem_coe.mp hb)).1
    unfold reflect at he
    split_ifs at he <;> omega
  have member {z a : ℕ} (hz : z ∈ R) (ha : a ∈ A) :
      reflect z a ∈ P ∧ (a ≤ z → reflect z a ∈ S) ∧ (z < a → z < reflect z a) := by
    obtain ⟨hzr, hzg⟩ := mem_filter.mp hz
    obtain ⟨har, hag⟩ := mem_filter.mp ha
    have hzm := mem_range.mp hzr
    have ham := mem_range.mp har
    by_cases h : a ≤ z
    · have hS : reflect z a ∈ S := by
        refine mem_filter.mpr ⟨mem_range.mpr (by simp [reflect, h]; omega), ?_⟩
        by_contra hn
        have he : (j + 2) * m + z = (m + a) + ((j + 1) * m + reflect z a) := by
          simp only [Nat.add_mul, Nat.one_mul, reflect, if_pos h]
          omega
        exact (hG.2 _ _ hag hn) (he ▸ hzg)
      exact ⟨hSP hS, fun _ => hS, fun h' => (not_lt_of_ge h h').elim⟩
    · have hP : reflect z a ∈ P := by
        refine mem_filter.mpr ⟨mem_range.mpr (by simp [reflect, h]; omega), ?_⟩
        by_contra hn
        have he : (j + 2) * m + z = (m + a) + (j * m + reflect z a) := by
          simp only [Nat.add_mul, reflect, if_neg h]
          omega
        exact (hG.2 _ _ hag hn) (he ▸ hzg)
      exact ⟨hP, fun h' => (h h').elim, fun _ => by simp [reflect, h]; omega⟩
  constructor
  · rintro ⟨z, hz⟩
    exact card_le_card_of_injOn (reflect z) (fun a ha => (member hz ha).1) (reflect_inj z)
  · let pack (p : ℕ × ℕ) : (ℕ × ℕ) ⊕ (ℕ × ℕ) :=
      let b := reflect p.1 p.2
      if b ∈ S then Sum.inl (p.1, b) else Sum.inr (p.1, b)
    let target := (R ×ˢ S).disjSum D
    have hpack : ∀ p ∈ R ×ˢ A, pack p ∈ target := by
      rintro ⟨z, a⟩ hp
      obtain ⟨hz, ha⟩ := mem_product.mp hp
      obtain ⟨hP, hS, hGT⟩ := member hz ha
      by_cases hb : reflect z a ∈ S
      · simpa only [pack, target, if_pos hb, inl_mem_disjSum, mem_product]
          using And.intro hz hb
      · have hza : z < a := by
          by_contra! h
          exact hb (hS h)
        have hp' : (z, reflect z a) ∈ D :=
          mem_filter.mpr ⟨mem_product.mpr ⟨hRS hz, mem_sdiff.mpr ⟨hP, hb⟩⟩, hGT hza⟩
        simpa only [pack, target, if_neg hb, inr_mem_disjSum] using hp'
    let unpack : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ℕ × ℕ := Sum.elim id id
    have hp (p : ℕ × ℕ) : unpack (pack p) = (p.1, reflect p.1 p.2) := by
      unfold pack
      dsimp only
      split_ifs <;> rfl
    have hinj : Set.InjOn pack (R ×ˢ A : Finset (ℕ × ℕ)) := by
      rintro ⟨z, a⟩ ha ⟨w, b⟩ hb h
      have haA := (mem_product.mp (mem_coe.mp ha)).2
      have hbA := (mem_product.mp (mem_coe.mp hb)).2
      have hEq := congrArg unpack h
      rw [hp, hp] at hEq
      obtain ⟨hzw, hab⟩ := Prod.mk.inj hEq
      change z = w at hzw
      subst w
      exact congrArg (fun n => (z, n))
        (reflect_inj z (mem_coe.mpr haA) (mem_coe.mpr hbA) hab)
    have hcard := card_le_card_of_injOn pack hpack hinj
    simpa only [target, card_product, card_disjSum] using hcard

end EffectiveWeightLayerReflection

namespace OMA.R_oeis_a130519_R1

open Finset OMA.S_oeis_a130519

/-- The allowed residues for a minimal generator below a third-layer gap come
from a first-layer nongap, a second-layer nongap outside the truncated sums,
or a third-layer nongap whose preceding residue is still a gap. -/
private theorem third_window_cap {G : Finset ℕ} {m j : ℕ} (hm : 0 < m) (hmG : m ∉ G)
    (hL : Ico 1 m ⊆ G) (hj : j < m) :
    let A := (range m).filter (fun k => m + k ∉ G)
    let T := (range m).filter (fun k => ∃ x ∈ A, ∃ y ∈ A, k = x + y)
    let V := (range m).filter (fun k => 2 * m + k ∈ G)
    let Z := (range m).filter (fun k => 3 * m + k ∈ G)
    (generatorsBelow G (3 * m + j)).card ≤ A.card + (range m \ (T ∪ V)).card + (V \ Z).card := by
  classical
  dsimp only
  let A := (range m).filter (fun k => m + k ∉ G)
  let T := (range m).filter (fun k => ∃ x ∈ A, ∃ y ∈ A, k = x + y)
  let V := (range m).filter (fun k => 2 * m + k ∈ G)
  let Z := (range m).filter (fun k => 3 * m + k ∈ G)
  let B := range m \ (T ∪ V)
  let C := V \ Z
  change (generatorsBelow G (3 * m + j)).card ≤ A.card + B.card + C.card
  let A' := A.image (fun k => m + k)
  let B' := B.image (fun k => 2 * m + k)
  let C' := C.image (fun k => 3 * m + k)
  have contained : generatorsBelow G (3 * m + j) ⊆ A' ∪ B' ∪ C' := by
    intro b hb
    obtain ⟨hlt, hg⟩ := mem_filter.mp hb
    have hlt := mem_range.mp hlt
    have hbm := positive_nongap_ge hL hg.1 hg.2.1
    by_cases hb2 : b < 2 * m
    · have he : m + (b - m) = b := by omega
      exact mem_union_left _ (mem_union_left _ (mem_image.mpr
        ⟨b - m, mem_filter.mpr ⟨mem_range.mpr (by omega), he.symm ▸ hg.2.1⟩, he⟩))
    by_cases hb3 : b < 3 * m
    · let k := b - 2 * m
      have he : 2 * m + k = b := by dsimp [k]; omega
      have hk : k < m := by dsimp [k]; omega
      have hkV : k ∉ V := fun hv => hg.2.1 (he ▸ (mem_filter.mp hv).2)
      have hkT : k ∉ T := by
        intro ht
        obtain ⟨x, hx, y, hy, hxy⟩ := (mem_filter.mp ht).2
        exact hg.2.2 ⟨m + x, m + y, by omega, by omega,
          (mem_filter.mp hx).2, (mem_filter.mp hy).2, by omega⟩
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨k, mem_sdiff.mpr ⟨mem_range.mpr hk, fun h => (mem_union.mp h).elim hkT hkV⟩, he⟩))
    · let k := b - 3 * m
      have he : 3 * m + k = b := by dsimp [k]; omega
      have hk : k < m := by dsimp [k]; omega
      have hkV : k ∈ V := by
        refine mem_filter.mpr ⟨mem_range.mpr hk, ?_⟩
        by_contra hn
        exact hg.2.2 ⟨m, 2 * m + k, hm, by omega, hmG, hn, by omega⟩
      have hkZ : k ∉ Z := fun hz => hg.2.1 (he ▸ (mem_filter.mp hz).2)
      exact mem_union_right _ (mem_image.mpr ⟨k, mem_sdiff.mpr ⟨hkV, hkZ⟩, he⟩)
  calc
    _ ≤ (A' ∪ B' ∪ C').card := card_le_card contained
    _ ≤ A'.card + B'.card + C'.card := (card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ A.card + B.card + C.card := Nat.add_le_add
      (Nat.add_le_add card_image_le card_image_le) card_image_le

end OMA.R_oeis_a130519_R1

namespace OMA.R_oeis_a130519_R1

open Finset OMA.S_oeis_a130519

/-- Reflect each first-layer nongap about a third-layer gap. Its image is a
second-layer gap, a new truncated sum, or an inverted second-layer pair. -/
private theorem third_layer_reflection_charge (G : Finset ℕ) (m : ℕ)
    (hG : IsGapSet G) (hmG : m ∉ G) :
    let A := (range m).filter (fun a => m + a ∉ G)
    let V := (range m).filter (fun v => 2 * m + v ∈ G)
    let Z := (range m).filter (fun z => 3 * m + z ∈ G)
    let T := (range m).filter (fun k => ∃ a ∈ A, ∃ b ∈ A, k = a + b)
    let X := T \ A
    let B := range m \ (T ∪ V)
    Z.card * A.card ≤ Z.card * V.card + Z.card * X.card +
      ((V ×ˢ B).filter (fun p => p.1 < p.2)).card := by
  classical
  dsimp only
  let A := (range m).filter (fun a => m + a ∉ G)
  let V := (range m).filter (fun v => 2 * m + v ∈ G)
  let Z := (range m).filter (fun z => 3 * m + z ∈ G)
  let T := (range m).filter (fun k => ∃ a ∈ A, ∃ b ∈ A, k = a + b)
  let X := T \ A
  let B := range m \ (T ∪ V)
  let D := (V ×ˢ B).filter (fun p => p.1 < p.2)
  change Z.card * A.card ≤ Z.card * V.card + Z.card * X.card + D.card
  let reflect (z a : ℕ) : ℕ := if a ≤ z then z - a else z + m - a
  let imageTarget := (Z ×ˢ V).disjSum ((Z ×ˢ X).disjSum D)
  let imageOf (p : ℕ × ℕ) : (ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ)) :=
    let b := reflect p.1 p.2
    if b ∈ V then Sum.inl (p.1, b) else
      if b ∈ T then Sum.inr (Sum.inl (p.1, b)) else Sum.inr (Sum.inr (p.1, b))
  have hZV : Z ⊆ V := by
    intro z hz
    obtain ⟨hr, hg⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨hr, ?_⟩
    by_contra hb
    have h := hG.2 _ _ hmG hb
    exact h ((show 3 * m + z = m + (2 * m + z) by omega) ▸ hg)
  have contained : ∀ p ∈ Z ×ˢ A, imageOf p ∈ imageTarget := by
    rintro ⟨z, a⟩ hp
    obtain ⟨hz, ha⟩ := mem_product.mp hp
    obtain ⟨hzm, hzg⟩ := mem_filter.mp hz
    obtain ⟨ham, hag⟩ := mem_filter.mp ha
    have hzm := mem_range.mp hzm
    have ham := mem_range.mp ham
    let b := reflect z a
    by_cases hl : a ≤ z
    · have he : b = z - a := by simp [b, reflect, hl]
      have hb : b ∈ V := by
        refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
        by_contra h
        have hn := hG.2 _ _ hag h
        exact hn ((show 3 * m + z = (m + a) + (2 * m + b) by omega) ▸ hzg)
      simpa only [imageOf, imageTarget, b, if_pos hb, inl_mem_disjSum, mem_product,
        Prod.mk.injEq] using And.intro hz hb
    · have he : b = z + m - a := by simp [b, reflect, hl]
      have hbA : b ∉ A := by
        intro h
        have hn := hG.2 _ _ hag (mem_filter.mp h).2
        exact hn ((show 3 * m + z = (m + a) + (m + b) by omega) ▸ hzg)
      by_cases hbV : b ∈ V
      · simpa only [imageOf, imageTarget, b, if_pos hbV, inl_mem_disjSum, mem_product]
          using And.intro hz hbV
      by_cases hbT : b ∈ T
      · have hbX : b ∈ X := mem_sdiff.mpr ⟨hbT, hbA⟩
        simpa only [imageOf, imageTarget, b, if_neg hbV, if_pos hbT, inr_mem_disjSum,
          inl_mem_disjSum, mem_product] using And.intro hz hbX
      · have hbB : b ∈ B := mem_sdiff.mpr
          ⟨mem_range.mpr (by omega), fun h => (mem_union.mp h).elim hbT hbV⟩
        have hPair : (z, b) ∈ D := mem_filter.mpr
          ⟨mem_product.mpr ⟨hZV hz, hbB⟩, by omega⟩
        simpa only [imageOf, imageTarget, b, if_neg hbV, if_neg hbT, inr_mem_disjSum]
          using hPair
  let forget : (ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ)) → ℕ × ℕ :=
    Sum.elim id (Sum.elim id id)
  have forget_image (p : ℕ × ℕ) : forget (imageOf p) = (p.1, reflect p.1 p.2) := by
    unfold imageOf
    dsimp only
    split_ifs <;> rfl
  have inj : Set.InjOn imageOf (Z ×ˢ A : Finset (ℕ × ℕ)) := by
    rintro ⟨z, a⟩ ha ⟨w, b⟩ hb h
    have haA := (mem_product.mp (mem_coe.mp ha)).2
    have hbA := (mem_product.mp (mem_coe.mp hb)).2
    have ham := mem_range.mp (mem_filter.mp haA).1
    have hbm := mem_range.mp (mem_filter.mp hbA).1
    have hEq := congrArg forget h
    rw [forget_image, forget_image] at hEq
    obtain ⟨hzw, hab⟩ := Prod.mk.inj hEq
    change z = w at hzw
    subst w
    change reflect z a = reflect z b at hab
    have hab' : a = b := by
      unfold reflect at hab
      split_ifs at hab <;> omega
    exact congrArg (fun n => (z, n)) hab'
  have hcard := card_le_card_of_injOn imageOf contained inj
  simp only [imageTarget, card_disjSum, card_product] at hcard
  omega

end OMA.R_oeis_a130519_R1

namespace OMA.R_oeis_a130519_R1

open Finset OMA.S_oeis_a130519

private def clipped_layers (G : Finset ℕ) (m : ℕ) : Prop :=
  let A := (range m).filter (fun j => m + j ∉ G)
  let U := range m \ A
  let V := (range m).filter (fun j => 2 * m + j ∈ G)
  let T := (range m).filter (fun k => ∃ x ∈ A, ∃ y ∈ A, k = x + y)
  let B := range m \ (T ∪ V)
  let D₁ := (U ×ˢ A).filter (fun p => p.1 < p.2)
  let D₂ := (V ×ˢ B).filter (fun p => p.1 < p.2)
  let G0 := G.filter (fun j => j < 3 * m)
  (∑ b ∈ G0, (generatorsBelow G b).card) + D₁.card + D₂.card ≤
      A.card * U.card + V.card * (A.card + B.card) ∧
    A.card + V.card + 2 * U.card = G0.card + 1

/-- The depth-four bound follows from the raw clipped-window count and the
inversion inequalities. -/
private theorem depth_four_from_clipped (G : Finset ℕ) {m : ℕ} (hG : IsGapSet G)
    (hm : 0 < m) (hmG : m ∉ G) (hL : Ico 1 m ⊆ G)
    (hDeep : ∃ b ∈ G, 3 * m ≤ b) (hBound : ∀ b ∈ G, b < 4 * m)
    (hTwo : clipped_layers G m) : ewt G ≤ a (G.card + 2) := by
  classical
  let A := (range m).filter (fun j => m + j ∉ G)
  let U := range m \ A
  let V := (range m).filter (fun j => 2 * m + j ∈ G)
  let Z := (range m).filter (fun j => 3 * m + j ∈ G)
  let T := (range m).filter (fun k => ∃ x ∈ A, ∃ y ∈ A, k = x + y)
  let B := range m \ (T ∪ V)
  let X := T \ A
  let C := V \ Z
  let D₁ := (U ×ˢ A).filter (fun p => p.1 < p.2)
  let D₂ := (V ×ˢ B).filter (fun p => p.1 < p.2)
  let G0 := G.filter (fun j => j < 3 * m)
  let G3 := Z.image (fun j => 3 * m + j)
  let weight0 := ∑ b ∈ G0, (generatorsBelow G b).card
  let weight3 := ∑ j ∈ Z, (generatorsBelow G (3 * m + j)).card
  change weight0 + D₁.card + D₂.card ≤ A.card * U.card + V.card * (A.card + B.card) ∧
    A.card + V.card + 2 * U.card = G0.card + 1 at hTwo
  have hAT : A ⊆ T := by
    intro j hj
    have h0 : 0 ∈ A := mem_filter.mpr ⟨mem_range.mpr hm, by simpa using hmG⟩
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1, 0, h0, j, hj, by simp⟩
  have hTV : Disjoint T V := disjoint_left.mpr fun j hT hV => by
    obtain ⟨x, hx, y, hy, he⟩ := (mem_filter.mp hT).2
    have h := hG.2 _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2
    apply h
    rw [show (m + x) + (m + y) = 2 * m + j by omega]
    exact (mem_filter.mp hV).2
  have hB : B.card + X.card + V.card = U.card := by
    have hX := card_sdiff_add_card_eq_card hAT
    have hB := card_sdiff_add_card_eq_card
      (union_subset (filter_subset _ _) (filter_subset _ _) : T ∪ V ⊆ range m)
    have hU := card_sdiff_add_card_eq_card (filter_subset _ _ : A ⊆ range m)
    rw [card_union_of_disjoint hTV, card_range] at hB
    rw [card_range] at hU
    change X.card + A.card = T.card at hX
    change B.card + (T.card + V.card) = m at hB
    change U.card + A.card = m at hU
    omega
  have hZV : Z ⊆ V := by
    intro j hj
    obtain ⟨hr, hg⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hr, ?_⟩
    by_contra hn
    apply hG.2 m (2 * m + j) hmG hn
    exact (show 3 * m + j = m + (2 * m + j) by omega) ▸ hg
  have hC : C.card + Z.card = V.card := card_sdiff_add_card_eq_card hZV
  have half : 2 * A.card ≤ m := by
    obtain ⟨g, hg, hgd⟩ := hDeep
    exact EffectiveWeightDeepGap.first_layer_at_most_half G hG hm hmG hg hgd
  have triangle : (A.card - X.card) * (A.card - X.card - 1) ≤ 2 * D₁.card :=
    PrefixInversion.triangular m A (filter_subset _ _) half
  have reflected : Z.card * A.card ≤ Z.card * V.card + Z.card * X.card + D₂.card :=
    third_layer_reflection_charge G m hG hmG
  have charge := EffectiveWeightDepthFour.charge_arithmetic (card_le_card hZV) triangle reflected
  have hsplit : G = G0 ∪ G3 := by
    ext b
    constructor
    · intro hb
      by_cases h : b < 3 * m
      · exact mem_union_left _ (mem_filter.mpr ⟨hb, h⟩)
      · have hlt := hBound b hb
        exact mem_union_right _ (mem_image.mpr ⟨b - 3 * m, mem_filter.mpr
          ⟨mem_range.mpr (by omega), by simpa only [show 3 * m + (b - 3 * m) = b by omega] using hb⟩,
          by omega⟩)
    · rintro hb
      rcases mem_union.mp hb with hg | hg
      · exact (mem_filter.mp hg).1
      · obtain ⟨j, hj, rfl⟩ := mem_image.mp hg
        exact (mem_filter.mp hj).2
  have hDis : Disjoint G0 G3 := disjoint_left.mpr fun b hb hb' => by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb'
    have := (mem_filter.mp hb).2
    omega
  have hg : G.card = G0.card + Z.card := by
    rw [hsplit, card_union_of_disjoint hDis]
    exact congrArg (G0.card + ·) (card_image_of_injective _ (fun _ _ he => Nat.add_left_cancel he))
  have hs : ewt G = weight0 + weight3 := by
    rw [ewt_sum]
    conv_lhs => enter [1]; rw [hsplit]
    rw [sum_union hDis]
    unfold weight0 weight3 G3
    rw [sum_image (fun _ _ _ _ he => Nat.add_left_cancel he)]
  have hcap (j : ℕ) (hj : j ∈ Z) :
      (generatorsBelow G (3 * m + j)).card ≤ A.card + (B.card + C.card) := by
    have h := third_window_cap hm hmG hL (mem_range.mp (mem_filter.mp hj).1)
    change (generatorsBelow G (3 * m + j)).card ≤ A.card + B.card + C.card at h
    omega
  have hTop : weight3 ≤ Z.card * (A.card + (B.card + C.card)) :=
    (sum_le_sum hcap).trans_eq (by simp)
  have budgetV :
      V.card * B.card + V.card * X.card + V.card * V.card = V.card * U.card := by
    rw [← hB, Nat.mul_add, Nat.mul_add]
  have budgetZ :
      Z.card * (B.card + C.card) + Z.card * X.card + Z.card * Z.card = Z.card * U.card := by
    have eq : B.card + C.card + X.card + Z.card = U.card := by omega
    rw [← eq]
    ring
  have hcount := hTwo.1
  rw [Nat.mul_add] at hcount hTop
  rw [Nat.add_mul V.card Z.card A.card, Nat.add_mul V.card Z.card X.card] at charge
  have htotal : ewt G ≤ (A.card + V.card + Z.card) * U.card := by
    rw [hs, Nat.add_mul, Nat.add_mul]
    omega
  rw [a_close]
  have hgenus := hTwo.2
  have eq : A.card + V.card + Z.card + 2 * U.card = G.card + 1 := by omega
  rw [← eq]
  exact htotal.trans (area_bound _ _)

private theorem depth_four_bound (G : Finset ℕ) {m : ℕ} (hG : IsGapSet G)
    (hm : 0 < m) (hmG : m ∉ G) (hL : Ico 1 m ⊆ G)
    (hDeep : ∃ b ∈ G, 3 * m ≤ b) (hBound : ∀ b ∈ G, b < 4 * m) :
    ewt G ≤ a (G.card + 2) := by
  have count := prefix_rectangle G m hG hm hmG hL
  exact depth_four_from_clipped G hG hm hmG hL hDeep hBound ⟨count.2, count.1⟩

end OMA.R_oeis_a130519_R1

namespace OMA.R_oeis_a130519_R1

open Finset OMA.S_oeis_a130519

private def layerGaps (G : Finset ℕ) (m k : ℕ) : Finset ℕ :=
  (range m).filter (fun j => k * m + j ∈ G)

private theorem layer_gaps_image (G : Finset ℕ) (m k : ℕ) :
    (layerGaps G m k).image (fun j => k * m + j) =
      G.filter (fun b => k * m ≤ b ∧ b < (k + 1) * m) := by
  ext b
  simp only [layerGaps, mem_image, mem_filter, mem_range]
  rw [Nat.add_mul, one_mul]
  constructor
  · rintro ⟨j, ⟨hj, hg⟩, rfl⟩
    exact ⟨hg, by omega, by omega⟩
  · rintro ⟨hg, hlo, hhi⟩
    exact ⟨b - k * m, ⟨by omega, by simpa only [Nat.add_sub_of_le hlo] using hg⟩, by omega⟩

private theorem gap_prefix_step (G : Finset ℕ) (m k : ℕ) (f : ℕ → ℕ) :
    (∑ b ∈ G.filter (fun b => b < (k + 1) * m), f b) =
      (∑ b ∈ G.filter (fun b => b < k * m), f b) +
        ∑ j ∈ layerGaps G m k, f (k * m + j) := by
  let prefixG := G.filter (fun b => b < k * m)
  let next := G.filter (fun b => k * m ≤ b ∧ b < (k + 1) * m)
  have hd : Disjoint prefixG next := disjoint_left.mpr fun b hb hc =>
    (Nat.not_le_of_lt (mem_filter.mp hb).2) (mem_filter.mp hc).2.1
  have hpartition : G.filter (fun b => b < (k + 1) * m) = prefixG ∪ next := by
    ext b
    simp only [prefixG, next, mem_filter, mem_union, Nat.add_mul, one_mul]
    constructor
    · rintro ⟨hg, hhi⟩
      by_cases h : b < k * m
      · exact Or.inl ⟨hg, h⟩
      · exact Or.inr ⟨hg, by omega, hhi⟩
    · rintro (⟨hg, hlo⟩ | ⟨hg, _, hhi⟩)
      · exact ⟨hg, by omega⟩
      · exact ⟨hg, hhi⟩
  rw [hpartition, sum_union hd]
  have hnext : (layerGaps G m k).image (fun j => k * m + j) = next :=
    layer_gaps_image G m k
  rw [← hnext, sum_image (fun _ _ _ _ he => Nat.add_left_cancel he)]

/-- Split a weighted sum into its initial prefix and the following layers. -/
private theorem gap_prefix_sum (G : Finset ℕ) (m lo hi : ℕ) (hle : lo ≤ hi)
    (f : ℕ → ℕ) :
    (∑ b ∈ G.filter (fun b => b < hi * m), f b) =
      (∑ b ∈ G.filter (fun b => b < lo * m), f b) +
        ∑ k ∈ Ico lo hi, ∑ j ∈ layerGaps G m k, f (k * m + j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, gap_prefix_step, ih, sum_Ico_succ_top (by omega : lo ≤ lo + d), add_assoc]

private theorem gaps_sum_by_layer (G : Finset ℕ) (m lo hi : ℕ) (hle : lo ≤ hi)
    (hcut : ∀ b ∈ G, b < hi * m) (f : ℕ → ℕ) :
    (∑ b ∈ G, f b) = (∑ b ∈ G.filter (fun b => b < lo * m), f b) +
        ∑ k ∈ Ico lo hi, ∑ j ∈ layerGaps G m k, f (k * m + j) := by
  simpa only [filter_eq_self.mpr hcut] using gap_prefix_sum G m lo hi hle f

/-- The total genus includes the initial gaps, the first residue layer, and every higher layer. -/
private theorem genus_by_layer (G : Finset ℕ) (m hi : ℕ) (hG : IsGapSet G)
    (hm : 0 < m) (hL : Ico 1 m ⊆ G) (hhi : 2 ≤ hi) (hcut : ∀ b ∈ G, b < hi * m) :
    let A := (range m).filter (fun j => m + j ∉ G)
    let U := range m \ A
    A.card + 2 * U.card + (∑ k ∈ Ico 2 hi, (layerGaps G m k).card) = G.card + 1 := by
  let A := (range m).filter (fun j => m + j ∉ G)
  let U := range m \ A
  change A.card + 2 * U.card + (∑ k ∈ Ico 2 hi, (layerGaps G m k).card) = G.card + 1
  have hlow : G.filter (fun b => b < 1 * m) = Ico 1 m := by
    ext b
    simp only [mem_filter, mem_Ico, one_mul]
    constructor
    · rintro ⟨hb, hlt⟩
      exact ⟨by have : b ≠ 0 := fun he => hG.1 (he ▸ hb); omega, hlt⟩
    · exact fun h => ⟨hL (mem_Ico.mpr h), h.2⟩
  have hU : layerGaps G m 1 = U := by
    ext b
    simp only [layerGaps, U, A, mem_sdiff, mem_filter, one_mul]
    tauto
  have hprefix : (G.filter (fun b => b < 2 * m)).card = m - 1 + U.card := by
    have h := gap_prefix_step G m 1 (fun _ => 1)
    simpa only [sum_const, Nat.nsmul_eq_mul, mul_one, hlow, hU, Nat.card_Ico] using h
  have hsum := gaps_sum_by_layer G m 2 hi hhi hcut (fun _ => 1)
  simp only [sum_const, Nat.nsmul_eq_mul, mul_one] at hsum
  have hsize : U.card + A.card = m := by
    simpa only [U, card_range] using card_sdiff_add_card_eq_card (filter_subset _ _ : A ⊆ range m)
  omega

private theorem highest_gap_layer (G : Finset ℕ) (m k : ℕ) (hm : 0 < m)
    (hdeep : ∃ b ∈ G, k * m ≤ b) :
    ∃ L, k ≤ L ∧ (layerGaps G m L).Nonempty ∧ ∀ b ∈ G, b < (L + 1) * m := by
  obtain ⟨b, hb, hbdeep⟩ := hdeep
  let hmG : G.Nonempty := ⟨b, hb⟩
  let f := G.max' hmG
  let L := f / m
  have hfm : f = L * m + f % m := by simpa [L, Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div f m).symm
  have hf := G.max'_mem hmG
  refine ⟨L, ?_, ⟨f % m, ?_⟩, ?_⟩
  · exact (Nat.le_div_iff_mul_le hm).mpr (hbdeep.trans (G.le_max' b hb))
  · exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm), hfm ▸ hf⟩
  · intro c hc
    have hcF := G.le_max' c hc
    change c ≤ f at hcF
    have hrem := Nat.mod_lt f hm
    rw [Nat.add_mul, one_mul]
    omega

private theorem layer_gaps_antitone (G : Finset ℕ) (m : ℕ)
    (hG : IsGapSet G) (hmG : m ∉ G) : Antitone (layerGaps G m) := by
  intro lo hi hle j hj
  obtain ⟨hj, hgap⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨hj, ?_⟩
  have multiples (k : ℕ) : k * m ∉ G := by
    induction k with
    | zero => simpa using hG.1
    | succ k ih => rw [Nat.succ_mul]; exact hG.2 _ _ ih hmG
  by_contra hnot
  have hshift : (hi - lo) * m + lo * m = hi * m := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hle]
  apply hG.2 _ _ (multiples (hi - lo)) hnot
  simpa only [← Nat.add_assoc, hshift] using hgap

private theorem first_layer_weight (G : Finset ℕ) (m : ℕ) (hL : Ico 1 m ⊆ G) :
    let A := (range m).filter (fun j => m + j ∉ G)
    let U := range m \ A
    let D := ((U ×ˢ A).filter (fun p => p.1 < p.2)).card
    (∑ b ∈ G.filter (fun b => b < 2 * m), (generatorsBelow G b).card) + D =
      A.card * U.card := by
  classical
  let A := (range m).filter (fun j => m + j ∉ G)
  let U := range m \ A
  let P := (U ×ˢ A).filter (fun p => p.2 < p.1)
  let D := (U ×ˢ A).filter (fun p => p.1 < p.2)
  change (∑ b ∈ G.filter (fun b => b < 2 * m), (generatorsBelow G b).card) + D.card =
    A.card * U.card
  have hU : layerGaps G m 1 = U := by
    ext j
    simp only [layerGaps, U, A, mem_sdiff, mem_filter, one_mul]
    tauto
  have hmid (j : ℕ) (hj : j ∈ U) :
      generatorsBelow G (m + j) = (A.filter (fun k => k < j)).image (fun k => m + k) := by
    have hj' := mem_range.mp (mem_sdiff.mp hj).1
    ext b
    constructor
    · intro hb
      obtain ⟨hlt, hg⟩ := mem_filter.mp hb
      have hbm := positive_nongap_ge hL hg.1 hg.2.1
      have hlt' := mem_range.mp hlt
      have he : m + (b - m) = b := by omega
      exact mem_image.mpr ⟨b - m, mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), he.symm ▸ hg.2.1⟩, by omega⟩, he⟩
    · intro hb
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hb
      obtain ⟨hk, hkj⟩ := mem_filter.mp hk
      have hkm := mem_range.mp (mem_filter.mp hk).1
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),
        middleGenerator hL (by omega) (by omega) (mem_filter.mp hk).2⟩
  have hprefix : (∑ b ∈ G.filter (fun b => b < 2 * m), (generatorsBelow G b).card) = P.card := by
    have h := gap_prefix_step G m 1 (fun b => (generatorsBelow G b).card)
    simp only [one_mul, hU] at h
    have hzero : (∑ b ∈ G.filter (fun b => b < m), (generatorsBelow G b).card) = 0 := by
      apply sum_eq_zero
      intro b hb
      rw [generatorsBelow_lower_empty hL (mem_filter.mp hb).2, card_empty]
    rw [hzero, zero_add] at h
    rw [h, show P.card = _ from countLowerPairs A U]
    apply sum_congr rfl
    intro j hj
    rw [hmid j hj, card_image_of_injective _ (fun _ _ he => Nat.add_left_cancel he)]
  have hD : D = (U ×ˢ A).filter (fun p => ¬ p.2 < p.1) := by
    ext p
    rcases p with ⟨j, k⟩
    simp only [D, mem_filter, mem_product]
    constructor
    · rintro ⟨h, hlt⟩
      exact ⟨h, by omega⟩
    · rintro ⟨⟨hj, hk⟩, hlt⟩
      have hne : j ≠ k := fun he => (mem_sdiff.mp hj).2 (he.symm ▸ hk)
      exact ⟨⟨hj, hk⟩, by omega⟩
  rw [hprefix, hD]
  unfold P
  rw [card_filter_add_card_filter_not, card_product, Nat.mul_comm]

private theorem area_of_genus_rectangle (G : Finset ℕ) (q t : ℕ)
    (hgenus : q + 2 * t = G.card + 1) (hweight : ewt G ≤ q * t) :
    ewt G ≤ a (G.card + 2) := by
  rw [a_close, ← hgenus]
  exact hweight.trans (area_bound q t)

private theorem sum_layers_split_last_two (f : ℕ → ℕ) {L : ℕ} (hL : 3 ≤ L) :
    (∑ j ∈ Icc 2 L, f j) = (∑ j ∈ Ico 2 (L - 1), f j) + f (L - 1) + f L := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_succ_top (by omega : 2 ≤ L)]
  have h : (∑ j ∈ Ico 2 L, f j) = (∑ j ∈ Ico 2 (L - 1), f j) + f (L - 1) := by
    nth_rw 1 [show L = (L - 1) + 1 by omega]
    rw [sum_Ico_succ_top (by omega : 2 ≤ L - 1)]
  rw [h]

/-- Combine the layer bounds, retaining the two inversion terms needed by the final layers. -/
private theorem tail_weight_budget (u t x d₁ d₂ L : ℕ) (g w : ℕ → ℕ) (hL : 3 ≤ L)
    (hearly : ∀ j ∈ Ico 2 (L - 1), u ≤ g j)
    (hbudget : ∀ j ∈ Icc 2 L, w j + g j * (x + g j) ≤ g j * (u + t))
    (hpen : w (L - 1) + d₂ + g (L - 1) * (x + g (L - 1)) ≤ g (L - 1) * (u + t))
    (hcharge : (g (L - 1) + g L) * u ≤
      d₁ + d₂ + (g (L - 1) + g L) * x + g (L - 1) * g (L - 1) + g L * g L) :
    (∑ j ∈ Icc 2 L, w j) ≤ d₁ + (∑ j ∈ Icc 2 L, g j) * t := by
  have hprefix : (∑ j ∈ Ico 2 (L - 1), w j) ≤ (∑ j ∈ Ico 2 (L - 1), g j) * t := by
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hj
    have hw := hbudget j (mem_Icc.mpr ⟨hlo, by omega⟩)
    have hg := Nat.mul_le_mul_left (g j) (hearly j hj)
    rw [Nat.mul_add, Nat.mul_add] at hw
    omega
  have hfinal := hbudget L (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  rw [Nat.mul_add, Nat.mul_add] at hpen hfinal
  rw [Nat.add_mul (g (L - 1)) (g L) u, Nat.add_mul (g (L - 1)) (g L) x] at hcharge
  rw [sum_layers_split_last_two w hL, sum_layers_split_last_two g hL, Nat.add_mul, Nat.add_mul]
  omega

end OMA.R_oeis_a130519_R1

namespace OMA.R_oeis_a130519_R1

open Finset OMA.S_oeis_a130519

private theorem depth_offset_budget (G : Finset ℕ) (m j : ℕ) (hG : IsGapSet G)
    (hm : 0 < m) (hmG : m ∉ G) (hL : Ico 1 m ⊆ G) (hj : 2 ≤ j) :
    let A := (range m).filter (fun a => m + a ∉ G)
    let T := (range m).filter (fun z => ∃ a ∈ A, ∃ b ∈ A, z = a + b)
    let V := (range m).filter (fun z => j * m + z ∈ G)
    ∀ (b : ℕ), b < m → ∀ D : Finset ℕ,
      D ⊆ A ∪ (range m \ (T ∪ V)) →
      (∀ c ∈ D, b < c ∧ (j - 1) * m + c ∈ G) →
      (generatorsBelow G (j * m + b)).card + D.card + (T \ A).card + V.card ≤ m := by
  classical
  dsimp only
  let A := (range m).filter (fun a => m + a ∉ G)
  let T := (range m).filter (fun z => ∃ a ∈ A, ∃ b ∈ A, z = a + b)
  let V := (range m).filter (fun z => j * m + z ∈ G)
  let W := range m \ (T ∪ V)
  let S := A ∪ W
  intro b hb D hD hDgap
  have multiples (k : ℕ) : k * m ∉ G := by
    induction k with
    | zero => simpa using hG.1
    | succ k ih => rw [Nat.succ_mul]; exact hG.2 _ _ ih hmG
  have up {l k c : ℕ} (h : l ≤ k) (hc : l*m+c ∉ G) : k*m+c ∉ G := by
    have good := hG.2 _ _ (multiples (k-l)) hc
    rwa [← Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel h] at good
  have hT : T ⊆ range m := filter_subset _ _
  have hV : V ⊆ range m := filter_subset _ _
  have hA : A ⊆ T := by
    intro a ha
    have hz : 0 ∈ A := mem_filter.mpr ⟨mem_range.mpr hm, by simpa using hmG⟩
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1, a, ha, 0, hz, by simp⟩
  have hTV : Disjoint T V := by
    refine disjoint_left.mpr fun z hz hv => ?_
    obtain ⟨a, ha, c, hc, he⟩ := (mem_filter.mp hz).2
    have hgood := hG.2 _ _ (mem_filter.mp ha).2 (mem_filter.mp hc).2
    apply up (l := 2) hj (c := z) ?_ (mem_filter.mp hv).2
    have hsum : (m + a) + (m + c) = 2 * m + z := by omega
    rwa [hsum] at hgood
  have hAW : Disjoint A W := by
    refine disjoint_left.mpr fun z ha hw => (mem_sdiff.mp hw).2 (mem_union_left _ (hA ha))
  have room : S.card + (T \ A).card + V.card = m := by
    have ht : (T \ A).card + A.card = T.card := by
      rw [card_sdiff_of_subset hA]
      have := card_le_card hA
      omega
    have hw : W.card = m - (T.card + V.card) := by
      dsimp [W]
      rw [card_sdiff_of_subset (union_subset hT hV), card_range, card_union_of_disjoint hTV]
    have hc := card_le_card (union_subset hT hV)
    rw [card_range, card_union_of_disjoint hTV] at hc
    dsimp [S]
    rw [card_union_of_disjoint hAW, hw]
    omega
  have maps : ∀ p ∈ generatorsBelow G (j*m+b), p % m ∈ S \ D := by
    intro p hp
    obtain ⟨hpl, hgen⟩ := mem_filter.mp hp
    have hpbelow := mem_range.mp hpl
    have hpm := positive_nongap_ge hL hgen.1 hgen.2.1
    let k := p / m
    let c := p % m
    have hc : c < m := Nat.mod_lt _ hm
    have decomp : k*m + c = p := by
      simpa [k, c, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div p m
    have hk1 : 1 ≤ k := (Nat.le_div_iff_mul_le hm).mpr (by simpa using hpm)
    have hkj : k ≤ j := by
      have hlt : p < (j+1)*m := by rw [Nat.add_mul, one_mul]; omega
      have hklt : k < j+1 := (Nat.div_lt_iff_lt_mul hm).mpr hlt
      omega
    have hnogap : k*m + c ∉ G := decomp ▸ hgen.2.1
    have hnotV : c ∉ V := fun hv => up hkj hnogap (mem_filter.mp hv).2
    have hnotD : c ∉ D := by
      intro hd
      obtain ⟨hbc, hprev⟩ := hDgap c hd
      have hlt : k < j := by
        by_contra h
        have eq : k = j := by omega
        rw [eq] at decomp
        omega
      exact up (show k ≤ j-1 by omega) hnogap hprev
    refine mem_sdiff.mpr ⟨?_, hnotD⟩
    by_cases hk : k = 1
    · apply mem_union_left
      rw [hk, one_mul] at hnogap
      exact mem_filter.mpr ⟨mem_range.mpr hc, hnogap⟩
    · apply mem_union_right
      refine mem_sdiff.mpr ⟨mem_range.mpr hc, fun hin => (mem_union.mp hin).elim ?_ hnotV⟩
      intro ht
      obtain ⟨a, ha, d, hd, he⟩ := (mem_filter.mp ht).2
      have hk2 : 2 ≤ k := by omega
      have hsum : (k-2)*m + 2*m = k*m := by rw [← Nat.add_mul, Nat.sub_add_cancel hk2]
      exact hgen.2.2 ⟨m+a, (m+d)+(k-2)*m, by omega, by omega,
        (mem_filter.mp ha).2, hG.2 _ _ (mem_filter.mp hd).2 (multiples (k-2)), by omega⟩
  have inj : Set.InjOn (fun p => p % m) (generatorsBelow G (j*m+b) : Set ℕ) := by
    intro p hp q hq he
    exact generators_distinct_mod hG hmG (mem_filter.mp (mem_coe.mp hp)).2
      (mem_filter.mp (mem_coe.mp hq)).2 he
  have count := card_le_card_of_injOn (fun p => p % m) maps inj
  change D ⊆ S at hD
  rw [card_sdiff_of_subset hD] at count
  have := card_le_card hD
  change (generatorsBelow G (j*m+b)).card + D.card + (T \ A).card + V.card ≤ m
  omega

private theorem depth_count_upper_pairs (V C : Finset ℕ) :
    (((V ×ˢ C).filter (fun p => p.1 < p.2))).card =
      ∑ b ∈ V, (C.filter (fun c => b < c)).card := by
  let P := (V ×ˢ C).filter (fun p => p.1 < p.2)
  change P.card = _
  have maps : (P : Set (ℕ × ℕ)).MapsTo Prod.fst V := by
    intro p hp
    exact mem_coe.mpr (mem_product.mp (mem_filter.mp (mem_coe.mp hp)).1).1
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro b hb
  have fiber : P.filter (fun p => p.1 = b) =
      (C.filter (fun c => b < c)).image (fun c => (b, c)) := by
    ext p
    rcases p with ⟨i, c⟩
    simp only [P, mem_filter, mem_product, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨_, hc⟩, hlt⟩, rfl⟩
      exact ⟨c, ⟨hc, hlt⟩, rfl, rfl⟩
    · rintro ⟨c, ⟨hc, hlt⟩, rfl, rfl⟩
      exact ⟨⟨⟨hb, hc⟩, hlt⟩, rfl⟩
  rw [fiber, card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he)]

private theorem depth_layer_budget_with (G : Finset ℕ) (m j : ℕ) (hG : IsGapSet G)
    (hm : 0 < m) (hmG : m ∉ G) (hL : Ico 1 m ⊆ G) (hj : 2 ≤ j) :
    let A := (range m).filter (fun a => m + a ∉ G)
    let T := (range m).filter (fun z => ∃ a ∈ A, ∃ b ∈ A, z = a + b)
    let V := (range m).filter (fun z => j * m + z ∈ G)
    ∀ C : Finset ℕ, C ⊆ range m \ (T ∪ V) → (∀ c ∈ C, (j - 1)*m + c ∈ G) →
      (∑ b ∈ V, (generatorsBelow G (j*m+b)).card) +
        (((V ×ˢ C).filter (fun p => p.1 < p.2))).card + V.card * ((T \ A).card + V.card) ≤ V.card * m := by
  classical
  dsimp only
  let A := (range m).filter (fun a => m + a ∉ G)
  let T := (range m).filter (fun z => ∃ a ∈ A, ∃ b ∈ A, z = a + b)
  let V := (range m).filter (fun z => j * m + z ∈ G)
  intro C hC hprev
  have per (b : ℕ) (hb : b ∈ V) : (generatorsBelow G (j*m+b)).card +
      (C.filter (fun c => b < c)).card + ((T \ A).card + V.card) ≤ m := by
    have raw := depth_offset_budget G m j hG hm hmG hL hj b (mem_range.mp (mem_filter.mp hb).1)
      (C.filter (fun c => b < c))
      (fun c hc => mem_union_right _ (hC (mem_filter.mp hc).1))
      (fun c hc => ⟨(mem_filter.mp hc).2, hprev c (mem_filter.mp hc).1⟩)
    change (generatorsBelow G (j*m+b)).card + (C.filter (fun c => b < c)).card +
      (T \ A).card + V.card ≤ m at raw
    omega
  have total := sum_le_sum per
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul] at total
  rw [depth_count_upper_pairs]
  exact total

private theorem depth_layer_budget (G : Finset ℕ) (m j : ℕ) (hG : IsGapSet G)
    (hm : 0 < m) (hmG : m ∉ G) (hL : Ico 1 m ⊆ G) (hj : 2 ≤ j) :
    let A := (range m).filter (fun a => m + a ∉ G)
    let T := (range m).filter (fun z => ∃ a ∈ A, ∃ b ∈ A, z = a + b)
    let V := (range m).filter (fun z => j * m + z ∈ G)
    (∑ b ∈ V, (generatorsBelow G (j*m+b)).card) + V.card * ((T \ A).card + V.card) ≤ V.card * m := by
  classical
  have bound := depth_layer_budget_with G m j hG hm hmG hL hj ∅ (by simp) (by simp)
  simpa only [product_empty, filter_empty, card_empty, add_zero] using bound

private theorem depth_penultimate_budget (G : Finset ℕ) (m j : ℕ) (hG : IsGapSet G)
    (hm : 0 < m) (hmG : m ∉ G) (hL : Ico 1 m ⊆ G) (hj : 3 ≤ j) :
    let A := (range m).filter (fun a => m + a ∉ G)
    let T := (range m).filter (fun z => ∃ a ∈ A, ∃ b ∈ A, z = a + b)
    let V := (range m).filter (fun z => j * m + z ∈ G)
    let P := (range m).filter (fun z => (j - 1) * m + z ∈ G)
    (∑ b ∈ V, (generatorsBelow G (j*m+b)).card) +
      (((V ×ˢ (P \ V)).filter (fun p => p.1 < p.2))).card + V.card * ((T \ A).card + V.card) ≤ V.card * m := by
  classical
  dsimp only
  let A := (range m).filter (fun a => m + a ∉ G)
  let T := (range m).filter (fun z => ∃ a ∈ A, ∃ b ∈ A, z = a + b)
  let V := (range m).filter (fun z => j * m + z ∈ G)
  let P := (range m).filter (fun z => (j - 1) * m + z ∈ G)
  have hprev (c : ℕ) (hc : c ∈ P \ V) : (j - 1)*m + c ∈ G :=
    (mem_filter.mp (mem_sdiff.mp hc).1).2
  have hC : P \ V ⊆ range m \ (T ∪ V) := by
    intro c hc
    refine mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hc).1).1,
      fun h => (mem_union.mp h).elim ?_ (mem_sdiff.mp hc).2⟩
    intro ht
    obtain ⟨a, ha, b, hb, e⟩ := (mem_filter.mp ht).2
    have good := hG.2 _ _ (mem_filter.mp ha).2 (mem_filter.mp hb).2
    have mult (k : ℕ) : k*m ∉ G := by
      induction k with
      | zero => simpa using hG.1
      | succ k ih => rw [Nat.succ_mul]; exact hG.2 _ _ ih hmG
    have s := hG.2 _ _ (mult (j - 1 - 2)) good
    have e' : (j - 1 - 2)*m + 2*m = (j - 1)*m := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (show 2 ≤ j - 1 by omega)]
    apply s
    have total := hprev c hc
    convert total using 1
    omega
  exact depth_layer_budget_with G m j hG hm hmG hL (by omega) (P \ V) hC hprev

end OMA.R_oeis_a130519_R1

namespace OMA.R_oeis_a130519_R1

open Finset OMA.S_oeis_a130519

/-- The two terminal layers consume the inversion terms from the first and penultimate layers. -/
private theorem depth_general_bound (G : Finset ℕ) {m : ℕ} (hG : IsGapSet G)
    (hm : 0 < m) (hmG : m ∉ G) (hL : Ico 1 m ⊆ G) (hDeep : ∃ b ∈ G, 4 * m ≤ b) :
    ewt G ≤ a (G.card + 2) := by
  classical
  obtain ⟨L, hL4, htop, hcut⟩ := highest_gap_layer G m 4 hm hDeep
  let A := (range m).filter (fun j => m + j ∉ G)
  let U := range m \ A
  let T := (range m).filter (fun k => ∃ x ∈ A, ∃ y ∈ A, k = x + y)
  let X := T \ A
  let V := layerGaps G m
  let g (j : ℕ) := (V j).card
  let w (j : ℕ) := ∑ b ∈ V j, (generatorsBelow G (j * m + b)).card
  let D₁ := ((U ×ˢ A).filter (fun p => p.1 < p.2)).card
  let D₂ := ((V (L - 1) ×ˢ (V (L - 2) \ V (L - 1))).filter (fun p => p.1 < p.2)).card
  let w₀ := ∑ b ∈ G.filter (fun b => b < 2 * m), (generatorsBelow G b).card
  let totalGaps := ∑ j ∈ Icc 2 L, g j
  have hsize : A.card + U.card = m := by
    rw [Nat.add_comm]
    simpa only [U, card_range] using card_sdiff_add_card_eq_card
      (filter_subset _ _ : A ⊆ range m)
  have hLpre : L - 2 + 1 = L - 1 := by omega
  have hLtop : L - 2 + 2 = L := by omega
  have hprev : L - 1 - 1 = L - 2 := by omega
  have hmono := layer_gaps_antitone G m hG hmG
  have reflects := EffectiveWeightLayerReflection.penultimate_reflection G m (L - 2) hG hmG
  dsimp only at reflects
  rw [hLpre, hLtop] at reflects
  change ((V L).Nonempty → A.card ≤ g (L - 2)) ∧
    g L * A.card ≤ g L * g (L - 1) + D₂ at reflects
  have early (j : ℕ) (hj : j ∈ Ico 2 (L - 1)) : A.card ≤ g j := by
    have hle : j ≤ L - 2 := by have := (mem_Ico.mp hj).2; omega
    exact (reflects.1 htop).trans (card_le_card (hmono hle))
  have half : 2 * A.card ≤ m := by
    obtain ⟨b, hb, hbd⟩ := hDeep
    exact EffectiveWeightDeepGap.first_layer_at_most_half G hG hm hmG hb (by omega)
  have triangle : (A.card - X.card) * (A.card - X.card - 1) ≤ 2 * D₁ :=
    PrefixInversion.triangular m A (filter_subset _ _) half
  have reflected : g L * A.card ≤ g L * g (L - 1) + g L * X.card + D₂ := by
    have h := reflects.2
    omega
  have charge := EffectiveWeightDepthFour.charge_arithmetic
    (card_le_card (hmono (show L - 1 ≤ L by omega))) triangle reflected
  have budget (j : ℕ) (hj : j ∈ Icc 2 L) :
      w j + g j * (X.card + g j) ≤ g j * (A.card + U.card) := by
    rw [hsize]
    exact depth_layer_budget G m j hG hm hmG hL (mem_Icc.mp hj).1
  have penultimate :
      w (L - 1) + D₂ + g (L - 1) * (X.card + g (L - 1)) ≤
        g (L - 1) * (A.card + U.card) := by
    rw [hsize]
    have h := depth_penultimate_budget G m (L - 1) hG hm hmG hL (by omega)
    dsimp only at h
    rw [hprev] at h
    exact h
  have htail : (∑ j ∈ Icc 2 L, w j) ≤ D₁ + totalGaps * U.card :=
    tail_weight_budget A.card U.card X.card D₁ D₂ L g w (by omega) early budget penultimate charge
  have hfirst : w₀ + D₁ = A.card * U.card := first_layer_weight G m hL
  have hsum : ewt G = w₀ + ∑ j ∈ Icc 2 L, w j := by
    rw [ewt_sum]
    have h := gaps_sum_by_layer G m 2 (L + 1) (by omega) hcut (fun b => (generatorsBelow G b).card)
    rw [Ico_add_one_right_eq_Icc] at h
    exact h
  have hgenus : A.card + totalGaps + 2 * U.card = G.card + 1 := by
    have h := genus_by_layer G m (L + 1) hG hm hL (by omega) hcut
    dsimp only at h
    rw [Ico_add_one_right_eq_Icc] at h
    change A.card + 2 * U.card + totalGaps = G.card + 1 at h
    omega
  apply area_of_genus_rectangle G (A.card + totalGaps) U.card hgenus
  rw [hsum, Nat.add_mul]
  omega

end OMA.R_oeis_a130519_R1

namespace OMA.R_oeis_a130519_R1

open Finset OMA.S_oeis_a130519

private theorem complete_solution : type_of% @OMA.S_oeis_a130519.main := by
  intro g
  refine ⟨attains g, fun G hG hg => ?_⟩
  obtain ⟨m, hm, hmG, hL⟩ := exists_multiplicity G
  rw [← hg]
  by_cases hrect : m * (G.card + 1 - m) ≤ a (G.card + 2)
  · exact (multiplicity_bound hG hm hmG hL).trans hrect
  have hrect' := lt_of_not_ge hrect
  by_cases h4 : ∃ b ∈ G, 4 * m ≤ b
  · exact depth_general_bound G hG hm hmG hL h4
  by_cases h3 : ∃ b ∈ G, 3 * m ≤ b
  · exact depth_four_bound G hG hm hmG hL h3
      (fun b hb => lt_of_not_ge (fun h => h4 ⟨b, hb, h⟩))
  by_cases h2 : ∃ b ∈ G, 2 * m ≤ b
  · exact depth_three_of_charging UpperGapInversions.gap_charge G m hG hm hmG hL h2
      (fun b hb => lt_of_not_ge (fun h => h3 ⟨b, hb, h⟩)) hrect'
  exact begins_below_twice G m hm hL hG.1
    (fun b hb => lt_of_not_ge (fun h => h2 ⟨b, hb, h⟩))

end OMA.R_oeis_a130519_R1

theorem OMA.solution : type_of% @OMA.S_oeis_a130519.main :=
  OMA.R_oeis_a130519_R1.complete_solution
