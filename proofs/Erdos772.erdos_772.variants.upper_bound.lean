import FormalConjectures.ErdosProblems.«772»

/-!
Mixed-radix additive grid proof of `Erdos772.H k n ≤ 8 * n ^ (2/3)` for `k ≥ 4`.
-/

open Filter Finset AdditiveCombinatorics

theorem OMA.solution : type_of% @Erdos772.erdos_772.variants.upper_bound := by
  classical
  refine ⟨8, fun k hk => ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  set x : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  set a : ℕ := ⌈x⌉₊
  have hnx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx1 : 1 ≤ x := Real.one_le_rpow hnx (by norm_num)
  have ha0 : 0 < a := Nat.ceil_pos.mpr (by linarith)
  have ha1 : x ≤ a := Nat.le_ceil x
  have ha2 : (a : ℝ) ≤ 2 * x := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have hcube : x ^ 3 = n := by
    dsimp [x]; rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n),
      show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
  have hsqx : x ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
    dsimp [x]; rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), show (1 / 3 : ℝ) * (2 : ℕ) = 2 / 3 by norm_num]
  have hsize : n ≤ a ^ 3 := by
    have : x ^ 3 ≤ (a : ℝ) ^ 3 := by gcongr
    rw [hcube] at this; exact_mod_cast this
  set B := 2 * a ^ 4 + 1
  let enc (p : Fin a × Fin (a ^ 2)) : ℕ := p.1.1 ^ 2 + B * (p.1.1 + B * (p.2.1 ^ 2 + B * p.2.1))
  have hsplit {l r s t : ℕ} (hl : l < B) (hr : r < B) (he : l + B * s = r + B * t) : l = r ∧ s = t := by
    have hlr : l = r := by
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hr] using
        congrArg (· % B) he
    exact ⟨hlr, Nat.mul_left_cancel (by omega) (Nat.add_left_cancel (hlr ▸ he))⟩
  have hpair {i j k l : ℕ} (hs : i + j = k + l) (hq : i ^ 2 + j ^ 2 = k ^ 2 + l ^ 2) :
      (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
    have hp : i * j = k * l := by nlinarith [congrArg (· ^ 2) hs]
    have h0 : ((i : ℤ) - k) * ((i : ℤ) - l) = 0 := by
      have hsz : (i : ℤ) + j = k + l := by exact_mod_cast hs
      have hpz : (i : ℤ) * j = k * l := by exact_mod_cast hp
      nlinarith
    rcases mul_eq_zero.mp h0 with h | h
    · exact .inl ⟨by exact_mod_cast sub_eq_zero.mp h, by omega⟩
    · exact .inr ⟨by exact_mod_cast sub_eq_zero.mp h, by omega⟩
  have hrec {p q u v : Fin a × Fin (a ^ 2)} (he : enc p + enc q = enc u + enc v) :
      ((p.1 = u.1 ∧ q.1 = v.1) ∨ (p.1 = v.1 ∧ q.1 = u.1)) ∧
      ((p.2 = u.2 ∧ q.2 = v.2) ∨ (p.2 = v.2 ∧ q.2 = u.2)) := by
    have hlt {c d : ℕ} (hc : c ≤ a ^ 2) (hd : d ≤ a ^ 2) : c ^ 2 + d ^ 2 < B ∧ c + d < B := by
      have : c ^ 2 ≤ a ^ 4 := by nlinarith
      have : d ^ 2 ≤ a ^ 4 := by nlinarith
      have : 1 ≤ a ^ 2 := by nlinarith
      have : a ^ 2 ≤ a ^ 4 := by nlinarith
      exact ⟨by omega, by omega⟩
    have h1 (f : Fin a) : f.1 ≤ a ^ 2 := f.2.le.trans (by nlinarith)
    have h2 (f : Fin (a ^ 2)) : f.1 ≤ a ^ 2 := f.2.le
    have h' : p.1.1 ^ 2 + q.1.1 ^ 2 + B * (p.1.1 + q.1.1 + B * (p.2.1 ^ 2 + q.2.1 ^ 2 + B * (p.2.1 + q.2.1))) =
        u.1.1 ^ 2 + v.1.1 ^ 2 + B * (u.1.1 + v.1.1 + B * (u.2.1 ^ 2 + v.2.1 ^ 2 + B * (u.2.1 + v.2.1))) := by
      convert he using 1 <;> dsimp [enc] <;> ring
    obtain ⟨hrq, h'⟩ := hsplit (hlt (h1 p.1) (h1 q.1)).1 (hlt (h1 u.1) (h1 v.1)).1 h'
    obtain ⟨hrs, h'⟩ := hsplit (hlt (h1 p.1) (h1 q.1)).2 (hlt (h1 u.1) (h1 v.1)).2 h'
    obtain ⟨hcq, hcs⟩ := hsplit (hlt (h2 p.2) (h2 q.2)).1 (hlt (h2 u.2) (h2 v.2)).1 h'
    simp only [Fin.ext_iff]
    exact ⟨hpair hrs hrq, hpair hcs hcq⟩
  have hinj : Function.Injective enc := fun p q h => by
    obtain ⟨h1, h2⟩ := hrec (p := p) (q := p) (u := q) (v := q) (by rw [h])
    exact Prod.ext (h1.elim And.left And.left) (h2.elim And.left And.left)
  let A : Finset ℕ := univ.image enc
  have hAcard : A.card = a ^ 3 := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  obtain ⟨A', hA', hA'card⟩ := exists_subset_card_eq (hsize.trans_eq hAcard.symm)
  have hRep (m : ℕ) : sumRep (A' : Set ℕ) m ≤ k := by
    have hmon : sumRep (A' : Set ℕ) m ≤ sumRep (A : Set ℕ) m := by
      rw [sumRep_def, sumRep_def]
      exact card_le_card fun p hp => by
        simp only [mem_filter, mem_coe] at hp ⊢; exact ⟨hp.1, hA' hp.2.1, hA' hp.2.2⟩
    refine hmon.trans ((?_ : sumRep (A : Set ℕ) m ≤ 4).trans hk)
    rw [sumRep_def]
    simp only [mem_coe]
    set R := (HasAntidiagonal.antidiagonal m).filter fun p => p.1 ∈ A ∧ p.2 ∈ A
    rcases R.eq_empty_or_nonempty with hR | ⟨w, hw⟩
    · simp [hR]
    · simp only [R, mem_filter, HasAntidiagonal.mem_antidiagonal] at hw
      obtain ⟨hwm, hw1, hw2⟩ := hw
      obtain ⟨u, _, hu⟩ := mem_image.mp hw1; obtain ⟨v, _, hv⟩ := mem_image.mp hw2
      let rows : Finset (Fin a) := {u.1, v.1}; let cols : Finset (Fin (a ^ 2)) := {u.2, v.2}
      refine (card_le_card_of_injOn Prod.fst (t := (rows ×ˢ cols).image enc) (fun z (hz : z ∈ R) => by
        simp only [R, mem_filter, HasAntidiagonal.mem_antidiagonal] at hz
        obtain ⟨p, _, hp⟩ := mem_image.mp hz.2.1; obtain ⟨q, _, hq⟩ := mem_image.mp hz.2.2
        obtain ⟨hr, hc⟩ := hrec (p := p) (q := q) (u := u) (v := v) (by rw [hp, hq, hu, hv, hwm, hz.1])
        exact mem_image.mpr ⟨p, mem_product.mpr ⟨by simpa [rows] using hr.imp And.left And.left,
          by simpa [cols] using hc.imp And.left And.left⟩, hp⟩) (fun x hx y hy hxy => by
        simp only [R, mem_coe, mem_filter, HasAntidiagonal.mem_antidiagonal] at hx hy
        exact Prod.ext hxy (by omega))).trans (card_image_le.trans ?_)
      rw [card_product]
      exact Nat.mul_le_mul (by simpa [rows] using card_insert_le u.1 ({v.1} : Finset (Fin a)))
        (by simpa [cols] using card_insert_le u.2 ({v.2} : Finset (Fin (a ^ 2))))
  have hH : Erdos772.H k n ≤ 2 * a ^ 2 := by
    refine csSup_le' ?_
    rintro r ⟨_, hr⟩
    obtain ⟨S, hS, hsid, hle⟩ := hr A' hA'card hRep
    have hSA : S ⊆ A := hS.trans hA'
    let T := univ.filter fun p : Fin a × Fin (a ^ 2) => enc p ∈ S
    have hST : T.image enc = S := by
      ext m; simp only [T, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨p, hp, h⟩ => h ▸ hp, fun hm => by obtain ⟨p, _, h⟩ := mem_image.mp (hSA hm); exact ⟨p, h.symm ▸ hm, h⟩⟩
    let pick (j : Fin (a ^ 2)) : Fin a := if h : ∃ i, (i, j) ∈ T then h.choose else ⟨0, ha0⟩
    have hpick {p : Fin a × Fin (a ^ 2)} (hp : p ∈ T) : (pick p.2, p.2) ∈ T := by
      have h : ∃ i, (i, p.2) ∈ T := ⟨p.1, hp⟩; simpa [pick, dif_pos h] using h.choose_spec
    let f (p : Fin a × Fin (a ^ 2)) : Fin (a ^ 2) ⊕ (Fin a × Fin a) :=
      if p.1 = pick p.2 then .inl p.2 else .inr (pick p.2, p.1)
    have hf : Set.InjOn f (T : Set _) := fun p hp q hq he => by
      replace hp : p ∈ T := hp; replace hq : q ∈ T := hq
      by_cases hpr : p.1 = pick p.2 <;> by_cases hqr : q.1 = pick q.2
      · have hcol := Sum.inl.inj (by simpa only [f, if_pos hpr, if_pos hqr] using he)
        exact Prod.ext (hpr.trans ((congrArg pick hcol).trans hqr.symm)) hcol
      · simp [f, hpr, hqr] at he
      · simp [f, hpr, hqr] at he
      · obtain ⟨hr1, hr2⟩ := Prod.mk.inj (Sum.inr.inj (by simpa only [f, if_neg hpr, if_neg hqr] using he))
        have hrect : enc p + enc (pick q.2, q.2) = enc q + enc (pick p.2, p.2) := by
          dsimp [enc]; rw [hr1, hr2]; ring
        rcases hsid (enc p) (mem_filter.mp hp).2 (enc q) (mem_filter.mp hq).2
          (enc (pick q.2, q.2)) (mem_filter.mp (hpick hq)).2
          (enc (pick p.2, p.2)) (mem_filter.mp (hpick hp)).2 hrect with h | h
        · exact hinj h.1
        · exact absurd (congrArg Prod.fst (hinj h.1)) hpr
    have hSc : S.card ≤ 2 * a ^ 2 := by
      rw [← hST, card_image_of_injective _ hinj]
      simpa [two_mul, pow_two] using
        card_le_card_of_injOn (t := (univ : Finset (Fin (a ^ 2) ⊕ (Fin a × Fin a)))) f (fun _ _ => mem_univ _) hf
    exact hle.trans hSc
  calc (Erdos772.H k n : ℝ) ≤ 2 * (a : ℝ) ^ 2 := by exact_mod_cast hH
    _ ≤ 2 * (2 * x) ^ 2 := by gcongr
    _ = 8 * (n : ℝ) ^ (2 / 3 : ℝ) := by rw [← hsqx]; ring
