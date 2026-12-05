import FormalConjectures.ErdosProblems.«862»

/-! Shorter proof of `Erdos862.erdos_862.variants.lower_bound` via Ruzsa Sidon sets and
widely separated lifts extended to maximal Sidon sets. -/

open Finset Filter

private lemma ruzsa_sidon (p : ℕ) (hp : p.Prime) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 (p * (p - 1)) ∧ IsSidon (A : Set ℕ) ∧ A.card = p - 1 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  have : Fact (q + 1).Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod (q + 1))ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units (q + 1)] at hg; simp at hg
  let u (i : ℕ) : ZMod (q + 1) := (g ^ i : (ZMod (q + 1))ˣ)
  let k (i : ℕ) := (i + (q + 1) - (u i).val) % (q + 1)
  let f (i : ℕ) := 1 + i + q * k i
  have hq1 : ((q : ℕ) : ZMod (q + 1)) = -1 := by
    have h0 : ((q + 1 : ℕ) : ZMod (q + 1)) = 0 := ZMod.natCast_self _; push_cast at h0; linear_combination h0
  have hfcast (i : ℕ) : ((f i : ℕ) : ZMod (q + 1)) = 1 + u i := by
    have hval : (u i).val ≤ i + (q + 1) := (ZMod.val_lt (u i)).le.trans (Nat.le_add_left _ _)
    have hk : ((k i : ℕ) : ZMod (q + 1)) = (i : ZMod (q + 1)) - u i := by
      rw [ZMod.natCast_mod, Nat.cast_sub hval, Nat.cast_add, ZMod.natCast_self, ZMod.natCast_zmod_val]; ring
    dsimp [f]; push_cast; rw [hq1, hk]; ring
  have hu_inj {a b} (ha : a < q) (hb : b < q) (h : u a = u b) : a = b :=
    Nat.ModEq.eq_of_lt_of_lt (hg ▸ pow_eq_pow_iff_modEq.1 (Units.ext h)) ha hb
  refine ⟨(range q).image f, fun x hx => ?_, fun x hx y hy z hz w hw hsum => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    have hi' := mem_range.1 hi; have hki : k i < q + 1 := Nat.mod_lt _ (Nat.succ_pos q)
    rw [mem_Icc]; exact ⟨by dsimp [f]; omega, by dsimp [f]; nlinarith⟩
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_coe.1 hx); obtain ⟨b, hb, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    obtain ⟨c, hc, rfl⟩ := mem_image.1 (mem_coe.1 hz); obtain ⟨d, hd, rfl⟩ := mem_image.1 (mem_coe.1 hw)
    have ha' := mem_range.1 ha; have hb' := mem_range.1 hb
    have hc' := mem_range.1 hc; have hd' := mem_range.1 hd
    have hmod : a + c ≡ b + d [MOD q] := by
      have e : a + c + q * (k a + k c) = b + d + q * (k b + k d) := by
        dsimp [f] at hsum; rw [Nat.mul_add, Nat.mul_add]; omega
      simpa [Nat.ModEq, Nat.add_mul_mod_self_left] using congrArg (· % q) e
    have hprod : u a * u c = u b * u d := by
      change ((g ^ a : (ZMod (q + 1))ˣ) : ZMod (q + 1)) * _ = _
      rw [← Units.val_mul, ← Units.val_mul, ← pow_add, ← pow_add, pow_eq_pow_iff_modEq.2 (hg.symm ▸ hmod)]
    have hadd : u a + u c = u b + u d := by
      have e := congrArg (Nat.cast : ℕ → ZMod (q + 1)) hsum
      simp only [Nat.cast_add, hfcast] at e; linear_combination e
    rcases mul_eq_zero.1 (show (u a - u b) * (u a - u d) = 0 by linear_combination u a * hadd - hprod) with h | h
    · have hab := hu_inj ha' hb' (sub_eq_zero.1 h)
      have hcd := hu_inj hc' hd' (add_left_cancel (hab ▸ hadd))
      exact Or.inl ⟨by rw [hab], by rw [hcd]⟩
    · have had := hu_inj ha' hd' (sub_eq_zero.1 h)
      have hcb := hu_inj hc' hb' (by rw [had] at hadd; linear_combination hadd)
      exact Or.inr ⟨by rw [had], by rw [hcb]⟩
  · rw [card_image_of_injOn fun i hi j hj hij => by
      have h1 : (1 + i) % q = (1 + j) % q := by
        simpa [f, Nat.add_mul_mod_self_left] using congrArg (· % q) hij
      exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' 1 h1)
        (mem_range.1 (mem_coe.1 hi)) (mem_range.1 (mem_coe.1 hj)), card_range]; simp

private lemma count_max_sidon {N M : ℕ} (hn : 3 * M + 1 ≤ N) (B : Finset ℕ)
    (hb : B ⊆ Icc 1 M) (hs : IsSidon (B : Set ℕ)) {w : ℕ} (hw : w ∈ B) :
    2 ^ (B.card - 1) ≤ Erdos862.numMaximalSidonSets N := by
  classical
  let D := 2 * M + 1
  let seed (T : Finset ℕ) := (B \ T) ∪ (insert w T).image (· + D)
  let F := (B.erase w).powerset
  let G := (Icc 1 N).powerset.filter fun A : Finset ℕ => Set.IsMaximalSidonSetIn (A : Set ℕ) N
  have ext (T : Finset ℕ) (ht : T ∈ F) : ∃ A ∈ G, seed T ⊆ A := by
    let Lift (a x : ℕ) := (x = a ∧ a ∉ T) ∨ (x = a + D ∧ (a ∈ T ∨ a = w))
    have rep {x} (hx : x ∈ seed T) : ∃ a ∈ B, Lift a x := by
      rcases mem_union.1 hx with lo | hi
      · exact ⟨x, (mem_sdiff.1 lo).1, Or.inl ⟨rfl, (mem_sdiff.1 lo).2⟩⟩
      · obtain ⟨a, ha, rfl⟩ := mem_image.1 hi
        rcases mem_insert.1 ha with h | ha
        · exact ⟨a, h ▸ hw, Or.inr ⟨rfl, Or.inr h⟩⟩
        · exact ⟨a, mem_of_mem_erase (mem_powerset.1 ht ha), Or.inr ⟨rfl, Or.inl ha⟩⟩
    have hsub : seed T ⊆ Icc 1 N := fun x hx => by
      obtain ⟨a, ha, h⟩ := rep hx; have := mem_Icc.1 (hb ha)
      rcases h with h | h <;> exact mem_Icc.2 (by omega)
    have hsid : IsSidon (seed T : Set ℕ) := fun x hx u hu y hy v hv h => by
      obtain ⟨a, ha, hx'⟩ := rep hx; obtain ⟨b, hb', hy'⟩ := rep hy
      obtain ⟨c, hc, hu'⟩ := rep hu; obtain ⟨d, hd, hv'⟩ := rep hv
      have heq : a + b = c + d := by
        have := mem_Icc.1 (hb ha); have := mem_Icc.1 (hb hb')
        have := mem_Icc.1 (hb hc); have := mem_Icc.1 (hb hd)
        rcases hx' with h1 | h1 <;> rcases hy' with h2 | h2 <;>
          rcases hu' with h3 | h3 <;> rcases hv' with h4 | h4 <;> omega
      have same {a b x y u v} (hx : Lift a x) (hy : Lift b y) (hu : Lift a u) (hv : Lift b v)
          (h : x + y = u + v) : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
        by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;> simp [Lift, ha, hb] at hx hy hu hv <;> omega
      rcases hs a ha c hc b hb' d hd heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact same hx' hy' hu' hv' h
      · exact (same hx' hy' hv' hu' (h.trans (Nat.add_comm ..))).symm
    obtain ⟨A, hA, hmax⟩ := ((Icc 1 N).powerset.filter fun C => seed T ⊆ C ∧ IsSidon (C : Set ℕ)).exists_max_image
      Finset.card ⟨seed T, by simp [hsub, hsid]⟩
    simp only [mem_filter, mem_powerset] at hA
    refine ⟨A, mem_filter.2 ⟨mem_powerset.2 hA.1, fun x hx => mem_Icc.1 (hA.1 hx), hA.2.2,
      fun x hx hxa hnew => ?_⟩, hA.2.1⟩
    have hm := hmax (insert x A) (mem_filter.2 ⟨mem_powerset.2 (insert_subset (mem_Icc.2 hx) hA.1),
      hA.2.1.trans (subset_insert ..), by simpa [Set.union_singleton] using hnew⟩)
    rw [card_insert_of_notMem hxa] at hm; omega
  choose! f hf hsub using ext
  have hrec (T : Finset ℕ) (ht : T ∈ F) (a : ℕ) (ha : a ∈ B.erase w) : a ∈ T ↔ a + D ∈ f T := by
    have inc := hsub T ht
    have hH {x} (hx : x ∈ insert w T) : x + D ∈ f T := inc (mem_union_right _ (mem_image_of_mem _ hx))
    refine ⟨fun h => hH (mem_insert_of_mem h), fun h => by_contra fun hnot => ?_⟩
    have hL {x} (hx : x ∈ B) (hx' : x ∉ T) : x ∈ f T := inc (mem_union_left _ (mem_sdiff.2 ⟨hx, hx'⟩))
    have wnot : w ∉ T := fun h => notMem_erase w B (mem_powerset.1 ht h)
    have bad := (mem_filter.1 (hf T ht)).2.2.1 a (hL (mem_of_mem_erase ha) hnot) w (hL hw wnot)
      (w + D) (hH (mem_insert_self ..)) (a + D) h (by omega)
    have := (mem_erase.1 ha).1; dsimp [D] at bad; omega
  have inj : Set.InjOn f F := fun T ht U hu heq => by
    ext a; by_cases ha : a ∈ B.erase w
    · rw [hrec T ht a ha, hrec U hu a ha, heq]
    · exact iff_of_false (fun h => ha (mem_powerset.1 ht h)) (fun h => ha (mem_powerset.1 hu h))
  have eq : (G : Set (Finset ℕ)) = {A : Finset ℕ | A ⊆ Icc 1 N ∧ Set.IsMaximalSidonSetIn (A : Set ℕ) N} := by
    ext A; simp [G]
  rw [Erdos862.numMaximalSidonSets, ← eq, Set.ncard_coe_finset]
  simpa [F, card_erase_of_mem hw] using card_le_card_of_injOn f hf inj

theorem OMA.solution : type_of% @Erdos862.erdos_862.variants.lower_bound := by
  intro ε hε
  filter_upwards [eventually_ge_atTop 1600] with N hN
  let t := N.sqrt / 4
  have ht0 : 40 ≤ N.sqrt := Nat.le_sqrt.2 (by simpa using hN)
  have ht : 10 ≤ t := by dsimp [t]; omega
  obtain ⟨p, hp, hpt, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul t (by omega)
  obtain ⟨B, hB, hs, hcard⟩ := ruzsa_sidon p hp
  obtain ⟨w, hw⟩ := card_pos.1 (show 0 < B.card by rw [hcard]; omega)
  have hn' : 3 * (p * (p - 1)) + 1 ≤ N := by
    have h4 : 4 * t ≤ N.sqrt := by dsimp [t]; omega
    have := Nat.mul_le_mul hp2 hp2; have := Nat.mul_le_mul h4 h4
    have := Nat.mul_le_mul_left p (Nat.sub_le p 1); nlinarith [Nat.sqrt_le N]
  have hsqrt : Real.sqrt N ≤ (N.sqrt : ℝ) + 1 := by
    have hr : (N : ℝ) < ((N.sqrt : ℝ) + 1) * ((N.sqrt : ℝ) + 1) := by
      exact_mod_cast Nat.sqrt_lt.1 (show N.sqrt < N.sqrt + 1 by omega)
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N), Real.sqrt_nonneg (N : ℝ)]
  have hrup : (N.sqrt : ℝ) + 1 ≤ 4 * (t : ℝ) + 4 := by exact_mod_cast (show N.sqrt + 1 ≤ 4 * t + 4 by dsimp [t]; omega)
  have he : (0.16 - ε) * Real.sqrt N ≤ ((B.card - 1 : ℕ) : ℝ) := by
    have hb : (t : ℝ) ≤ ((B.card - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show t ≤ (B.card - 1) + 1 by rw [hcard]; omega)
    have ht' : (10 : ℝ) ≤ t := by exact_mod_cast ht
    nlinarith [mul_nonneg hε.le (Real.sqrt_nonneg (N : ℝ))]
  rw [← Real.sqrt_eq_rpow]
  calc (2 : ℝ) ^ ((0.16 - ε) * Real.sqrt N) ≤ 2 ^ ((B.card - 1 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) he
    _ = (2 : ℝ) ^ (B.card - 1) := Real.rpow_natCast ..
    _ ≤ _ := by exact_mod_cast count_max_sidon hn' B hB hs hw
