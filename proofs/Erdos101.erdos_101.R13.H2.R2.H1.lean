import OMAReductions.R_Erdos101_erdos_101_R13_H2_R2

open EuclideanGeometry Finset
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R13_H2_R2.H1 := fun η hη => by
  let ρ := 3 * η / 64
  have hρ : 0 < ρ := by positivity
  refine ⟨ρ, hρ, fun P Q hQ hQd => ?_⟩
  let D (p q : ℝ²) := p 0 * q 0 + p 1 * q 1 = 1
  let B (q : ℝ²) := P.filter (D · q)
  let good (f : P → Fin 4) (q : ℝ²) := Function.Injective fun x : {x : P // x.1 ∈ B q} => f x.1
  have hsubB (q : ℝ²) : Fintype.card {x : P // x.1 ∈ B q} = (B q).card := by
    rw [← Fintype.card_coe (B q)]
    exact Fintype.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, mem_of_mem_filter x.1 x.2⟩, x.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hcnt : ∀ q ∈ Q, 3 * 4 ^ P.card ≤ 32 * (univ.filter (good · q)).card := fun q hq => by
    have h4 := hQ q hq
    have h4P : 4 ≤ P.card := h4 ▸ card_le_card (filter_subset _ _)
    have hcp : Fintype.card {x : P // x.1 ∈ B q} = 4 := (hsubB q).trans h4
    have hcnp : Fintype.card {x : P // ¬ x.1 ∈ B q} = P.card - 4 := by
      rw [Fintype.card_subtype_compl, hcp, Fintype.card_coe]
    have e0 : {f : P → Fin 4 // good f q} ≃
        {gh : ({x : P // x.1 ∈ B q} → Fin 4) × ({x : P // ¬ x.1 ∈ B q} → Fin 4) // Function.Injective gh.1} :=
      (Equiv.piEquivPiSubtypeProd (fun x : P => x.1 ∈ B q) fun _ => Fin 4).subtypeEquiv fun _ => Iff.rfl
    have hc : (univ.filter (good · q)).card = 24 * 4 ^ (P.card - 4) := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e0,
        Nat.card_congr Equiv.prodSubtypeFstEquivSubtypeProd, Nat.card_prod,
        Nat.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _), Nat.card_eq_fintype_card,
        Fintype.card_embedding_eq, Nat.card_eq_fintype_card, Fintype.card_fun, hcp, hcnp, Fintype.card_fin]
      rfl
    rw [hc, show 4 ^ P.card = 256 * 4 ^ (P.card - 4) by
      rw [show (256 : ℕ) = 4 ^ 4 by decide, ← pow_add]; congr 1; omega]; omega
  have hcmp : ∑ _ : P → Fin 4, 3 * Q.card ≤ ∑ f : P → Fin 4, 32 * (Q.filter (good f)).card := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, smul_eq_mul, ← mul_sum,
      show ∑ f : P → Fin 4, (Q.filter (good f)).card = ∑ q ∈ Q, (univ.filter (good · q)).card by
        simp only [card_filter]; exact sum_comm,
      mul_sum, show 4 ^ P.card * (3 * Q.card) = Q.card * (3 * 4 ^ P.card) by ring, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum hcnt
  obtain ⟨f, -, hf⟩ := exists_le_of_sum_le univ_nonempty hcmp
  let g (p : ℝ²) : Fin 4 := if h : p ∈ P then f ⟨p, h⟩ else 0
  let A (i : Fin 4) := P.filter (g · = i)
  let Qrb := Q.filter (good f)
  have hrb : ∀ q ∈ Qrb, ∀ i, ((A i).filter (D · q)).card = 1 := fun q hq i => by
    obtain ⟨hqQ, hg⟩ := mem_filter.1 hq
    obtain ⟨x, hx⟩ := ((Fintype.bijective_iff_injective_and_card _).2
      ⟨hg, by rw [hsubB q, hQ q hqQ, Fintype.card_fin]⟩).2 i
    refine card_eq_one.2 ⟨x.1.1, ?_⟩
    ext y; simp only [A, mem_filter, mem_singleton]
    refine ⟨fun ⟨⟨hyP, hgy⟩, hdot⟩ => congrArg (·.1.1)
      (@hg ⟨⟨y, hyP⟩, mem_filter.2 ⟨hyP, hdot⟩⟩ x (by simpa [g, hyP] using hgy.trans hx.symm)),
      fun hy => hy ▸ ⟨⟨x.1.2, by simpa [g, x.1.2] using hx⟩, (mem_filter.1 x.2).2⟩⟩
  let Qof (S : Finset ℝ²) := Qrb.filter fun q => ∀ i, ((A i ∩ S).filter (D · q)).card = 1
  let valid := P.powerset.filter fun S => ρ * P.card ^ 2 + S.card * (ρ * P.card) ≤ (Qof S).card
  have hPval : P ∈ valid := by
    refine mem_filter.2 ⟨mem_powerset.2 Subset.rfl, ?_⟩
    have hQP : Qof P = Qrb := by
      ext q; simp only [Qof, mem_filter, and_iff_left_iff_imp]; intro hq i
      rw [inter_eq_left.2 (filter_subset _ _)]; exact hrb q hq i
    have h32 : (3 * Q.card : ℝ) ≤ 32 * Qrb.card := by exact_mod_cast hf
    rw [hQP]; dsimp [ρ]; nlinarith
  obtain ⟨S, hSm, hSmin⟩ := exists_min_image valid card ⟨P, hPval⟩
  obtain ⟨hSP, hSfeas⟩ := mem_filter.1 hSm
  have hdisj (i j : Fin 4) (hij : i ≠ j) : Disjoint (A i ∩ S) (A j ∩ S) :=
    disjoint_left.2 fun _ h1 h2 => hij ((mem_filter.1 (mem_inter.1 h1).1).2.symm.trans (mem_filter.1 (mem_inter.1 h2).1).2)
  refine ⟨A 0 ∩ S, A 1 ∩ S, A 2 ∩ S, A 3 ∩ S, Qof S,
    inter_subset_left.trans (filter_subset _ _), inter_subset_left.trans (filter_subset _ _),
    inter_subset_left.trans (filter_subset _ _), inter_subset_left.trans (filter_subset _ _),
    (filter_subset _ _).trans (filter_subset _ _),
    hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 0 3 (by decide),
    hdisj 1 2 (by decide), hdisj 1 3 (by decide), hdisj 2 3 (by decide),
    by nlinarith [show (0 : ℝ) ≤ S.card * (ρ * P.card) by positivity],
    fun q hq => ⟨(mem_filter.1 hq).2 0, (mem_filter.1 hq).2 1, (mem_filter.1 hq).2 2, (mem_filter.1 hq).2 3⟩,
    fun p hp => ?_⟩
  have hpS : p ∈ S := by
    simp only [mem_union, mem_inter] at hp
    rcases hp with (((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
  have hnot : S.erase p ∉ valid := fun hm => by
    have := hSmin (S.erase p) hm; have := card_erase_add_one hpS; omega
  have hlt : ((Qof (S.erase p)).card : ℝ) < ρ * P.card ^ 2 + (S.erase p).card * (ρ * P.card) :=
    lt_of_not_ge fun hge => hnot (mem_filter.2 ⟨mem_powerset.2 ((erase_subset p S).trans (mem_powerset.1 hSP)), hge⟩)
  have hsub : (Qof S).filter (fun q => ¬ D p q) ⊆ Qof (S.erase p) := fun q hq => by
    obtain ⟨hqS, hnp⟩ := mem_filter.1 hq
    obtain ⟨hqrb, hall⟩ := mem_filter.1 hqS
    refine mem_filter.2 ⟨hqrb, fun i => ?_⟩
    rw [show (A i ∩ S.erase p).filter (D · q) = (A i ∩ S).filter (D · q) by
      ext b; simp only [mem_filter, mem_inter, mem_erase]
      exact ⟨fun ⟨⟨h1, _, h2⟩, h3⟩ => ⟨⟨h1, h2⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, fun e => hnp (e ▸ h3), h2⟩, h3⟩⟩]
    exact hall i
  have hcs := card_filter_add_card_filter_not (s := Qof S) (D p)
  have hle := card_le_card hsub
  have hc1 : ((S.erase p).card : ℝ) + 1 = S.card := by exact_mod_cast card_erase_add_one hpS
  have hc2 : ((Qof S).card : ℝ) ≤ ((Qof S).filter (D p)).card + (Qof (S.erase p)).card := by
    exact_mod_cast (by omega : (Qof S).card ≤ ((Qof S).filter (D p)).card + (Qof (S.erase p)).card)
  nlinarith
