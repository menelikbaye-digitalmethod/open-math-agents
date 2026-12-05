import OMAReductions.R_Erdos101_erdos_101_R13_H2_R3

open EuclideanGeometry Finset
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R13_H2_R3.H1 := fun P Q hQ => by
  let B (q : ℝ²) := P.filter fun p => p 0 * q 0 + p 1 * q 1 = 1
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
  let Pc (i : Fin 4) := P.filter (g · = i)
  have hdisj (i j) (hij : i ≠ j) : Disjoint (Pc i) (Pc j) :=
    disjoint_left.2 fun _ h1 h2 => hij ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
  have hunion : Pc 0 ∪ Pc 1 ∪ Pc 2 ∪ Pc 3 = P := by
    ext p; simp only [Pc, mem_union, mem_filter]
    exact ⟨by rintro (((h | h) | h) | h) <;> exact h.1, fun hp => by
      rcases (by decide : ∀ c : Fin 4, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) (g p) with h | h | h | h <;> simp [hp, h]⟩
  have hrb : ∀ q ∈ Q.filter (good f), ∀ i, ((Pc i).filter fun p => p 0 * q 0 + p 1 * q 1 = 1).card = 1 :=
    fun q hq i => by
    obtain ⟨hqQ, hg⟩ := mem_filter.1 hq
    obtain ⟨x, hx⟩ := ((Fintype.bijective_iff_injective_and_card _).2
      ⟨hg, by rw [hsubB q, hQ q hqQ, Fintype.card_fin]⟩).2 i
    refine card_eq_one.2 ⟨x.1.1, ?_⟩
    ext y; simp only [Pc, mem_filter, mem_singleton]
    exact ⟨fun ⟨⟨hyP, hgy⟩, hdot⟩ => congrArg (·.1.1)
      (@hg ⟨⟨y, hyP⟩, mem_filter.2 ⟨hyP, hdot⟩⟩ x (by simpa [g, hyP] using hgy.trans hx.symm)),
      fun hy => hy ▸ ⟨⟨x.1.2, by simpa [g, x.1.2] using hx⟩, (mem_filter.1 x.2).2⟩⟩
  exact ⟨Pc 0, Pc 1, Pc 2, Pc 3, Q.filter (good f), filter_subset _ _, filter_subset _ _,
    filter_subset _ _, filter_subset _ _, filter_subset _ _, hunion,
    hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 0 3 (by decide),
    hdisj 1 2 (by decide), hdisj 1 3 (by decide), hdisj 2 3 (by decide), hf,
    fun q hq => ⟨hrb q hq 0, hrb q hq 1, hrb q hq 2, hrb q hq 3⟩⟩
