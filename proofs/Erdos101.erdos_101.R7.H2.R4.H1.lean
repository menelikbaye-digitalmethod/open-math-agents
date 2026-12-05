import OMAReductions.R_Erdos101_erdos_101_R7_H2_R4

open EuclideanGeometry
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R4.H1 := by
  intro η hη
  refine ⟨3 * η / 64, by positivity, fun Z Q hQ hdense => ?_⟩
  let good (f : Z → Fin 4) (F : Finset ℝ²) : Prop :=
    Function.Injective (fun x : {x : Z // x.1 ∈ F} => f x.1)
  have hsubF (F : Finset ℝ²) (hs : F ⊆ Z) : Fintype.card {x : Z // x.1 ∈ F} = F.card := by
    rw [← Fintype.card_coe F]
    exact Fintype.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, hs x.2⟩, x.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hcnt : ∀ F ∈ Q, 3 * 4 ^ Z.card ≤ 32 * (Finset.univ.filter (fun f : Z → Fin 4 => good f F)).card := by
    intro F hF
    obtain ⟨hs, h4⟩ := hQ F hF
    have h4Z : 4 ≤ Z.card := h4 ▸ Finset.card_le_card hs
    have hcp : Fintype.card {x : Z // x.1 ∈ F} = 4 := (hsubF F hs).trans h4
    have hcnp : Fintype.card {x : Z // ¬ x.1 ∈ F} = Z.card - 4 := by
      rw [Fintype.card_subtype_compl, hcp, Fintype.card_coe]
    have e0 : {f : Z → Fin 4 // good f F} ≃
        {gh : ({x : Z // x.1 ∈ F} → Fin 4) × ({x : Z // ¬ x.1 ∈ F} → Fin 4) // Function.Injective gh.1} :=
      (Equiv.piEquivPiSubtypeProd (fun x : Z => x.1 ∈ F) (fun _ => Fin 4)).subtypeEquiv fun _ => Iff.rfl
    have hc : (Finset.univ.filter (fun f : Z → Fin 4 => good f F)).card = 24 * 4 ^ (Z.card - 4) := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e0,
        Nat.card_congr Equiv.prodSubtypeFstEquivSubtypeProd, Nat.card_prod,
        Nat.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _), Nat.card_eq_fintype_card,
        Fintype.card_embedding_eq, Nat.card_eq_fintype_card, Fintype.card_fun, hcp, hcnp, Fintype.card_fin]
      rfl
    rw [hc, show 4 ^ Z.card = 256 * 4 ^ (Z.card - 4) by
      rw [show (256 : ℕ) = 4 ^ 4 by decide, ← pow_add]; congr 1; omega]
    omega
  have hcmp : ∑ _f : Z → Fin 4, 3 * Q.card ≤ ∑ f : Z → Fin 4, 32 * (Q.filter (good f)).card := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
      smul_eq_mul, ← Finset.mul_sum]
    have hsw : ∑ f : Z → Fin 4, (Q.filter (good f)).card =
        ∑ F ∈ Q, (Finset.univ.filter (fun f : Z → Fin 4 => good f F)).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    rw [hsw, Finset.mul_sum, show 4 ^ Z.card * (3 * Q.card) = Q.card * (3 * 4 ^ Z.card) by ring,
      ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hcnt
  obtain ⟨f, -, hf⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hcmp
  let Q1 := Q.filter (good f)
  let ρ := 3 * η / 64
  let Fam := Z.powerset.filter (fun X => (Q1.card : ℝ) - ρ * Z.card * (Z.card - X.card) ≤ (Q1.filter (· ⊆ X)).card)
  have hZF : Z ∈ Fam := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset_self Z, ?_⟩
    rw [Finset.filter_true_of_mem (fun F hF => (hQ F (Finset.mem_of_mem_filter F hF)).1)]; simp [Q1]
  obtain ⟨X, hXF, hXmin⟩ := Finset.exists_min_image Fam Finset.card ⟨Z, hZF⟩
  obtain ⟨hXZp, hXpot⟩ := Finset.mem_filter.mp hXF
  have hXZ : X ⊆ Z := Finset.mem_powerset.mp hXZp
  let g (z : ℝ²) : Fin 4 := if h : z ∈ Z then f ⟨z, h⟩ else 0
  let Zc (i : Fin 4) := X.filter (fun z => g z = i)
  have hdisj : ∀ i j, i ≠ j → Disjoint (Zc i) (Zc j) := fun i j hij =>
    Finset.disjoint_left.mpr fun _ h1 h2 => hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hunion : Zc 0 ∪ Zc 1 ∪ Zc 2 ∪ Zc 3 = X := by
    ext z; simp only [Zc, Finset.mem_union, Finset.mem_filter]
    refine ⟨?_, fun hz => ?_⟩
    · rintro (((h | h) | h) | h) <;> exact h.1
    · rcases (show ∀ c : Fin 4, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by decide) (g z) with h | h | h | h <;> simp [hz, h]
  refine ⟨Zc 0, Zc 1, Zc 2, Zc 3, Q1.filter (· ⊆ X),
    (Finset.filter_subset _ _).trans hXZ, (Finset.filter_subset _ _).trans hXZ,
    (Finset.filter_subset _ _).trans hXZ, (Finset.filter_subset _ _).trans hXZ,
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _),
    hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 0 3 (by decide),
    hdisj 1 2 (by decide), hdisj 1 3 (by decide), hdisj 2 3 (by decide), ?_, ?_, ?_⟩
  · have hQ1R : (3 : ℝ) * Q.card ≤ 32 * Q1.card := by exact_mod_cast hf
    have hXc : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
    have : 0 ≤ ρ * Z.card * X.card := by positivity
    dsimp only [ρ] at *; nlinarith
  · intro F hF
    obtain ⟨hFQ1, hFX⟩ := Finset.mem_filter.mp hF
    obtain ⟨hFQ, hg⟩ := Finset.mem_filter.mp hFQ1
    obtain ⟨hFZ, hF4⟩ := hQ F hFQ
    have hbij := (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hg, by rw [hsubF F hFZ, hF4, Fintype.card_fin]⟩
    have h1 : ∀ i, (F ∩ Zc i).card = 1 := fun i => by
      obtain ⟨x, hx⟩ := hbij.2 i
      refine Finset.card_eq_one.mpr ⟨x.1.1, ?_⟩
      ext y; simp only [Zc, Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hyF, hyX, hgy⟩ => congrArg (fun z => z.1.1)
          (@hg ⟨⟨y, hXZ hyX⟩, hyF⟩ x (by simpa [g, hXZ hyX] using hgy.trans hx.symm)),
        fun hy => by subst hy; exact ⟨x.2, hFX x.2, by simpa [g, x.1.2] using hx⟩⟩
    rw [hunion]; exact ⟨hFX, h1 0, h1 1, h1 2, h1 3⟩
  · rw [hunion]; intro z hz
    by_contra! hlt
    have hE : Q1.filter (· ⊆ X.erase z) = (Q1.filter (· ⊆ X)).filter (fun F => z ∉ F) := by
      ext F; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans (Finset.erase_subset _ _)⟩, fun h => Finset.notMem_erase z X (h2 h)⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun x hx => Finset.mem_erase.mpr ⟨fun e => h3 (e ▸ hx), h2 hx⟩⟩⟩
    have hsp : (((Q1.filter (· ⊆ X)).filter (fun F => z ∈ F)).card : ℝ) + ((Q1.filter (· ⊆ X.erase z)).card : ℝ) =
        (Q1.filter (· ⊆ X)).card := by
      rw [hE]; exact_mod_cast Finset.card_filter_add_card_filter_not (fun F : Finset ℝ² => z ∈ F)
    have hX1 : 1 ≤ X.card := Finset.card_pos.mpr ⟨z, hz⟩
    have hmem : X.erase z ∈ Fam := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hXZ), ?_⟩
      rw [Finset.card_erase_of_mem hz, Nat.cast_sub hX1, Nat.cast_one]
      dsimp only [ρ] at *; nlinarith
    have := hXmin (X.erase z) hmem
    rw [Finset.card_erase_of_mem hz] at this; omega
