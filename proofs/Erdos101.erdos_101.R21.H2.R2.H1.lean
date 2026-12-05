import OMAReductions.R_Erdos101_erdos_101_R21_H2_R2

namespace OMA.P_Erdos101_erdos_101_R21_H2_R2_H1

open Finset EuclideanGeometry
open scoped BigOperators Classical

private lemma card_rainbow_colorings {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (hA : A.card = 4) :
    32 * (Finset.univ.filter (fun f : α → Fin 4 => ∀ c : Fin 4, (A.filter (fun x => f x = c)).card = 1)).card =
      3 * Fintype.card (α → Fin 4) := by
  let eSplit : (α → Fin 4) ≃ (A → Fin 4) × ({x : α // x ∉ A} → Fin 4) :=
    { toFun := fun f => (fun x => f x.1, fun x => f x.1)
      invFun := fun g x => if h : x ∈ A then g.1 ⟨x, h⟩ else g.2 ⟨x, h⟩
      left_inv := fun f => by ext x; by_cases h : x ∈ A <;> simp [h]
      right_inv := fun ⟨g1, g2⟩ => by ext ⟨x, hx⟩ <;> simp [hx] }
  let goodA : Finset (A → Fin 4) := Finset.univ.filter (fun g => ∀ c : Fin 4,
    (A.filter (fun x => if h : x ∈ A then g ⟨x, h⟩ = c else False)).card = 1)
  have hbij : (Finset.univ.filter (fun f : α → Fin 4 => ∀ c : Fin 4, (A.filter (fun x => f x = c)).card = 1)).card =
      (goodA ×ˢ (Finset.univ : Finset ({x : α // x ∉ A} → Fin 4))).card := by
    refine Finset.card_bij (fun f _ => eSplit f) ?_ ?_ ?_
    · intro f hf
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_⟩, Finset.mem_univ _⟩
      have h1 := (Finset.mem_filter.mp hf).2 c
      have heq : A.filter (fun x => if h : x ∈ A then f x = c else False) = A.filter (fun x => f x = c) := by
        ext x; simp only [Finset.mem_filter]; constructor <;> rintro ⟨hx, h⟩ <;> simp [hx] at h ⊢ <;> exact h
      dsimp only [eSplit, Equiv.coe_fn_mk]; rw [heq]; exact h1
    · intro f1 _ f2 _ h; exact eSplit.injective h
    · intro g hg
      refine ⟨eSplit.symm g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_⟩, eSplit.apply_symm_apply g⟩
      have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hg).1).2 c
      have heq : A.filter (fun x => eSplit.symm g x = c) =
          A.filter (fun x => if h : x ∈ A then g.1 ⟨x, h⟩ = c else False) := by
        ext x; simp only [Finset.mem_filter, eSplit, Equiv.coe_fn_symm_mk]
        constructor <;> rintro ⟨hx, h⟩ <;> simp [hx] at h ⊢ <;> exact h
      rw [heq]; exact h1
  have hgoodA_card : goodA.card = 24 := by
    let eA : A ≃ Fin 4 := A.equivFinOfCardEq hA
    let bij4 : Finset (Fin 4 → Fin 4) := Finset.univ.filter (fun g => Function.Bijective g)
    have hbij4_card : bij4.card = 24 := by decide
    have heq : goodA.card = bij4.card := by
      refine Finset.card_bij (fun g _ => g ∘ eA.symm) ?_ ?_ ?_
      · intro g hg
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hsurj : Function.Surjective (g ∘ eA.symm) := by
          intro c
          have h1 := (Finset.mem_filter.mp hg).2 c
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (A.filter (fun x => if h : x ∈ A then g ⟨x, h⟩ = c else False)).card)
          obtain ⟨hxA, hgx⟩ := Finset.mem_filter.mp hx
          rw [dif_pos hxA] at hgx
          exact ⟨eA ⟨x, hxA⟩, by simp [hgx]⟩
        exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
      · intro g1 _ g2 _ h; funext x; have := congrFun h (eA x); simpa using this
      · intro h hh
        have hbij_h : Function.Bijective h := (Finset.mem_filter.mp hh).2
        refine ⟨h ∘ eA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_⟩, by ext i; simp⟩
        obtain ⟨i0, hi0⟩ := hbij_h.2 c
        have hsing : A.filter (fun x => if hx : x ∈ A then h (eA ⟨x, hx⟩) = c else False) = {(eA.symm i0).1} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hxA, hfx⟩
            rw [dif_pos hxA] at hfx
            have heqi : eA ⟨x, hxA⟩ = i0 := hbij_h.1 (hfx.trans hi0.symm)
            have : (⟨x, hxA⟩ : A) = eA.symm i0 := by rw [← heqi]; simp
            exact congrArg Subtype.val this
          · rintro rfl; refine ⟨(eA.symm i0).2, ?_⟩; rw [dif_pos (eA.symm i0).2]; simpa using hi0
        dsimp only [Function.comp_apply]; rw [hsing, Finset.card_singleton]
    omega
  rw [hbij, Finset.card_product, hgoodA_card, Finset.card_univ]
  have hcard_split : Fintype.card (α → Fin 4) =
      Fintype.card (A → Fin 4) * Fintype.card ({x : α // x ∉ A} → Fin 4) := by
    rw [← Fintype.card_prod]; exact Fintype.card_congr eSplit
  have hcard_A4 : Fintype.card (A → Fin 4) = 256 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hA]; norm_num
  rw [hcard_split, hcard_A4]; ring

private lemma rainbow_4uniform (S : Finset ℝ²) (F : Finset (Finset ℝ²))
    (hF : ∀ e ∈ F, e ⊆ S ∧ e.card = 4) :
    ∃ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ S ∧ V1 ⊆ S ∧ V2 ⊆ S ∧ V3 ⊆ S ∧
      V0 ∪ V1 ∪ V2 ∪ V3 = S ∧
      Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 ∧
      3 * F.card ≤ 32 * (F.filter (fun e =>
        (e ∩ V0).card = 1 ∧ (e ∩ V1).card = 1 ∧
        (e ∩ V2).card = 1 ∧ (e ∩ V3).card = 1)).card := by
  let rainbow : (S → Fin 4) → Finset ℝ² → Prop := fun f e =>
    ∀ c : Fin 4, ((Finset.univ.filter (fun p : S => p.1 ∈ e)).filter (fun p => f p = c)).card = 1
  let goodF : (S → Fin 4) → Finset (Finset ℝ²) := fun f => F.filter (fun e => rainbow f e)
  have hsum : ∑ f : S → Fin 4, 32 * (goodF f).card = Fintype.card (S → Fin 4) * (3 * F.card) := by
    rw [← Finset.mul_sum]
    have h1 : ∑ f : S → Fin 4, (goodF f).card =
        ∑ e ∈ F, (Finset.univ.filter (fun f : S → Fin 4 => rainbow f e)).card := by
      simp only [goodF, Finset.card_filter]; exact Finset.sum_comm
    rw [h1, Finset.mul_sum]
    have h2 : ∀ e ∈ F, 32 * (Finset.univ.filter (fun f : S → Fin 4 => rainbow f e)).card =
        3 * Fintype.card (S → Fin 4) := by
      intro e he
      let Ae : Finset S := Finset.univ.filter (fun p : S => p.1 ∈ e)
      have hAe : Ae.card = 4 := by
        have hbij : Ae.card = e.card := by
          refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro p hp; exact (Finset.mem_filter.mp hp).2
          · intro p1 _ p2 _ h; exact Subtype.ext h
          · intro x hx; exact ⟨⟨x, (hF e he).1 hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
        rw [hbij, (hF e he).2]
      exact card_rainbow_colorings Ae hAe
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]; ring
  have hne : (Finset.univ : Finset (S → Fin 4)).Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨f0, _, hf0_max⟩ := Finset.exists_max_image (Finset.univ : Finset (S → Fin 4))
    (fun f => (goodF f).card) hne
  have hge : 3 * F.card ≤ 32 * (goodF f0).card := by
    have hle : ∑ f : S → Fin 4, 32 * (goodF f).card ≤
        Fintype.card (S → Fin 4) * (32 * (goodF f0).card) := by
      calc ∑ f : S → Fin 4, 32 * (goodF f).card
          ≤ ∑ _f : S → Fin 4, 32 * (goodF f0).card :=
            Finset.sum_le_sum fun f _ => Nat.mul_le_mul_left 32 (hf0_max f (Finset.mem_univ _))
        _ = Fintype.card (S → Fin 4) * (32 * (goodF f0).card) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [hsum] at hle
    exact Nat.le_of_mul_le_mul_left hle Fintype.card_pos
  let part : Fin 4 → Finset ℝ² := fun c => S.filter (fun p => ∃ hp : p ∈ S, f0 ⟨p, hp⟩ = c)
  have hdisj : ∀ a b : Fin 4, a ≠ b → Disjoint (part a) (part b) := by
    intro a b hab; rw [Finset.disjoint_left]; intro p ha hb
    obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hb
    exact hab (h1.symm.trans h2)
  have hunion : part 0 ∪ part 1 ∪ part 2 ∪ part 3 = S := by
    ext p; simp only [part, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    · intro hp
      match hc : f0 ⟨p, hp⟩ with
      | 0 => exact Or.inl (Or.inl (Or.inl ⟨hp, hp, hc⟩))
      | 1 => exact Or.inl (Or.inl (Or.inr ⟨hp, hp, hc⟩))
      | 2 => exact Or.inl (Or.inr ⟨hp, hp, hc⟩)
      | 3 => exact Or.inr ⟨hp, hp, hc⟩
  have hpart_inter : ∀ e ∈ F, ∀ c : Fin 4,
      (e ∩ part c).card = ((Finset.univ.filter (fun p : S => p.1 ∈ e)).filter (fun p => f0 p = c)).card := by
    intro e he c
    refine Finset.card_bij (fun p hp => ⟨p, (Finset.mem_filter.mp (Finset.mem_inter.mp hp).2).1⟩) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpe, hpP⟩ := Finset.mem_inter.mp hp
      obtain ⟨_, _, hf0p⟩ := Finset.mem_filter.mp hpP
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpe⟩, hf0p⟩
    · intro p1 _ p2 _ h; exact congrArg Subtype.val h
    · intro p hp
      obtain ⟨hp1, hf0p⟩ := Finset.mem_filter.mp hp
      have hpe := (Finset.mem_filter.mp hp1).2
      exact ⟨p.1, Finset.mem_inter.mpr ⟨hpe, Finset.mem_filter.mpr ⟨p.2, p.2, hf0p⟩⟩, Subtype.ext rfl⟩
  have hfilt_eq : goodF f0 = F.filter (fun e =>
      (e ∩ part 0).card = 1 ∧ (e ∩ part 1).card = 1 ∧ (e ∩ part 2).card = 1 ∧ (e ∩ part 3).card = 1) := by
    ext e; simp only [goodF, Finset.mem_filter]
    refine and_congr_right fun he => ?_
    rw [hpart_inter e he 0, hpart_inter e he 1, hpart_inter e he 2, hpart_inter e he 3]
    constructor
    · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
    · rintro ⟨h0, h1, h2, h3⟩ c; fin_cases c <;> assumption
  rw [hfilt_eq] at hge
  exact ⟨part 0, part 1, part 2, part 3,
    Finset.filter_subset _ _, Finset.filter_subset _ _, Finset.filter_subset _ _, Finset.filter_subset _ _,
    hunion,
    hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 0 3 (by decide),
    hdisj 1 2 (by decide), hdisj 1 3 (by decide), hdisj 2 3 (by decide), hge⟩

private theorem h1_86605 :
    ∀ (S : Finset ℝ²) (F : Finset (Finset ℝ²)), F ⊆ S.powersetCard 4 →
      ∃ V0 V1 V2 V3 : Finset ℝ²,
        V0 ⊆ S ∧ V1 ⊆ S ∧ V2 ⊆ S ∧ V3 ⊆ S ∧
        Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
        Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 ∧
        3 * F.card ≤ 32 * (F.filter (fun e =>
          (e ∩ V0).card = 1 ∧ (e ∩ V1).card = 1 ∧
          (e ∩ V2).card = 1 ∧ (e ∩ V3).card = 1)).card := by
  intro S F hF
  obtain ⟨V0, V1, V2, V3, s0, s1, s2, s3, _, d01, d02, d03, d12, d13, d23, hge⟩ :=
    rainbow_4uniform S F fun e he => Finset.mem_powersetCard.mp (hF he)
  exact ⟨V0, V1, V2, V3, s0, s1, s2, s3, d01, d02, d03, d12, d13, d23, hge⟩

private lemma prune_rainbow4 (t : ℝ) :
    ∀ k : ℕ, ∀ (U0 U1 U2 U3 : Finset ℝ²) (Q : Finset (Finset ℝ²)),
      (U0 ∪ U1 ∪ U2 ∪ U3).card = k →
      (∀ F ∈ Q, F ⊆ U0 ∪ U1 ∪ U2 ∪ U3 ∧
        (F ∩ U0).card = 1 ∧ (F ∩ U1).card = 1 ∧ (F ∩ U2).card = 1 ∧ (F ∩ U3).card = 1) →
      ∃ (U0' U1' U2' U3' : Finset ℝ²) (Q' : Finset (Finset ℝ²)),
        U0' ⊆ U0 ∧ U1' ⊆ U1 ∧ U2' ⊆ U2 ∧ U3' ⊆ U3 ∧ Q' ⊆ Q ∧
        (Q.card : ℝ) ≤ (Q'.card : ℝ) +
          (((U0 ∪ U1 ∪ U2 ∪ U3).card - (U0' ∪ U1' ∪ U2' ∪ U3').card : ℕ) : ℝ) * t ∧
        (∀ F ∈ Q', F ⊆ U0' ∪ U1' ∪ U2' ∪ U3' ∧
          (F ∩ U0').card = 1 ∧ (F ∩ U1').card = 1 ∧ (F ∩ U2').card = 1 ∧ (F ∩ U3').card = 1) ∧
        ∀ p ∈ U0' ∪ U1' ∪ U2' ∪ U3', t ≤ ((Q'.filter (fun F => p ∈ F)).card : ℝ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro U0 U1 U2 U3 Q hk hQ
    by_cases hall : ∀ p ∈ U0 ∪ U1 ∪ U2 ∪ U3, t ≤ ((Q.filter (fun F => p ∈ F)).card : ℝ)
    · refine ⟨U0, U1, U2, U3, Q, Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _,
        Finset.Subset.refl _, Finset.Subset.refl _, ?_, hQ, hall⟩; simp
    · have hex : ∃ p ∈ U0 ∪ U1 ∪ U2 ∪ U3, ((Q.filter (fun F => p ∈ F)).card : ℝ) < t := by
        by_contra hno; exact hall fun p hp => not_lt.mp fun hlt => hno ⟨p, hp, hlt⟩
      obtain ⟨p, hpW, hpdeg⟩ := hex
      let V0 := U0.erase p
      let V1 := U1.erase p
      let V2 := U2.erase p
      let V3 := U3.erase p
      let Q1 := Q.filter (fun F => p ∉ F)
      have hW1_eq : V0 ∪ V1 ∪ V2 ∪ V3 = (U0 ∪ U1 ∪ U2 ∪ U3).erase p := by
        ext x; simp only [V0, V1, V2, V3, Finset.mem_union, Finset.mem_erase]; tauto
      have hW1_card : (V0 ∪ V1 ∪ V2 ∪ V3).card + 1 = (U0 ∪ U1 ∪ U2 ∪ U3).card := by
        rw [hW1_eq, Finset.card_erase_of_mem hpW]
        have := Finset.one_le_card.mpr ⟨p, hpW⟩; omega
      have hQ1 : ∀ F ∈ Q1, F ⊆ V0 ∪ V1 ∪ V2 ∪ V3 ∧
          (F ∩ V0).card = 1 ∧ (F ∩ V1).card = 1 ∧ (F ∩ V2).card = 1 ∧ (F ∩ V3).card = 1 := by
        intro F hF
        obtain ⟨hFQ, hpnotF⟩ := Finset.mem_filter.mp hF
        obtain ⟨hFsub, c0, c1, c2, c3⟩ := hQ F hFQ
        have hinter_er : ∀ U : Finset ℝ², F ∩ U.erase p = F ∩ U := fun U => by
          ext x; simp only [Finset.mem_inter, Finset.mem_erase]
          exact ⟨fun ⟨hxF, _, hxU⟩ => ⟨hxF, hxU⟩, fun ⟨hxF, hxU⟩ => ⟨hxF, fun h => hpnotF (h ▸ hxF), hxU⟩⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hW1_eq]; intro x hx; exact Finset.mem_erase.mpr ⟨fun h => hpnotF (h ▸ hx), hFsub hx⟩
        · rw [hinter_er U0]; exact c0
        · rw [hinter_er U1]; exact c1
        · rw [hinter_er U2]; exact c2
        · rw [hinter_er U3]; exact c3
      obtain ⟨U0', U1', U2', U3', Q', s0, s1, s2, s3, sQ, hpr, hQ', hdeg'⟩ :=
        ih (V0 ∪ V1 ∪ V2 ∪ V3).card (by omega) V0 V1 V2 V3 Q1 rfl hQ1
      refine ⟨U0', U1', U2', U3', Q',
        s0.trans (Finset.erase_subset _ _), s1.trans (Finset.erase_subset _ _),
        s2.trans (Finset.erase_subset _ _), s3.trans (Finset.erase_subset _ _),
        sQ.trans (Finset.filter_subset _ _), ?_, hQ', hdeg'⟩
      have hsp : (Q.filter (fun F => p ∈ F)).card + Q1.card = Q.card :=
        Finset.card_filter_add_card_filter_not (s := Q) (p := fun F => p ∈ F)
      have hspR : ((Q.filter (fun F => p ∈ F)).card : ℝ) + (Q1.card : ℝ) = (Q.card : ℝ) := by
        exact_mod_cast hsp
      have hW'sub : U0' ∪ U1' ∪ U2' ∪ U3' ⊆ V0 ∪ V1 ∪ V2 ∪ V3 :=
        Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union s0 s1) s2) s3
      have hW'le : (U0' ∪ U1' ∪ U2' ∪ U3').card ≤ (V0 ∪ V1 ∪ V2 ∪ V3).card := Finset.card_le_card hW'sub
      have hdiff : (((U0 ∪ U1 ∪ U2 ∪ U3).card - (U0' ∪ U1' ∪ U2' ∪ U3').card : ℕ) : ℝ) =
          (((V0 ∪ V1 ∪ V2 ∪ V3).card - (U0' ∪ U1' ∪ U2' ∪ U3').card : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show (U0 ∪ U1 ∪ U2 ∪ U3).card - (U0' ∪ U1' ∪ U2' ∪ U3').card =
          ((V0 ∪ V1 ∪ V2 ∪ V3).card - (U0' ∪ U1' ∪ U2' ∪ U3').card) + 1 by omega)
      rw [hdiff]; linarith

private theorem h1_87125 :
    ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ (S : Finset ℝ²) (Q : Finset (Finset ℝ²)),
        (∀ F ∈ Q, F ⊆ S ∧ F.card = 4) →
        η * (S.card : ℝ) ^ 2 ≤ Q.card →
        ∃ (U0 U1 U2 U3 : Finset ℝ²) (Q' : Finset (Finset ℝ²)),
          U0 ⊆ S ∧ U1 ⊆ S ∧ U2 ⊆ S ∧ U3 ⊆ S ∧ Q' ⊆ Q ∧
          Disjoint U0 U1 ∧ Disjoint U0 U2 ∧ Disjoint U0 U3 ∧
          Disjoint U1 U2 ∧ Disjoint U1 U3 ∧ Disjoint U2 U3 ∧
          ρ * (S.card : ℝ) ^ 2 ≤ Q'.card ∧
          (∀ F ∈ Q', F ⊆ U0 ∪ U1 ∪ U2 ∪ U3 ∧
            (F ∩ U0).card = 1 ∧ (F ∩ U1).card = 1 ∧ (F ∩ U2).card = 1 ∧ (F ∩ U3).card = 1) ∧
          ∀ p ∈ U0 ∪ U1 ∪ U2 ∪ U3,
            ρ * (S.card : ℝ) ≤ (Q'.filter (fun F => p ∈ F)).card := by
  intro η hη
  refine ⟨3 * η / 64, by positivity, ?_⟩
  intro S Q hQ hQcard
  obtain ⟨V0, V1, V2, V3, s0, s1, s2, s3, hunion, d01, d02, d03, d12, d13, d23, hge⟩ :=
    rainbow_4uniform S Q hQ
  let Q0 := Q.filter (fun e =>
    (e ∩ V0).card = 1 ∧ (e ∩ V1).card = 1 ∧ (e ∩ V2).card = 1 ∧ (e ∩ V3).card = 1)
  have hQ0_prop : ∀ F ∈ Q0, F ⊆ V0 ∪ V1 ∪ V2 ∪ V3 ∧
      (F ∩ V0).card = 1 ∧ (F ∩ V1).card = 1 ∧ (F ∩ V2).card = 1 ∧ (F ∩ V3).card = 1 := by
    intro F hF
    obtain ⟨hFQ, c0, c1, c2, c3⟩ := Finset.mem_filter.mp hF
    exact ⟨hunion.symm ▸ (hQ F hFQ).1, c0, c1, c2, c3⟩
  set t : ℝ := (3 * η / 64) * (S.card : ℝ)
  have ht : 0 ≤ t := by positivity
  obtain ⟨U0, U1, U2, U3, Q', u0, u1, u2, u3, uQ, hprune, hQ'p, hdeg'⟩ :=
    prune_rainbow4 t (V0 ∪ V1 ∪ V2 ∪ V3).card V0 V1 V2 V3 Q0 rfl hQ0_prop
  have hQ0_ge : (3 * η / 32) * (S.card : ℝ) ^ 2 ≤ (Q0.card : ℝ) := by
    have hR : 3 * (Q.card : ℝ) ≤ 32 * (Q0.card : ℝ) := by exact_mod_cast hge
    linarith
  have hdiff_le : (((V0 ∪ V1 ∪ V2 ∪ V3).card - (U0 ∪ U1 ∪ U2 ∪ U3).card : ℕ) : ℝ) ≤ (S.card : ℝ) := by
    rw [hunion]; exact_mod_cast (show S.card - (U0 ∪ U1 ∪ U2 ∪ U3).card ≤ S.card by omega)
  have hmul : (((V0 ∪ V1 ∪ V2 ∪ V3).card - (U0 ∪ U1 ∪ U2 ∪ U3).card : ℕ) : ℝ) * t ≤ (S.card : ℝ) * t :=
    mul_le_mul_of_nonneg_right hdiff_le ht
  have hSt : (S.card : ℝ) * t = (3 * η / 64) * (S.card : ℝ) ^ 2 := by dsimp [t]; ring
  have hdisj_sub : ∀ {X Y X0 Y0 : Finset ℝ²}, X ⊆ X0 → Y ⊆ Y0 → Disjoint X0 Y0 → Disjoint X Y :=
    fun hX hY hD => Finset.disjoint_left.mpr fun p hpX hpY => Finset.disjoint_left.mp hD (hX hpX) (hY hpY)
  exact ⟨U0, U1, U2, U3, Q',
    u0.trans s0, u1.trans s1, u2.trans s2, u3.trans s3, uQ.trans (Finset.filter_subset _ _),
    hdisj_sub u0 u1 d01, hdisj_sub u0 u2 d02, hdisj_sub u0 u3 d03,
    hdisj_sub u1 u2 d12, hdisj_sub u1 u3 d13, hdisj_sub u2 u3 d23,
    by linarith, hQ'p, hdeg'⟩

end OMA.P_Erdos101_erdos_101_R21_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R21_H2_R2.H1 :=
  OMA.P_Erdos101_erdos_101_R21_H2_R2_H1.h1_87125
