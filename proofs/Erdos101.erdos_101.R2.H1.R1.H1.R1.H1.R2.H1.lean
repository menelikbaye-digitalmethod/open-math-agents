import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R1.H1`
3-colored `ExplicitDisjoint` barycentric triple extraction via first-moment averaging over `S → Fin 3`.
Credit: @DPS0340
-/

namespace Scratch40265H1R1H1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical Finset

private lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

private lemma exists_barycentric {x y z : ℝ²}
    (hxz : x ≠ z) (hyz : y ≠ z) (hz : z ∈ line[ℝ, x, y]) :
    ∃ a b : ℝˣ, (a : ℝ) + (b : ℝ) = 1 ∧ z = (a : ℝ) • x + (b : ℝ) • y := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  rw [AffineMap.lineMap_apply_module] at ht
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, sub_zero, one_smul, zero_smul, add_zero] at ht
    exact hxz ht
  have h1t0 : 1 - t ≠ 0 := by
    intro h0
    have ht1 : t = 1 := by linarith
    rw [ht1, sub_self, zero_smul, one_smul, zero_add] at ht
    exact hyz ht
  refine ⟨Units.mk0 (1 - t) h1t0, Units.mk0 t ht0, ?_, ?_⟩
  · simp
  · simpa using ht.symm

theorem h1 :
    ∀ δ : ℝ, 0 < δ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
      N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
      ∃ T₀ : Finset (S × S × S), ∃ a b : (S × S × S) → ℝˣ,
        (ExplicitDisjoint T₀ ∧
          (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
          (∀ e ∈ T₀, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
            line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
          (∃ c : ℝ² → Fin 3, ∀ e ∈ T₀, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
          (∀ e ∈ T₀, (a e : ℝ) + (b e : ℝ) = 1 ∧
            (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²))) ∧
        ρ₀ * (S.card : ℝ) ^ 2 ≤ T₀.card := by
  intro δ hδ
  refine ⟨δ / 27, by positivity, 0, ?_⟩
  intro S _ _ hnc
  let hfin := four_lines_finite S
  let A := hfin.toFinset
  have hnc_eq : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = A.card :=
    Set.ncard_eq_toFinset_card _ hfin
  have hA_mem : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun L hL =>
    hfin.mem_toFinset.mp hL
  let pickE : ∀ L (hL : L ∈ A), Fin 4 ≃ ↥(S.filter (fun p => p ∈ L)) := fun L hL =>
    (Fintype.equivOfCardEq (by rw [Fintype.card_coe, four_points (hA_mem L hL), Fintype.card_fin])).symm
  have hpick_mem : ∀ L (hL : L ∈ A) (i : Fin 4),
      (pickE L hL i : ℝ²) ∈ S ∧ (pickE L hL i : ℝ²) ∈ L := fun L hL i =>
    Finset.mem_filter.mp (pickE L hL i).2
  have hpick_ne : ∀ L (hL : L ∈ A) {i j : Fin 4}, i ≠ j →
      (pickE L hL i : ℝ²) ≠ (pickE L hL j : ℝ²) := by
    intro L hL i j hij heq
    exact hij ((pickE L hL).injective (Subtype.ext heq))
  let mkTriple : ↥A → ↥S × ↥S × ↥S := fun x =>
    (⟨(pickE x.1 x.2 0 : ℝ²), (hpick_mem x.1 x.2 0).1⟩,
     ⟨(pickE x.1 x.2 1 : ℝ²), (hpick_mem x.1 x.2 1).1⟩,
     ⟨(pickE x.1 x.2 2 : ℝ²), (hpick_mem x.1 x.2 2).1⟩)
  have hmk_line01 : ∀ x : ↥A, line[ℝ, ((mkTriple x).1 : ℝ²), ((mkTriple x).2.1 : ℝ²)] = x.1 :=
    fun x => line_through (hA_mem x.1 x.2) (hpick_mem x.1 x.2 0).2 (hpick_mem x.1 x.2 1).2
      (hpick_ne x.1 x.2 (by decide))
  have hmk_line02 : ∀ x : ↥A, line[ℝ, ((mkTriple x).1 : ℝ²), ((mkTriple x).2.2 : ℝ²)] = x.1 :=
    fun x => line_through (hA_mem x.1 x.2) (hpick_mem x.1 x.2 0).2 (hpick_mem x.1 x.2 2).2
      (hpick_ne x.1 x.2 (by decide))
  have hmk_line12 : ∀ x : ↥A, line[ℝ, ((mkTriple x).2.1 : ℝ²), ((mkTriple x).2.2 : ℝ²)] = x.1 :=
    fun x => line_through (hA_mem x.1 x.2) (hpick_mem x.1 x.2 1).2 (hpick_mem x.1 x.2 2).2
      (hpick_ne x.1 x.2 (by decide))
  have hmk_inj : Function.Injective mkTriple := by
    intro x y hxy
    apply Subtype.ext
    calc x.1 = line[ℝ, ((mkTriple x).1 : ℝ²), ((mkTriple x).2.1 : ℝ²)] := (hmk_line01 x).symm
      _ = line[ℝ, ((mkTriple y).1 : ℝ²), ((mkTriple y).2.1 : ℝ²)] := by rw [hxy]
      _ = y.1 := hmk_line01 y
  let T : Finset (↥S × ↥S × ↥S) := A.attach.image mkTriple
  have hTcard : T.card = A.card := by
    rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_attach]
  have hED : ExplicitDisjoint T := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y z x' h1 h2
      obtain ⟨L₁, _, hL₁⟩ := Finset.mem_image.mp h1
      obtain ⟨L₂, _, hL₂⟩ := Finset.mem_image.mp h2
      have hEqL : L₁ = L₂ := by
        apply Subtype.ext
        calc L₁.1 = line[ℝ, ((mkTriple L₁).2.1 : ℝ²), ((mkTriple L₁).2.2 : ℝ²)] := (hmk_line12 L₁).symm
          _ = line[ℝ, (y : ℝ²), (z : ℝ²)] := by rw [hL₁]
          _ = line[ℝ, ((mkTriple L₂).2.1 : ℝ²), ((mkTriple L₂).2.2 : ℝ²)] := by rw [hL₂]
          _ = L₂.1 := hmk_line12 L₂
      exact congrArg Prod.fst (hL₁.symm.trans (by rw [hEqL, hL₂]))
    · intro x y z y' h1 h2
      obtain ⟨L₁, _, hL₁⟩ := Finset.mem_image.mp h1
      obtain ⟨L₂, _, hL₂⟩ := Finset.mem_image.mp h2
      have hEqL : L₁ = L₂ := by
        apply Subtype.ext
        calc L₁.1 = line[ℝ, ((mkTriple L₁).1 : ℝ²), ((mkTriple L₁).2.2 : ℝ²)] := (hmk_line02 L₁).symm
          _ = line[ℝ, (x : ℝ²), (z : ℝ²)] := by rw [hL₁]
          _ = line[ℝ, ((mkTriple L₂).1 : ℝ²), ((mkTriple L₂).2.2 : ℝ²)] := by rw [hL₂]
          _ = L₂.1 := hmk_line02 L₂
      exact congrArg (fun p => p.2.1) (hL₁.symm.trans (by rw [hEqL, hL₂]))
    · intro x y z z' h1 h2
      obtain ⟨L₁, _, hL₁⟩ := Finset.mem_image.mp h1
      obtain ⟨L₂, _, hL₂⟩ := Finset.mem_image.mp h2
      have hEqL : L₁ = L₂ := by
        apply Subtype.ext
        calc L₁.1 = line[ℝ, ((mkTriple L₁).1 : ℝ²), ((mkTriple L₁).2.1 : ℝ²)] := (hmk_line01 L₁).symm
          _ = line[ℝ, (x : ℝ²), (y : ℝ²)] := by rw [hL₁]
          _ = line[ℝ, ((mkTriple L₂).1 : ℝ²), ((mkTriple L₂).2.1 : ℝ²)] := by rw [hL₂]
          _ = L₂.1 := hmk_line01 L₂
      exact congrArg (fun p => p.2.2) (hL₁.symm.trans (by rw [hEqL, hL₂]))
  have hT_props : ∀ e ∈ T,
      e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := by
    intro e he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact hpick_ne x.1 x.2 (i := 0) (j := 1) (by decide) (congrArg (fun p : ↥S => (p : ℝ²)) h)
    · intro h; exact hpick_ne x.1 x.2 (i := 0) (j := 2) (by decide) (congrArg (fun p : ↥S => (p : ℝ²)) h)
    · intro h; exact hpick_ne x.1 x.2 (i := 1) (j := 2) (by decide) (congrArg (fun p : ↥S => (p : ℝ²)) h)
    · rw [hmk_line01 x]; exact hA_mem x.1 x.2
    · rw [hmk_line01 x]; exact (hpick_mem x.1 x.2 2).2
  -- First-moment averaging over colorings f : ↥S → Fin 3
  let good (f : ↥S → Fin 3) (e : ↥S × ↥S × ↥S) : Prop :=
    f e.1 = 0 ∧ f e.2.1 = 1 ∧ f e.2.2 = 2
  have he_cnt : ∀ e ∈ T,
      Fintype.card (↥S → Fin 3) ≤
        27 * (Finset.univ.filter (fun f : ↥S → Fin 3 => good f e)).card := by
    intro e he
    obtain ⟨h01, h02, h12, _, _⟩ := hT_props e he
    let P : Finset ℝ² := {(e.1 : ℝ²), (e.2.1 : ℝ²), (e.2.2 : ℝ²)}
    have hPW : P ⊆ S := by
      intro p hp
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact e.1.2
      · exact e.2.1.2
      · exact e.2.2.2
    have hPcard : P.card = 3 := by
      have h12' : (e.2.1 : ℝ²) ≠ (e.2.2 : ℝ²) := fun h => h12 (Subtype.ext h)
      have h01' : (e.1 : ℝ²) ≠ (e.2.1 : ℝ²) := fun h => h01 (Subtype.ext h)
      have h02' : (e.1 : ℝ²) ≠ (e.2.2 : ℝ²) := fun h => h02 (Subtype.ext h)
      rw [Finset.card_insert_of_notMem (by simp [h01', h02']),
        Finset.card_insert_of_notMem (by simp [h12']), Finset.card_singleton]
    let ι : (↥(S \ P) → Fin 3) → (↥S → Fin 3) := fun g x =>
      if hx0 : x = e.1 then 0
      else if hx1 : x = e.2.1 then 1
      else if hx2 : x = e.2.2 then 2
      else g ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, by
        simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hx0 (Subtype.ext h), fun h => hx1 (Subtype.ext h), fun h => hx2 (Subtype.ext h)⟩⟩⟩
    have hinj : Function.Injective ι := by
      intro g₁ g₂ h
      funext y
      have hy := Finset.mem_sdiff.mp y.2
      have hnot : (y.1 : ℝ²) ∉ P := hy.2
      simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hx := congr_fun h ⟨y.1, hy.1⟩
      have hne0 : (⟨y.1, hy.1⟩ : ↥S) ≠ e.1 := fun heq => hnot.1 (congrArg Subtype.val heq)
      have hne1 : (⟨y.1, hy.1⟩ : ↥S) ≠ e.2.1 := fun heq => hnot.2.1 (congrArg Subtype.val heq)
      have hne2 : (⟨y.1, hy.1⟩ : ↥S) ≠ e.2.2 := fun heq => hnot.2.2 (congrArg Subtype.val heq)
      simp only [ι, dif_neg hne0, dif_neg hne1, dif_neg hne2] at hx
      exact hx
    have hgood : ∀ g : ↥(S \ P) → Fin 3, good (ι g) e := by
      intro g
      refine ⟨?_, ?_, ?_⟩
      · simp [ι]
      · simp [ι, h01.symm]
      · simp [ι, h02.symm, h12.symm]
    have hsub : Finset.univ.image ι ⊆ Finset.univ.filter (fun f : ↥S → Fin 3 => good f e) := by
      intro f hf
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood g⟩
    have hle : Fintype.card (↥(S \ P) → Fin 3) ≤
        (Finset.univ.filter (fun f : ↥S → Fin 3 => good f e)).card := by
      calc Fintype.card (↥(S \ P) → Fin 3)
          = (Finset.univ : Finset (↥(S \ P) → Fin 3)).card := Finset.card_univ.symm
        _ = (Finset.univ.image ι).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (Finset.univ.filter (fun f : ↥S → Fin 3 => good f e)).card := Finset.card_le_card hsub
    have hadd : (S \ P).card + 3 = S.card := by
      rw [← hPcard]
      exact Finset.card_sdiff_add_card_eq_card hPW
    have hcards : Fintype.card (↥S → Fin 3) = 27 * Fintype.card (↥(S \ P) → Fin 3) := by
      simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      rw [← hadd, pow_add]
      norm_num
      ring
    omega
  have hsum :
      T.card * Fintype.card (↥S → Fin 3) ≤
        ∑ f : ↥S → Fin 3, 27 * (T.filter (fun e => good f e)).card := by
    calc T.card * Fintype.card (↥S → Fin 3)
        = ∑ _e ∈ T, Fintype.card (↥S → Fin 3) := by simp
      _ ≤ ∑ e ∈ T, 27 * (Finset.univ.filter (fun f : ↥S → Fin 3 => good f e)).card :=
          Finset.sum_le_sum he_cnt
      _ = 27 * ∑ e ∈ T, (Finset.univ.filter (fun f : ↥S → Fin 3 => good f e)).card := by
          rw [Finset.mul_sum]
      _ = 27 * ∑ f ∈ (Finset.univ : Finset (↥S → Fin 3)), (T.filter (fun e => good f e)).card := by
          congr 1
          exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun e f => good f e)
      _ = ∑ f : ↥S → Fin 3, 27 * (T.filter (fun e => good f e)).card := by
          rw [Finset.mul_sum]
  have hex : ∃ f : ↥S → Fin 3, T.card ≤ 27 * (T.filter (fun e => good f e)).card := by
    by_contra h
    push Not at h
    have hlt : ∑ f : ↥S → Fin 3, 27 * (T.filter (fun e => good f e)).card <
        ∑ _f : ↥S → Fin 3, T.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun f _ => h f)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    rw [mul_comm (Fintype.card _)] at hlt
    omega
  obtain ⟨f, hf⟩ := hex
  let T₀ := T.filter (fun e => good f e)
  have hsub : T₀ ⊆ T := Finset.filter_subset _ T
  have hbary : ∀ e : ↥S × ↥S × ↥S, e ∈ T →
      ∃ α β : ℝˣ, (α : ℝ) + (β : ℝ) = 1 ∧ (e.2.2 : ℝ²) = (α : ℝ) • (e.1 : ℝ²) + (β : ℝ) • (e.2.1 : ℝ²) := by
    intro e he
    obtain ⟨_, h02, h12, _, hmem⟩ := hT_props e he
    exact exists_barycentric (fun h => h02 (Subtype.ext h)) (fun h => h12 (Subtype.ext h)) hmem
  let a (e : ↥S × ↥S × ↥S) : ℝˣ := if h : e ∈ T then (hbary e h).choose else 1
  let b (e : ↥S × ↥S × ↥S) : ℝˣ := if h : e ∈ T then (hbary e h).choose_spec.choose else 1
  let c (p : ℝ²) : Fin 3 := if hp : p ∈ S then f ⟨p, hp⟩ else 0
  refine ⟨T₀, a, b, ⟨?_, ?_, ?_, ⟨c, ?_⟩, ?_⟩, ?_⟩
  · exact ⟨fun _ _ _ _ h₁ h₂ => hED.inj₀ (hsub h₁) (hsub h₂),
      fun _ _ _ _ h₁ h₂ => hED.inj₁ (hsub h₁) (hsub h₂),
      fun _ _ _ _ h₁ h₂ => hED.inj₂ (hsub h₁) (hsub h₂)⟩
  · intro e₁ he₁ e₂ he₂ heq
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp (hsub he₁)
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp (hsub he₂)
    have hx : x₁ = x₂ := by
      apply Subtype.ext
      dsimp only at heq
      rw [hmk_line01 x₁, hmk_line01 x₂] at heq
      exact heq
    rw [hx]
  · intro e he
    obtain ⟨h01, h02, h12, hL4, _⟩ := hT_props e (hsub he)
    exact ⟨h01, h02, h12, hL4⟩
  · intro e he
    obtain ⟨_, hg⟩ := Finset.mem_filter.mp he
    simp only [c, dif_pos e.1.2, dif_pos e.2.1.2, dif_pos e.2.2.2]
    exact hg
  · intro e he
    have heT : e ∈ T := hsub he
    simp only [a, b, dif_pos heT]
    exact (hbary e heT).choose_spec.choose_spec
  · have hfR : (T.card : ℝ) ≤ 27 * (T₀.card : ℝ) := by exact_mod_cast hf
    rw [hTcard, ← hnc_eq] at hfR
    linarith

end Scratch40265H1R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2.H1 := Scratch40265H1R1H1.h1
