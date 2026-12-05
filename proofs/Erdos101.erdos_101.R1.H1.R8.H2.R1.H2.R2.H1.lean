import OMAReductions.R_Erdos101_erdos_101_R1_H1_R8_H2_R1_H2_R2

/-! Uses the minimum-degree pruning argument of @jleguina (#75442), in an indexed form that accepts an absolute real threshold. Use the full point trace of each endpoint pair so that retaining its trace preserves both interior witnesses. -/
namespace SecantPrune
open Finset
variable {α ι : Type*} [DecidableEq α]

/-- A smallest admissible subset has large minimum degree (indexed version). -/
theorem peel (P : Finset α) (I1 : Finset ι) (C : ι → Finset α) (ρ : ℝ)
    (hU : ∀ w ∈ I1, C w ⊆ P) :
    ∃ X ⊆ P, (I1.card : ℝ) - ρ * (P.card - X.card) ≤
        ((I1.filter (fun w => C w ⊆ X)).card : ℝ) ∧
      ∀ z ∈ X, ρ ≤
        (((I1.filter (fun w => C w ⊆ X)).filter (fun w => z ∈ C w)).card : ℝ) := by
  set Fam := P.powerset.filter (fun X : Finset α =>
    (I1.card : ℝ) - ρ * (P.card - X.card) ≤ ((I1.filter (fun w => C w ⊆ X)).card : ℝ))
    with hFam
  have hPF : P ∈ Fam := by
    rw [hFam]
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset_self P, ?_⟩
    rw [Finset.filter_true_of_mem hU]
    simp
  obtain ⟨X, hXF, hXmin⟩ := Finset.exists_min_image Fam Finset.card ⟨P, hPF⟩
  rw [hFam] at hXF
  obtain ⟨hXP, hXpot⟩ := Finset.mem_filter.mp hXF
  have hXP' : X ⊆ P := Finset.mem_powerset.mp hXP
  refine ⟨X, hXP', hXpot, fun z hz => ?_⟩
  by_contra hlt
  have hlt' : (((I1.filter (fun w => C w ⊆ X)).filter (fun w => z ∈ C w)).card : ℝ) <
      ρ := not_le.mp hlt
  have hW' : I1.filter (fun w => C w ⊆ X.erase z) =
      (I1.filter (fun w => C w ⊆ X)).filter (fun w => ¬ z ∈ C w) := by
    ext w
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hwI, hwsub⟩
      exact ⟨⟨hwI, hwsub.trans (Finset.erase_subset z X)⟩,
        fun hzw => (Finset.notMem_erase z X) (hwsub hzw)⟩
    · rintro ⟨⟨hwI, hwX⟩, hzw⟩
      exact ⟨hwI, fun x hx => Finset.mem_erase.mpr ⟨fun h => hzw (h ▸ hx), hwX hx⟩⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := I1.filter (fun w => C w ⊆ X)) (fun w => z ∈ C w)
  have hmem : X.erase z ∈ Fam := by
    rw [hFam]
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset z X).trans hXP'), ?_⟩
    rw [hW', Finset.card_erase_of_mem hz]
    have hX1 : 1 ≤ X.card := Finset.card_pos.mpr ⟨z, hz⟩
    have hcast : ((X.card - 1 : ℕ) : ℝ) = (X.card : ℝ) - 1 := by
      rw [Nat.cast_sub hX1, Nat.cast_one]
    rw [hcast]
    have hsplitR : (((I1.filter (fun w => C w ⊆ X)).filter (fun w => z ∈ C w)).card : ℝ) +
        (((I1.filter (fun w => C w ⊆ X)).filter (fun w => ¬ z ∈ C w)).card : ℝ) =
        ((I1.filter (fun w => C w ⊆ X)).card : ℝ) := by
      exact_mod_cast hsplit
    nlinarith
  have hle2 := hXmin (X.erase z) hmem
  rw [Finset.card_erase_of_mem hz] at hle2
  have hX1 : 1 ≤ X.card := Finset.card_pos.mpr ⟨z, hz⟩
  omega

end SecantPrune

open Finset EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R1_H2_R2.H1 := by
  classical
  intro β n A hb hn hcard _cap _order dense
  let P := univ.biUnion A
  let E (B : Fin 4 → Finset ℝ²) := (B 0 ×ˢ B 3).filter (fun e =>
    (∃ p ∈ B 1, p ∈ line[ℝ,e.1,e.2]) ∧ (∃ q ∈ B 2, q ∈ line[ℝ,e.1,e.2]))
  let C (e : ℝ² × ℝ²) := P.filter (fun p => p ∈ line[ℝ,e.1,e.2])
  let d := (β/8)*(n:ℝ)
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have dp : 0 < d := mul_pos (div_pos hb (by norm_num)) np
  obtain ⟨X,_hX,lower,degree⟩ := SecantPrune.peel P (E A) C d (fun _ _ => filter_subset ..)
  let B (i : Fin 4) := A i ∩ X
  let F := (E A).filter (fun e => C e ⊆ X)
  have part {i : Fin 4} {p : ℝ²} (hp : p ∈ A i) : p ∈ P := mem_biUnion.mpr ⟨i,mem_univ _,hp⟩
  have recover {e : ℝ² × ℝ²} (he : e ∈ F) : e ∈ E B := by
    obtain ⟨he,hsub⟩ := mem_filter.mp he
    obtain ⟨he,h⟩ := mem_filter.mp he
    obtain ⟨h0,h3⟩ := mem_product.mp he
    obtain ⟨⟨p,h1,pl⟩,⟨q,h2,ql⟩⟩ := h
    have inside {i : Fin 4} {z : ℝ²} (hm : z ∈ A i) (hz : z ∈ line[ℝ,e.1,e.2]) : z ∈ B i :=
      mem_inter.mpr ⟨hm,hsub (mem_filter.mpr ⟨part hm,hz⟩)⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨inside h0 (left_mem_affineSpan_pair ..),
      inside h3 (right_mem_affineSpan_pair ..)⟩,⟨p,inside h1 pl,pl⟩,⟨q,inside h2 ql,ql⟩⟩
  have cp : (P.card:ℝ) ≤ n := by exact_mod_cast hcard
  have lc : (E A).card - d * (P.card:ℝ) ≤ (F.card:ℝ) := by
    have loss := mul_nonneg dp.le (show 0 ≤ (X.card:ℝ) by positivity)
    linarith only [lower,loss]
  have fp : 0 < (F.card:ℝ) := by
    change β * (n:ℝ)^2 ≤ ((E A).card:ℝ) at dense
    have loss := mul_le_mul_of_nonneg_left cp dp.le
    have pos := mul_pos hb (sq_pos_of_pos np)
    dsimp [d] at lc loss
    nlinarith only [lc,dense,loss,pos]
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < F.card by exact_mod_cast fp)
  refine ⟨B,fun _ => inter_subset_left,⟨e.1,(mem_product.mp (mem_filter.mp (recover he)).1).1⟩,?_⟩
  intro i p hp
  have inc : F.filter (fun e => p ∈ C e) ⊆ (E B).filter (fun e => p ∈ line[ℝ,e.1,e.2]) := by
    intro e he
    obtain ⟨hin,hc⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨recover hin,(mem_filter.mp hc).2⟩
  have dc : d ≤ (((E B).filter (fun e => p ∈ line[ℝ,e.1,e.2])).card:ℝ) :=
    (degree p (mem_inter.mp hp).2).trans (by exact_mod_cast card_le_card inc)
  simpa only [E,filter_filter,and_assoc] using dc
