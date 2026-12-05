import OMAStatements.S_oeis_a286429

-- Problem: A286429: Highest elevation of an island above sea level in a number square.
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a286429.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A286429

open OMA.S_oeis_a286429 Finset
open scoped Pointwise

private theorem insideBoard {n : ℕ} : inside n ⊆ board n := by
  intro p hp
  simp only [inside, board, square, mem_product, mem_Icc] at hp ⊢
  omega

private theorem rimCell {n H : ℕ} {h : Cell → ℕ} {I W : Finset Cell}
    (isle : Island n H h I W) {x y a b : ℤ} (hxy : (x,y) ∈ I)
    (hx : x-1 ≤ a ∧ a ≤ x+1) (hy : y-1 ≤ b ∧ b ≤ y+1)
    (hout : (a,b) ∉ I) : (a,b) ∈ W := by
  apply isle.surround
  refine mem_sdiff.mpr ⟨?_, hout⟩
  apply Finset.mem_add.mpr
  refine ⟨(x,y), hxy, (a-x,b-y), ?_, ?_⟩
  · simp only [square, mem_product, mem_Icc]
    change (-1 ≤ a-x ∧ a-x ≤ 1) ∧ -1 ≤ b-y ∧ b-y ≤ 1
    omega
  · apply Prod.ext <;> change _ + (_ - _) = _ <;> omega

theorem rimSize {n H : ℕ} {h : Cell → ℕ} {I W : Finset Cell}
    (isle : Island n H h I W) : 4 ≤ n ∧ 8 ≤ W.card := by
  classical
  obtain ⟨⟨a,u⟩, hL, low⟩ := I.exists_min_image Prod.fst isle.land
  obtain ⟨⟨b,v⟩, hR, high⟩ := I.exists_max_image Prod.fst isle.land
  obtain ⟨⟨s,c⟩, hB, bot⟩ := I.exists_min_image Prod.snd isle.land
  obtain ⟨⟨t,d⟩, hT, top⟩ := I.exists_max_image Prod.snd isle.land
  dsimp only at low high bot top
  have ab := low _ hR
  have ac := low _ hB
  have ad := low _ hT
  have bc := high _ hB
  have bd := high _ hT
  have cd := bot _ hT
  dsimp only at ab ac ad bc bd cd
  have left (j : ℤ) (hj : u-1 ≤ j ∧ j ≤ u+1) : (a-1,j) ∈ W := by
    apply rimCell isle hL (by omega) hj
    intro hm
    have := low _ hm
    dsimp only at this
    omega
  have right (j : ℤ) (hj : v-1 ≤ j ∧ j ≤ v+1) : (b+1,j) ∈ W := by
    apply rimCell isle hR (by omega) hj
    intro hm
    have := high _ hm
    dsimp only at this
    omega
  have below : (s,c-1) ∈ W := by
    apply rimCell isle hB (by omega) (by omega)
    intro hm
    have := bot _ hm
    dsimp only at this
    omega
  have above : (t,d+1) ∈ W := by
    apply rimCell isle hT (by omega) (by omega)
    intro hm
    have := top _ hm
    dsimp only at this
    omega
  constructor
  · have hl := isle.waterInterior (left u (by omega))
    have hr := isle.waterInterior (right v (by omega))
    simp only [inside, square, mem_product, mem_Icc] at hl hr
    change (1 ≤ a-1 ∧ a-1 ≤ (n:ℤ)-1) ∧ _ at hl
    change (1 ≤ b+1 ∧ b+1 ≤ (n:ℤ)-1) ∧ _ at hr
    omega
  · let E : Finset Cell := {(a-1,u-1),(a-1,u),(a-1,u+1),
        (b+1,v-1),(b+1,v),(b+1,v+1),(s,c-1),(t,d+1)}
    have subset : E ⊆ W := by
      intro p hp
      simp only [E, mem_insert, mem_singleton] at hp
      rcases hp with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      all_goals first | exact left _ (by omega) | exact right _ (by omega) | exact below | exact above
    have size : E.card = 8 := by
      dsimp only [E]
      repeat rw [Finset.card_insert_of_notMem (by simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega)]
      rfl
    simpa only [size] using card_le_card subset

theorem waterLevel {n H : ℕ} {h : Cell → ℕ} {I W : Finset Cell}
    (terrain : Terrain n h) (isle : Island n H h I W) : 9 ≤ H := by
  classical
  have inBoard : W ⊆ board n := fun _ hp => insideBoard (isle.waterInterior hp)
  have subset : W.image h ⊆ Ico 1 H := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact mem_Ico.mpr ⟨(terrain.range p (inBoard hp)).1, isle.wet p hp⟩
  have hc := card_le_card subset
  rw [card_image_of_injOn (terrain.inj.mono inBoard), Nat.card_Ico] at hc
  have he := (rimSize isle).2
  omega

theorem elevationBound {n v : ℕ} (hv : v ∈ elevations n) : v ≤ (n+1)^2-9 := by
  rcases hv with rfl | ⟨h,H,I,W,terrain,isle,p,hp,rfl⟩
  · exact Nat.zero_le _
  · have hr := (terrain.range p (insideBoard (isle.landInterior hp))).2
    have hw := waterLevel terrain isle
    omega

theorem smallHighest {n : ℕ} (hn : n ≤ 3) : highest n = 0 := by
  have eq : elevations n = {0} := by
    ext v
    constructor
    · rintro (rfl | ⟨h,H,I,W,terrain,isle,rest⟩)
      · rfl
      · have := (rimSize isle).1
        omega
    · rintro (rfl : v = 0)
      exact Or.inl rfl
  rw [highest, eq, csSup_singleton]

end A286429

namespace A286429
open OMA.S_oeis_a286429 Finset

private def ringCells : Finset Cell :=
  {(1,1), (1,2), (1,3), (2,3), (3,3), (3,2), (3,1), (2,1)}

private def reserved : Finset Cell := insert (2,2) (insert (0,2) ringCells)

private theorem ringLinked : Linked Rook ringCells := by
  intro f hf
  have e1 := hf (1,1) (by decide) (1,2) (by decide) (by norm_num [Rook])
  have e2 := hf (1,2) (by decide) (1,3) (by decide) (by norm_num [Rook])
  have e3 := hf (1,3) (by decide) (2,3) (by decide) (by norm_num [Rook])
  have e4 := hf (2,3) (by decide) (3,3) (by decide) (by norm_num [Rook])
  have e5 := hf (3,3) (by decide) (3,2) (by decide) (by norm_num [Rook])
  have e6 := hf (3,2) (by decide) (3,1) (by decide) (by norm_num [Rook])
  have e7 := hf (3,1) (by decide) (2,1) (by decide) (by norm_num [Rook])
  have all_eq : ∀ p ∈ ringCells, f p = f (1,1) := by
    simp [ringCells, ←e1, ←e2, ←e3, ←e4, ←e5, ←e6, ←e7]
  intro p hp q hq
  exact (all_eq p hp).trans (all_eq q hq).symm

private noncomputable def numberCell (S : Finset Cell) (p : Cell) : ℕ :=
  if hp : p ∈ S then ((Fintype.equivFin ↥S) ⟨p,hp⟩).val else 0

private theorem numberCell_lt (S : Finset Cell) (p : Cell) (hp : p ∈ S) :
    numberCell S p < S.card := by
  simpa [numberCell, hp] using ((Fintype.equivFin ↥S) ⟨p,hp⟩).isLt

private theorem numberCell_inj (S : Finset Cell) {p q : Cell} (hp : p ∈ S) (hq : q ∈ S)
    (he : numberCell S p = numberCell S q) : p = q := by
  simp only [numberCell, dif_pos hp, dif_pos hq] at he
  exact congrArg Subtype.val ((Fintype.equivFin ↥S).injective (Fin.ext he))

private theorem reserveBoard {n : ℕ} (hn : 4 ≤ n) : reserved ⊆ board n := by
  have hsub : reserved ⊆ square 0 3 := by decide
  intro p hp
  have hh := hsub hp
  simp only [square, Finset.mem_product, Finset.mem_Icc] at hh ⊢
  omega

private theorem ringInside {n : ℕ} (hn : 4 ≤ n) : square 1 3 ⊆ inside n := by
  intro p hp
  simp only [square, Finset.mem_product, Finset.mem_Icc] at hp ⊢
  omega

private theorem boardArea (n : ℕ) : (board n).card = (n+1)^2 := by
  simp [square, Int.card_Icc, pow_two]

private theorem numberedTerrain {n : ℕ} (hn : 4 ≤ n) :
    ∃ h : Cell → ℕ, Terrain n h ∧ h (2,2) = (n+1)^2 ∧ h (0,2) = 9 ∧
      (∀ p ∈ ringCells, h p < 9) ∧ (∀ p ∈ board n, p ∉ ringCells → 9 ≤ h p) := by
  classical
  let U := board n \ reserved
  let A := (n+1)^2
  have hA : 10 ≤ A := by dsimp [A]; nlinarith
  have hc : reserved.card = 10 := by decide
  have hw : ringCells.card = 8 := by decide
  have hU : U.card = A - 10 := by
    simp [U, A, Finset.card_sdiff, Finset.inter_eq_left.mpr (reserveBoard hn), hc, boardArea]
  let h (p : Cell) := if p = (2,2) then A else if p = (0,2) then 9 else
    if p ∈ ringCells then 1 + numberCell ringCells p else 10 + numberCell U p
  have center : h (2,2) = A := by simp [h]
  have spill : h (0,2) = 9 := by norm_num [h]
  have wet' : ∀ p ∈ ringCells, h p = 1 + numberCell ringCells p := by
    intro p hp
    have hc' : p ≠ (2,2) := by rintro rfl; exact (by decide : (2,2) ∉ ringCells) hp
    have hs' : p ≠ (0,2) := by rintro rfl; exact (by decide : (0,2) ∉ ringCells) hp
    simp [h, hc', hs', hp]
  have parts (p : Cell) (hp : p ∈ board n) :
      (p = (2,2) ∧ h p = A) ∨ (p = (0,2) ∧ h p = 9) ∨
      (p ∈ ringCells ∧ h p = 1 + numberCell ringCells p ∧ numberCell ringCells p < 8) ∨
      (p ∈ U ∧ h p = 10 + numberCell U p ∧ numberCell U p < A - 10) := by
    by_cases hc' : p = (2,2)
    · exact Or.inl ⟨hc', hc' ▸ center⟩
    by_cases hs' : p = (0,2)
    · exact Or.inr (Or.inl ⟨hs', hs' ▸ spill⟩)
    by_cases hr : p ∈ ringCells
    · exact Or.inr (Or.inr (Or.inl ⟨hr, wet' p hr, hw ▸ numberCell_lt _ _ hr⟩))
    have hu : p ∈ U := by simp [U, reserved, hp, hc', hs', hr]
    exact Or.inr (Or.inr (Or.inr ⟨hu, by simp [h, hc', hs', hr], hU ▸ numberCell_lt _ _ hu⟩))
  refine ⟨h, ⟨?_, ?_⟩, center, spill, ?_, ?_⟩
  · intro p hp
    change 1 ≤ h p ∧ h p ≤ A
    rcases parts p hp with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e, b⟩ | ⟨_, e, b⟩ <;> omega
  · intro p hp q hq e
    rcases parts p hp with ⟨a, ap⟩ | ⟨a, ap⟩ | ⟨a, ap, bp⟩ | ⟨a, ap, bp⟩ <;>
      rcases parts q hq with ⟨b, aq⟩ | ⟨b, aq⟩ | ⟨b, aq, bq⟩ | ⟨b, aq, bq⟩ <;>
      first | exact a.trans b.symm | exact numberCell_inj _ a b (by omega) | omega
  · intro p hp
    have hb := numberCell_lt _ _ hp
    rw [wet' p hp]
    omega
  · intro p hp hnot
    rcases parts p hp with ⟨_, e⟩ | ⟨_, e⟩ | ⟨a, e, b⟩ | ⟨_, e, b⟩ <;> first | contradiction | omega

theorem attained {n : ℕ} (hn : 4 ≤ n) : (n+1)^2-9 ∈ elevations n := by
  obtain ⟨h, ht, hc, hs, hw, hbank⟩ := numberedTerrain hn
  have hInterior := ringInside hn
  have boardS : ((0,2) : Cell) ∈ board n := reserveBoard hn (by decide)
  have edgeS : ((0,2) : Cell) ∈ board n \ inside n := by
    refine Finset.mem_sdiff.mpr ⟨boardS, ?_⟩
    simp [square]
  refine Or.inr ⟨h, 9, {(2,2)}, ringCells, ht, ?_, (2,2), by simp, by rw [hc]⟩
  refine ⟨by simp, ?_, ?_, ?_, ringLinked, ?_, hw, ?_, ?_, ?_⟩
  · exact Finset.Subset.trans (by decide : {(2,2)} ⊆ square 1 3) hInterior
  · exact Finset.Subset.trans (by decide : ringCells ⊆ square 1 3) hInterior
  · intro f _ p hp q hq
    simp only [Finset.mem_singleton] at hp hq
    rw [hp, hq]
  · intro p hp
    rw [Finset.mem_singleton.mp hp, hc]
    nlinarith
  · decide
  · intro p _ q hq _ hnot
    exact hbank q hq hnot
  · exact ⟨(1,2), by decide, (0,2), boardS, by norm_num [Rook], hs, (0,2), edgeS, .refl⟩

end A286429

namespace A286429

open OMA.S_oeis_a286429 PowerSeries

theorem recurrence
    (formula : ∀ n : ℕ, 4 ≤ n → (highest n : ℤ) = (n:ℤ)^2+2*n-8)
    (n : ℕ) (hn : 6 < n) :
    (highest n : ℤ) = 3*(highest (n-1):ℤ)-3*(highest (n-2):ℤ)+highest (n-3) := by
  have h₀ := formula n (by omega)
  have h₁ := formula (n-1) (by omega)
  have h₂ := formula (n-2) (by omega)
  have h₃ := formula (n-3) (by omega)
  rw [show ((n-1 : ℕ) : ℤ) = (n:ℤ)-1 by omega] at h₁
  rw [show ((n-2 : ℕ) : ℤ) = (n:ℤ)-2 by omega] at h₂
  rw [show ((n-3 : ℕ) : ℤ) = (n:ℤ)-3 by omega] at h₃
  nlinarith only [h₀,h₁,h₂,h₃]

theorem seriesIdentity
    (small : ∀ n : ℕ, n ≤ 3 → highest n = 0)
    (formula : ∀ n : ℕ, 4 ≤ n → (highest n : ℤ) = (n:ℤ)^2+2*n-8) :
    series highest * (1-X)^3 = X^4*(16-21*X+7*X^2) := by
  have h₀ := small 0 (by decide)
  have h₁ := small 1 (by decide)
  have h₂ := small 2 (by decide)
  have h₃ := small 3 (by decide)
  have h₄ := formula 4 (by decide)
  have h₅ := formula 5 (by decide)
  have h₆ := formula 6 (by decide)
  norm_num at h₄ h₅ h₆
  have lhs (f : Series) : f*(1-X)^3 =
      f - 3 • (f*X^1) + 3 • (f*X^2) - f*X^3 := by
    simp only [nsmul_eq_mul]
    ring
  have rhs : (X^4*(16-21*X+7*X^2) : Series) =
      16 • X^4 - 21 • X^5 + 7 • X^6 := by
    simp only [nsmul_eq_mul]
    ring
  rw [lhs, rhs]
  apply PowerSeries.ext
  intro m
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow,
    series, coeff_mk]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  by_cases hm : m ≤ 6
  · interval_cases m <;> norm_num [h₀,h₁,h₂,h₃,h₄,h₅,h₆]
  · have hrec := recurrence formula m (by omega)
    split_ifs <;> omega

end A286429

namespace A286429

open OMA.S_oeis_a286429

theorem explicitHeight (n : ℕ) (hn : 4 ≤ n) :
    (highest n : ℤ) = (n:ℤ)^2 + 2*n - 8 := by
  have bound : ∀ v ∈ elevations n, v ≤ (n+1)^2-9 := fun _ hv => elevationBound hv
  have eq : highest n = (n+1)^2-9 := by
    apply le_antisymm
    · exact csSup_le ⟨0, Or.inl rfl⟩ bound
    · exact le_csSup ⟨_, bound⟩ (attained hn)
  have h9 : 9 ≤ (n+1)^2 := Nat.pow_le_pow_left (by omega : 3 ≤ n+1) 2
  rw [eq, Nat.cast_sub h9]
  push_cast
  ring

end A286429

theorem OMA.solution : type_of% @OMA.S_oeis_a286429.main := by
  exact ⟨A286429.explicitHeight, A286429.recurrence A286429.explicitHeight,
    A286429.seriesIdentity (fun _ hn => A286429.smallHighest hn) A286429.explicitHeight⟩
