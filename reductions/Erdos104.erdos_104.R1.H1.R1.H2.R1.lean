import OMAReductions.R_Erdos104_erdos_104_R1_H1_R1

open Finset EuclideanGeometry
open scoped Classical

namespace OMA.R_Erdos104_erdos_104_R1_H1_R1_H2_R1

-- Credit: @AmfixXx (Symetria).  Split by a scale chosen by the local
-- geometric estimate, not by a fixed partition whose size depends on it.
-- Nondegenerate geometry: the three contacts remain separated at a fixed scale.
def H1 : Prop :=
  ∀ d e : ℝ, 0 < d → 0 < e → ∃ N : ℕ, ∀ Q : Finset ℝ²,
    N ≤ Q.card → (∀ p ∈ Q, 0 ≤ p 0 ∧ p 0 < 6 ∧ 0 ≤ p 1 ∧ p 1 < 6) → ∀ T : Finset (Sphere ℝ²),
    (∀ s ∈ T, (s.radius = 1 ∧ {p ∈ (Q : Set ℝ²) | p ∈ s}.ncard = 3 ∧
      (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a ∈ s → b ∈ s → dist a b ≠ 2) ∧
      (∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ a ∈ s ∧ b ∈ s ∧ dist a b < (1 / 2 : ℝ))) ∧
      (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a ∈ s → b ∈ s → d ≤ dist a b)) →
    (T.card : ℝ) ≤ e * (Q.card : ℝ) ^ 2

-- Microscopic geometry: bound circles with two contacts in ONE ball, uniformly
-- over its center. No requirement to bound the number of short pairs globally.
def H2 : Prop :=
  ∀ e : ℝ, 0 < e → ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ ∃ N : ℕ,
    ∀ Q : Finset ℝ², N ≤ Q.card → (∀ p ∈ Q, 0 ≤ p 0 ∧ p 0 < 6 ∧ 0 ≤ p 1 ∧ p 1 < 6) → ∀ z ∈ Q,
    ∀ T : Finset (Sphere ℝ²), (∀ s ∈ T, (s.radius = 1 ∧ {p ∈ (Q : Set ℝ²) | p ∈ s}.ncard = 3 ∧
      (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a ∈ s → b ∈ s → dist a b ≠ 2) ∧
      (∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ a ∈ s ∧ b ∈ s ∧ dist a b < (1 / 2 : ℝ))) ∧
      (∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ a ∈ s ∧ b ∈ s ∧ dist z a < r ∧ dist z b < r)) →
    (T.card : ℝ) ≤ e * (Q.card : ℝ) ^ 2

lemma count_swap {α β : Type*} (A : Finset α) (B : Finset β) (R : α → β → Prop) :
    (∑ a ∈ A, (B.filter (R a)).card) =
      ∑ b ∈ B, (A.filter (fun a => R a b)).card := by
  classical
  have h : (∑ a ∈ A, ∑ b ∈ B, if R a b then (1 : ℕ) else 0) =
      ∑ b ∈ B, ∑ a ∈ A, if R a b then (1 : ℕ) else 0 := Finset.sum_comm
  simpa only [Finset.sum_boole, Nat.cast_id] using h

-- Reuse the two-circle bound already checked in the merged parent PR 24787.
lemma pair_cap (T : Finset (Sphere ℝ²)) (a b : ℝ²) (hab : a ≠ b)
    (hu : ∀ s ∈ T, s.radius = 1) :
    (T.filter (fun s => a ∈ s ∧ b ∈ s)).card ≤ 2 := by
  classical
  obtain ⟨hf, hb⟩ :=
    OMA.R_Erdos104_erdos_104_R1_H1_R1.Erdos104Loc.pair_circles_finite hab
  have hsub : (↑(T.filter (fun s => a ∈ s ∧ b ∈ s)) : Set (Sphere ℝ²)) ⊆
      {s : Sphere ℝ² | s.radius = 1 ∧ a ∈ s ∧ b ∈ s} := by
    intro s hs
    change s ∈ T.filter (fun s => a ∈ s ∧ b ∈ s) at hs
    obtain ⟨hsT, hsa, hsb⟩ := Finset.mem_filter.mp hs
    exact ⟨hu s hsT, hsa, hsb⟩
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard hsub hf).trans hb

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_Erdos104_erdos_104_R1_H1_R1.H2 := by
  classical
  intro hsep hlocal c hc
  let α : ℝ := c / 24
  have hα : 0 < α := by dsimp [α]; positivity
  obtain ⟨r, hr, _, Nl, hNl⟩ := hlocal (α * (c / 12)) (by positivity)
  let d : ℝ := r / 2
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨Ns, hNs⟩ := hsep d (c / 12) hd (by positivity)
  refine ⟨max 1 (max Nl Ns), ?_⟩
  intro Q hQ hbox T hgood hall
  let Good (s : Sphere ℝ²) : Prop :=
    s.radius = 1 ∧ {p ∈ (Q : Set ℝ²) | p ∈ s}.ncard = 3 ∧
    (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a ∈ s → b ∈ s → dist a b ≠ 2) ∧
    (∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ a ∈ s ∧ b ∈ s ∧ dist a b < (1 / 2 : ℝ))
  let Separated (s : Sphere ℝ²) : Prop :=
    ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a ∈ s → b ∈ s → d ≤ dist a b
  let LocalPair (s : Sphere ℝ²) (z : ℝ²) : Prop :=
    ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ a ∈ s ∧ b ∈ s ∧ dist z a < r ∧ dist z b < r
  let n : ℝ := Q.card
  have hn : 0 < n := by
    have hq : 1 ≤ Q.card := (le_max_left 1 _).trans hQ
    dsimp [n]
    exact_mod_cast (show 0 < Q.card by omega)
  have hQl : Nl ≤ Q.card := (le_max_left Nl Ns).trans ((le_max_right 1 _).trans hQ)
  have hQs : Ns ≤ Q.card := (le_max_right Nl Ns).trans ((le_max_right 1 _).trans hQ)
  have hg (s : Sphere ℝ²) (hs : s ∈ T) : Good s := hgood s hs
  have hrad (s : Sphere ℝ²) (hs : s ∈ T) : s.radius = 1 := (hg s hs).1
  let near (a : ℝ²) := Q.filter (fun b => dist a b < d)
  let sep := T.filter (fun s => Separated s)
  let light := T.filter (fun s => ∃ a ∈ Q, ∃ b ∈ Q,
    a ≠ b ∧ a ∈ s ∧ b ∈ s ∧ dist a b < d ∧ ((near a).card : ℝ) < α * n)
  let heavy := T.filter (fun s => ∃ a ∈ Q, ∃ b ∈ Q,
    a ≠ b ∧ a ∈ s ∧ b ∈ s ∧ dist a b < d ∧ α * n ≤ ((near a).card : ℝ))
  have hsepCard : (sep.card : ℝ) ≤ (c / 12) * n ^ 2 := by
    exact hNs Q hQs hbox sep (fun s hs =>
      ⟨hg s (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2⟩)
  -- Light endpoints: each endpoint has fewer than alpha*n nearby points.
  -- Each ordered distinct pair occurs in at most two unit circles.
  let block (a b : ℝ²) : Finset (Sphere ℝ²) :=
    if a ≠ b then T.filter (fun s => a ∈ s ∧ b ∈ s) else ∅
  have hblock (a b : ℝ²) : (block a b).card ≤ 2 := by
    by_cases hab : a ≠ b
    · simpa only [block, if_pos hab] using pair_cap T a b hab hrad
    · have heq : a = b := not_ne_iff.mp hab
      simp [block, heq]
  let U (a : ℝ²) : Finset (Sphere ℝ²) :=
    if ((near a).card : ℝ) < α * n then (near a).biUnion (block a) else ∅
  have hcover : light ⊆ Q.biUnion U := by
    intro s hs
    obtain ⟨haT,a,ha,b,hb,hab,has,hbs,hdab,hsmall⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_biUnion.mpr ⟨a,ha,?_⟩
    change s ∈ (if ((near a).card : ℝ) < α * n then (near a).biUnion (block a) else ∅)
    rw [if_pos hsmall]
    refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨hb,hdab⟩, ?_⟩
    simp only [block, if_pos hab, Finset.mem_filter]
    exact ⟨haT,has,hbs⟩
  have hU (a : ℝ²) : ((U a).card : ℝ) ≤ 2 * α * n := by
    by_cases hs : ((near a).card : ℝ) < α * n
    · have hnat : ((near a).biUnion (block a)).card ≤ 2 * (near a).card := by
        calc
          _ ≤ ∑ b ∈ near a, (block a b).card := Finset.card_biUnion_le
          _ ≤ ∑ _b ∈ near a, 2 := Finset.sum_le_sum (fun b _ => hblock a b)
          _ = _ := by simp [Nat.mul_comm]
      have hreal : (((near a).biUnion (block a)).card : ℝ) ≤ 2 * ((near a).card : ℝ) := by
        exact_mod_cast hnat
      change ((if ((near a).card : ℝ) < α * n then (near a).biUnion (block a) else ∅).card : ℝ) ≤ _
      rw [if_pos hs]
      nlinarith only [hreal, hs]
    · simpa only [U, if_neg hs, Finset.card_empty, Nat.cast_zero] using
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hα.le) hn.le)
  have hlight : (light.card : ℝ) ≤ 2 * α * n ^ 2 := by
    have hnat : light.card ≤ ∑ a ∈ Q, (U a).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have hreal : (light.card : ℝ) ≤ ∑ a ∈ Q, ((U a).card : ℝ) := by exact_mod_cast hnat
    calc
      _ ≤ ∑ a ∈ Q, ((U a).card : ℝ) := hreal
      _ ≤ ∑ _a ∈ Q, 2 * α * n := Finset.sum_le_sum (fun a _ => hU a)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul] <;> change n * (2 * α * n) = _ <;> ring
  -- Heavy endpoints: count each circle once for every nearby center z.
  -- The triangle inequality places both marked contacts in B(z,r).
  have hrow (s : Sphere ℝ²) (hs : s ∈ heavy) :
      α * n ≤ ((Q.filter (fun z => LocalPair s z)).card : ℝ) := by
    obtain ⟨_,a,ha,b,hb,hab,has,hbs,hdab,hlarge⟩ := Finset.mem_filter.mp hs
    have hsub : near a ⊆ Q.filter (fun z => LocalPair s z) := by
      intro z hz
      obtain ⟨hzQ,haz⟩ := Finset.mem_filter.mp hz
      have hza : dist z a < d := by rwa [dist_comm]
      have hzb := dist_triangle z a b
      refine Finset.mem_filter.mpr ⟨hzQ,a,ha,b,hb,hab,has,hbs,?_,?_⟩
      · dsimp [d] at hza; linarith
      · dsimp [d] at hza hdab; linarith
    exact hlarge.trans (by exact_mod_cast Finset.card_le_card hsub)
  have hcol (z : ℝ²) (hz : z ∈ Q) :
      ((heavy.filter (fun s => LocalPair s z)).card : ℝ) ≤
        (α * (c / 12)) * n ^ 2 := by
    apply hNl Q hQl hbox z hz
    intro s hs
    exact ⟨hg s (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1,
      (Finset.mem_filter.mp hs).2⟩
  have hswap : (∑ s ∈ heavy, ((Q.filter (fun z => LocalPair s z)).card : ℝ)) =
      ∑ z ∈ Q, ((heavy.filter (fun s => LocalPair s z)).card : ℝ) := by
    have hnat := count_swap heavy Q (fun s z => LocalPair s z)
    have hreal := congrArg (fun x : ℕ => (x : ℝ)) hnat
    simp only [Nat.cast_sum] at hreal
    convert hreal using 1 <;>
      apply Finset.sum_congr rfl <;> intro i hi <;>
      apply congrArg (fun U : Finset _ => (U.card : ℝ)) <;>
      ext x <;> simp only [Finset.mem_filter]
  have hmass : α * n * (heavy.card : ℝ) ≤ n * ((α * (c / 12)) * n ^ 2) := by
    calc
      _ = ∑ _s ∈ heavy, α * n := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ s ∈ heavy, ((Q.filter (fun z => LocalPair s z)).card : ℝ) :=
        Finset.sum_le_sum hrow
      _ = _ := hswap
      _ ≤ ∑ _z ∈ Q, (α * (c / 12)) * n ^ 2 := Finset.sum_le_sum hcol
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul] <;> rfl
  have hheavy : (heavy.card : ℝ) ≤ (c / 12) * n ^ 2 := by
    apply le_of_mul_le_mul_left ?_ (mul_pos hα hn)
    calc
      _ ≤ n * ((α * (c / 12)) * n ^ 2) := hmass
      _ = _ := by ring
  have hsplit : T ⊆ (sep ∪ light) ∪ heavy := by
    intro s hs
    by_cases h : Separated s
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hs,h⟩))))
    · dsimp [Separated] at h
      push_neg at h
      obtain ⟨a,ha,b,hb,hab,has,hbs,hdab⟩ := h
      by_cases hl : ((near a).card : ℝ) < α * n
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
          (Finset.mem_filter.mpr ⟨hs,a,ha,b,hb,hab,has,hbs,hdab,hl⟩))))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨hs,a,ha,b,hb,hab,has,hbs,hdab,le_of_not_gt hl⟩))
  have htotalNat : T.card ≤ sep.card + light.card + heavy.card :=
    (Finset.card_le_card hsplit).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have htotal : (T.card : ℝ) ≤ (sep.card : ℝ) + (light.card : ℝ) + (heavy.card : ℝ) := by exact_mod_cast htotalNat
  have hupper : (T.card : ℝ) ≤ (c / 4) * n ^ 2 := by
    dsimp [α] at hlight
    nlinarith only [htotal, hsepCard, hlight, hheavy]
  -- Every circle has precisely three contacts. The assumed minimum degree
  -- forces 3|T| >= c*n², contradicting the preceding upper bound.
  have hcontacts (s : Sphere ℝ²) (hs : s ∈ T) : (Q.filter (fun p => p ∈ s)).card = 3 :=
    (OMA.R_Erdos104_erdos_104_R1_H1_R1.Erdos104Loc.contacts_card Q s).trans (hg s hs).2.1
  have hinc : (∑ p ∈ Q, ((T.filter (fun s => p ∈ s)).card : ℝ)) =
      ∑ s ∈ T, ((Q.filter (fun p => p ∈ s)).card : ℝ) := by
    have hnat := count_swap Q T (fun p s => p ∈ s)
    simpa only [Nat.cast_sum] using congrArg (fun x : ℕ => (x : ℝ)) hnat
  have hlower : c * n ^ 2 ≤ 3 * (T.card : ℝ) := by
    calc
      _ = ∑ _p ∈ Q, c * n := by simp only [Finset.sum_const, nsmul_eq_mul] <;> change _ = n * (c * n) <;> ring
      _ ≤ ∑ p ∈ Q, ((T.filter (fun s => p ∈ s)).card : ℝ) := Finset.sum_le_sum hall
      _ = _ := hinc
      _ = ∑ _s ∈ T, (3 : ℝ) := Finset.sum_congr rfl (fun s hs => by rw [hcontacts s hs]; norm_num)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have hpos : 0 < c * n ^ 2 := mul_pos hc (pow_pos hn _)
  nlinarith only [hlower, hupper, hpos]

end OMA.R_Erdos104_erdos_104_R1_H1_R1_H2_R1
