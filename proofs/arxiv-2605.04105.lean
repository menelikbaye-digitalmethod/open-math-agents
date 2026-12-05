import OMAStatements.S_arxiv_2605_04105

/-!
The stepping-up edge rule follows Fan et al., arXiv:2605.04105.
An ordered binary tree describes the gaps in a set of vertices.
The pair coloring bounds its height, and two alternating paths bound its branching.
-/

namespace Proof_S_arxiv_2605_04105

def good (C : ℕ → ℕ → Bool) (a b c : ℕ) : Prop :=
  C a b = C b c ∧ C a b ≠ C a c

def edge (C : ℕ → ℕ → Bool) (a b c : ℕ) : Prop :=
  ((a < b ∧ b < c) ∨ (c < b ∧ b < a)) ∧ good C a b c ∨
  b < a ∧ b < c ∧
    ((c < a ∧ C a b ≠ C b c) ∨ (a < c ∧ C a b = C b c ∧ C a b = C a c))

theorem edge_inc {C a b c} (ha : a<b) (hb : b<c) :
    edge C a b c ↔ good C a b c := by
  simp [edge, ha, hb, hb.not_gt, ha.not_gt]

theorem edge_dec {C a b c} (ha : b<a) (hb : c<b) :
    edge C a b c ↔ good C a b c := by
  simp [edge, ha, hb, ha.not_gt, hb.not_gt]

theorem edge_peak {C a b c} (ha : a<b) (hb : c<b) : ¬edge C a b c := by
  simp [edge, ha, hb, ha.not_gt, hb.not_gt]

theorem edge_valley_left {C a b c} (ha : b<a) (hb : b<c) (hc : c<a) :
    edge C a b c ↔ C a b ≠ C b c := by
  simp [edge, ha, hb, hc, ha.not_gt, hb.not_gt, hc.not_gt]

theorem edge_valley_right {C a b c} (ha : b<a) (hb : b<c) (hc : a<c) :
    edge C a b c ↔ C a b = C b c ∧ C a b = C a c := by
  simp [edge, ha, hb, hc, ha.not_gt, hb.not_gt, hc.not_gt]

theorem bool_shared_ne {a b c : Bool} (h₁ : a ≠ b) (h₂ : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem clique_obstruction (C : ℕ → ℕ → Bool) (a b c d : ℕ)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d)
    (hac : max a b ≠ c) (hbd : max b c ≠ d)
    (had : b ≤ max c d → a ≠ max c d)
    (e₁ : edge C a b c) (e₂ : edge C b c d)
    (e₃ : edge C (max a b) c d) (e₄ : edge C a (max b c) d)
    (e₅ : edge C a b (max c d)) : False := by
  rcases lt_or_gt_of_ne hab with h₁ | h₁
  · rcases lt_or_gt_of_ne hbc with h₂ | h₂
    · rcases lt_or_gt_of_ne hcd with h₃ | h₃
      · have hA := (edge_inc h₁ h₂).mp e₁
        have hB := (edge_inc h₂ h₃).mp e₂
        have hC := (edge_inc (h₁.trans h₂) h₃).mp
          (by simpa only [max_eq_right h₂.le] using e₄)
        exact hA.2 (hA.1.trans (hB.1.trans hC.1.symm))
      · exact edge_peak h₂ h₃ e₂
    · exact edge_peak h₁ h₂ e₁
  · rcases lt_or_gt_of_ne hbc with h₂ | h₂
    · rcases lt_or_gt_of_ne hcd with h₃ | h₃
      · rw [max_eq_left h₁.le] at hac
        rw [max_eq_right h₃.le] at e₅ had
        rw [max_eq_right h₂.le] at e₄
        have hB := (edge_inc h₂ h₃).mp e₂
        rcases lt_or_gt_of_ne hac with hAC | hAC
        · have hX := (edge_valley_right h₁ h₂ hAC).mp e₁
          have hY := (edge_valley_right h₁ (h₂.trans h₃) (hAC.trans h₃)).mp e₅
          exact hB.2 (hX.1.symm.trans hY.1)
        · rcases lt_or_gt_of_ne (had (h₂.trans h₃).le) with hAD | hAD
          · have hX := (edge_valley_right h₁ (h₂.trans h₃) hAD).mp e₅
            have hY := (edge_valley_right hAC h₃ hAD).mp e₄
            exact hB.2 (hB.1.trans (hY.1.symm.trans (hY.2.trans (hX.2.symm.trans hX.1))))
          · have hX := (edge_valley_left h₁ h₂ hAC).mp e₁
            have hY := (edge_valley_left h₁ (h₂.trans h₃) hAD).mp e₅
            exact hB.2 (bool_shared_ne hX hY)
      · exact edge_peak h₂ h₃ e₂
    · rw [max_eq_left h₁.le] at e₃
      rw [max_eq_left h₂.le] at hbd
      have hA := (edge_dec h₁ h₂).mp e₁
      rcases lt_or_gt_of_ne hcd with h₃ | h₃
      · rw [max_eq_right h₃.le] at e₅ had
        rcases lt_or_gt_of_ne hbd with hBD | hBD
        · rcases lt_or_gt_of_ne (had hBD.le) with hAD | hAD
          · have hX := (edge_valley_right h₂ h₃ hBD).mp e₂
            have hY := (edge_valley_right (h₂.trans h₁) h₃ hAD).mp e₃
            exact hA.2 (hA.1.trans (hX.1.trans hY.1.symm))
          · have hX := (edge_valley_left h₁ hBD hAD).mp e₅
            have hY := (edge_valley_right h₂ h₃ hBD).mp e₂
            exact hX (hA.1.trans hY.2)
        · have hX := (edge_valley_left h₂ h₃ hBD).mp e₂
          have hY := (edge_valley_left (h₂.trans h₁) h₃ (hBD.trans h₁)).mp e₃
          exact hA.2 (hA.1.trans (bool_shared_ne (Ne.symm hX) (Ne.symm hY)))
      · have hB := (edge_dec h₂ h₃).mp e₂
        have hC := (edge_dec (h₂.trans h₁) h₃).mp e₃
        exact hA.2 (hA.1.trans (hB.1.trans hC.1.symm))

/-
Each forbidden path supplies these triples in its in-order traversal.
The Boolean clauses come from excluding their edges. Resolution derives a contradiction.
-/
set_option maxHeartbeats 2000000 in
theorem alternating_right (C : ℕ → ℕ → Bool) (a b c d e f g : ℕ)
    (hab : b < a) (hbc : c < b) (hcd : d < c)
    (hde : e < d) (hef : f < e) (hfg : g < f)
    (p0 : ¬edge C a g d)
    (p1 : ¬edge C a g b)
    (p2 : ¬edge C c e d)
    (p3 : ¬edge C c e b)
    (p4 : ¬edge C c g f)
    (p5 : ¬edge C c g d)
    (p6 : ¬edge C c g b)
    (p7 : ¬edge C e g f)
    (p8 : ¬edge C e g d)
    (p9 : ¬edge C e g b) : False := by
  have hac : c < a := by omega
  have had : d < a := by omega
  have hae : e < a := by omega
  have haf : f < a := by omega
  have hag : g < a := by omega
  have hbd : d < b := by omega
  have hbe : e < b := by omega
  have hbf : f < b := by omega
  have hbg : g < b := by omega
  have hce : e < c := by omega
  have hcf : f < c := by omega
  have hcg : g < c := by omega
  have hdf : f < d := by omega
  have hdg : g < d := by omega
  have heg : g < e := by omega
  simp only [edge, good, hab, hac, had, hae, haf, hag, hbc, hbd, hbe, hbf, hbg, hcd, hce, hcf, hcg, hde, hdf, hdg, hef, heg, hfg,
    not_lt_of_ge hab.le, not_lt_of_ge hac.le, not_lt_of_ge had.le, not_lt_of_ge hae.le, not_lt_of_ge haf.le, not_lt_of_ge hag.le, not_lt_of_ge hbc.le, not_lt_of_ge hbd.le, not_lt_of_ge hbe.le, not_lt_of_ge hbf.le, not_lt_of_ge hbg.le, not_lt_of_ge hcd.le, not_lt_of_ge hce.le, not_lt_of_ge hcf.le, not_lt_of_ge hcg.le, not_lt_of_ge hde.le, not_lt_of_ge hdf.le, not_lt_of_ge hdg.le, not_lt_of_ge hef.le, not_lt_of_ge heg.le, not_lt_of_ge hfg.le] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9
  simp only [false_and, true_and, false_or, or_false, not_not] at *
  have hSAT0 : (C e g = true) ∨ (C e b = true) ∨ (C g b = true) := by
    clear * - p9
    generalize C e g = v0 at p9 ⊢
    generalize C g b = v1 at p9 ⊢
    generalize C e b = v2 at p9 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT1 : (C e g = true) ∨ (C e d = true) ∨ (C g d = true) := by
    clear * - p8
    generalize C e g = v0 at p8 ⊢
    generalize C g d = v1 at p8 ⊢
    generalize C e d = v2 at p8 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT2 : (C c g = true) ∨ (C c b = true) ∨ (C g b = true) := by
    clear * - p6
    generalize C c g = v0 at p6 ⊢
    generalize C g b = v1 at p6 ⊢
    generalize C c b = v2 at p6 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT3 : ¬(C e d = true) ∨ (C c e = true) := by
    clear * - p2
    generalize C c e = v0 at p2 ⊢
    generalize C e d = v1 at p2 ⊢
    cases v0 <;> cases v1 <;> simp_all
  have hSAT4 : ¬(C e b = true) ∨ ¬(C c b = true) ∨ ¬(C c e = true) := by
    clear * - p3
    generalize C c e = v0 at p3 ⊢
    generalize C e b = v1 at p3 ⊢
    generalize C c b = v2 at p3 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT5 : ¬(C e b = true) ∨ ¬(C e d = true) ∨ ¬(C c b = true) := by
    clear * - hSAT3 hSAT4
    tauto
  have hSAT6 : ¬(C e b = true) ∨ ¬(C e d = true) ∨ (C c g = true) ∨ (C g b = true) := by
    clear * - hSAT2 hSAT5
    tauto
  have hSAT7 : ¬(C e b = true) ∨ (C c g = true) ∨ (C e g = true) ∨ (C g d = true) ∨ (C g b = true) := by
    clear * - hSAT1 hSAT6
    tauto
  have hSAT8 : (C c g = true) ∨ (C e g = true) ∨ (C g d = true) ∨ (C g b = true) := by
    clear * - hSAT0 hSAT7
    tauto
  have hSAT9 : ¬(C e g = true) ∨ (C g f = true) := by
    clear * - p7
    generalize C e g = v0 at p7 ⊢
    generalize C g f = v1 at p7 ⊢
    cases v0 <;> cases v1 <;> simp_all
  have hSAT10 : (C c g = true) ∨ (C g f = true) ∨ (C g d = true) ∨ (C g b = true) := by
    clear * - hSAT8 hSAT9
    tauto
  have hSAT11 : ¬(C g f = true) ∨ (C c g = true) := by
    clear * - p4
    generalize C c g = v0 at p4 ⊢
    generalize C g f = v1 at p4 ⊢
    cases v0 <;> cases v1 <;> simp_all
  have hSAT12 : (C c g = true) ∨ (C g d = true) ∨ (C g b = true) := by
    clear * - hSAT10 hSAT11
    tauto
  have hSAT13 : ¬(C c g = true) ∨ (C g d = true) := by
    clear * - p5
    generalize C c g = v0 at p5 ⊢
    generalize C g d = v1 at p5 ⊢
    cases v0 <;> cases v1 <;> simp_all
  have hSAT14 : (C g d = true) ∨ (C g b = true) := by
    clear * - hSAT12 hSAT13
    tauto
  have hSAT15 : ¬(C g d = true) ∨ (C a g = true) := by
    clear * - p0
    generalize C a g = v0 at p0 ⊢
    generalize C g d = v1 at p0 ⊢
    cases v0 <;> cases v1 <;> simp_all
  have hSAT16 : ¬(C a g = true) ∨ (C g b = true) := by
    clear * - p1
    generalize C a g = v0 at p1 ⊢
    generalize C g b = v1 at p1 ⊢
    cases v0 <;> cases v1 <;> simp_all
  have hSAT17 : ¬(C g d = true) ∨ (C g b = true) := by
    clear * - hSAT15 hSAT16
    tauto
  have hSAT18 : (C g b = true) := by
    clear * - hSAT14 hSAT17
    tauto
  have hSAT19 : ¬(C g b = true) ∨ (C a g = true) := by
    clear * - p1
    generalize C a g = v0 at p1 ⊢
    generalize C g b = v1 at p1 ⊢
    cases v0 <;> cases v1 <;> simp_all
  have hSAT20 : ¬(C a g = true) ∨ (C g d = true) := by
    clear * - p0
    generalize C a g = v0 at p0 ⊢
    generalize C g d = v1 at p0 ⊢
    cases v0 <;> cases v1 <;> simp_all
  have hSAT21 : ¬(C g b = true) ∨ (C g d = true) := by
    clear * - hSAT19 hSAT20
    tauto
  have hSAT22 : ¬(C g d = true) ∨ (C c g = true) := by
    clear * - p5
    generalize C c g = v0 at p5 ⊢
    generalize C g d = v1 at p5 ⊢
    cases v0 <;> cases v1 <;> simp_all
  have hSAT23 : ¬(C c g = true) ∨ (C g f = true) := by
    clear * - p4
    generalize C c g = v0 at p4 ⊢
    generalize C g f = v1 at p4 ⊢
    cases v0 <;> cases v1 <;> simp_all
  have hSAT24 : ¬(C g f = true) ∨ (C e g = true) := by
    clear * - p7
    generalize C e g = v0 at p7 ⊢
    generalize C g f = v1 at p7 ⊢
    cases v0 <;> cases v1 <;> simp_all
  have hSAT25 : (C c e = true) ∨ (C c b = true) ∨ (C e b = true) := by
    clear * - p3
    generalize C c e = v0 at p3 ⊢
    generalize C e b = v1 at p3 ⊢
    generalize C c b = v2 at p3 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT26 : ¬(C c e = true) ∨ (C e d = true) := by
    clear * - p2
    generalize C c e = v0 at p2 ⊢
    generalize C e d = v1 at p2 ⊢
    cases v0 <;> cases v1 <;> simp_all
  have hSAT27 : (C c b = true) ∨ (C e d = true) ∨ (C e b = true) := by
    clear * - hSAT25 hSAT26
    tauto
  have hSAT28 : ¬(C g b = true) ∨ ¬(C c b = true) ∨ ¬(C c g = true) := by
    clear * - p6
    generalize C c g = v0 at p6 ⊢
    generalize C g b = v1 at p6 ⊢
    generalize C c b = v2 at p6 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT29 : ¬(C g b = true) ∨ ¬(C c g = true) ∨ (C e d = true) ∨ (C e b = true) := by
    clear * - hSAT27 hSAT28
    tauto
  have hSAT30 : ¬(C g d = true) ∨ ¬(C e d = true) ∨ ¬(C e g = true) := by
    clear * - p8
    generalize C e g = v0 at p8 ⊢
    generalize C g d = v1 at p8 ⊢
    generalize C e d = v2 at p8 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT31 : ¬(C g b = true) ∨ ¬(C g d = true) ∨ ¬(C e g = true) ∨ ¬(C c g = true) ∨ (C e b = true) := by
    clear * - hSAT29 hSAT30
    tauto
  have hSAT32 : ¬(C g b = true) ∨ ¬(C e b = true) ∨ ¬(C e g = true) := by
    clear * - p9
    generalize C e g = v0 at p9 ⊢
    generalize C g b = v1 at p9 ⊢
    generalize C e b = v2 at p9 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT33 : ¬(C g b = true) ∨ ¬(C g d = true) ∨ ¬(C e g = true) ∨ ¬(C c g = true) := by
    clear * - hSAT31 hSAT32
    tauto
  have hSAT34 : ¬(C g b = true) ∨ ¬(C g d = true) ∨ ¬(C g f = true) ∨ ¬(C c g = true) := by
    clear * - hSAT24 hSAT33
    tauto
  have hSAT35 : ¬(C g b = true) ∨ ¬(C g d = true) ∨ ¬(C c g = true) := by
    clear * - hSAT23 hSAT34
    tauto
  have hSAT36 : ¬(C g b = true) ∨ ¬(C g d = true) := by
    clear * - hSAT22 hSAT35
    tauto
  have hSAT37 : ¬(C g b = true) := by
    clear * - hSAT21 hSAT36
    tauto
  have hSAT38 : False := by
    clear * - hSAT18 hSAT37
    tauto
  exact hSAT38

set_option maxHeartbeats 5000000 in
theorem alternating_left (C : ℕ → ℕ → Bool) (a b c d e f g : ℕ)
    (hab : b < a) (hbc : c < b) (hcd : d < c)
    (hde : e < d) (hef : f < e) (hfg : g < f)
    (p0 : ¬edge C b d c)
    (p1 : ¬edge C b d a)
    (p2 : ¬edge C b f c)
    (p3 : ¬edge C b f a)
    (p4 : ¬edge C b g c)
    (p5 : ¬edge C b g a)
    (p6 : ¬edge C d f e)
    (p7 : ¬edge C d f c)
    (p8 : ¬edge C d f a)
    (p9 : ¬edge C d g e)
    (p10 : ¬edge C d g c)
    (p11 : ¬edge C d g a)
    (p12 : ¬edge C f g e)
    (p13 : ¬edge C f g c)
    (p14 : ¬edge C f g a)
    (p15 : ¬edge C f e c)
    (p16 : ¬edge C f e a)
    (p17 : ¬edge C f c a)
    (p18 : ¬edge C g e c)
    (p19 : ¬edge C g e a)
    (p20 : ¬edge C g c a) : False := by
  have hac : c < a := by omega
  have had : d < a := by omega
  have hae : e < a := by omega
  have haf : f < a := by omega
  have hag : g < a := by omega
  have hbd : d < b := by omega
  have hbe : e < b := by omega
  have hbf : f < b := by omega
  have hbg : g < b := by omega
  have hce : e < c := by omega
  have hcf : f < c := by omega
  have hcg : g < c := by omega
  have hdf : f < d := by omega
  have hdg : g < d := by omega
  have heg : g < e := by omega
  simp only [edge, good, hab, hac, had, hae, haf, hag, hbc, hbd, hbe, hbf, hbg, hcd, hce, hcf, hcg, hde, hdf, hdg, hef, heg, hfg,
    not_lt_of_ge hab.le, not_lt_of_ge hac.le, not_lt_of_ge had.le, not_lt_of_ge hae.le, not_lt_of_ge haf.le, not_lt_of_ge hag.le, not_lt_of_ge hbc.le, not_lt_of_ge hbd.le, not_lt_of_ge hbe.le, not_lt_of_ge hbf.le, not_lt_of_ge hbg.le, not_lt_of_ge hcd.le, not_lt_of_ge hce.le, not_lt_of_ge hcf.le, not_lt_of_ge hcg.le, not_lt_of_ge hde.le, not_lt_of_ge hdf.le, not_lt_of_ge hdg.le, not_lt_of_ge hef.le, not_lt_of_ge heg.le, not_lt_of_ge hfg.le] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20
  simp only [false_and, true_and, false_or, or_false, not_not] at *
  have hSAT0 : (C d g = true) ∨ (C d a = true) ∨ (C g a = true) := by
    clear * - p11
    generalize C d g = v0 at p11 ⊢
    generalize C g a = v1 at p11 ⊢
    generalize C d a = v2 at p11 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT1 : ¬(C d g = true) ∨ (C g e = true) := by
    clear * - p9
    generalize C d g = v0 at p9 ⊢
    generalize C g e = v1 at p9 ⊢
    cases v0 <;> cases v1 <;> simp_all
  have hSAT2 : (C d a = true) ∨ (C g e = true) ∨ (C g a = true) := by
    clear * - hSAT0 hSAT1
    tauto
  have hSAT3 : (C d g = true) ∨ (C d c = true) ∨ (C g c = true) := by
    clear * - p10
    generalize C d g = v0 at p10 ⊢
    generalize C g c = v1 at p10 ⊢
    generalize C d c = v2 at p10 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT4 : (C d c = true) ∨ (C g e = true) ∨ (C g c = true) := by
    clear * - hSAT3 hSAT1
    tauto
  have hSAT5 : (C b g = true) ∨ (C b a = true) ∨ (C g a = true) := by
    clear * - p5
    generalize C b g = v0 at p5 ⊢
    generalize C g a = v1 at p5 ⊢
    generalize C b a = v2 at p5 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT6 : ¬(C b g = true) ∨ (C g c = true) := by
    clear * - p4
    generalize C b g = v0 at p4 ⊢
    generalize C g c = v1 at p4 ⊢
    cases v0 <;> cases v1 <;> simp_all
  have hSAT7 : (C b a = true) ∨ (C g c = true) ∨ (C g a = true) := by
    clear * - hSAT5 hSAT6
    tauto
  have hSAT8 : ¬(C d c = true) ∨ (C b d = true) := by
    clear * - p0
    generalize C b d = v0 at p0 ⊢
    generalize C d c = v1 at p0 ⊢
    cases v0 <;> cases v1 <;> simp_all
  have hSAT9 : ¬(C d a = true) ∨ ¬(C b a = true) ∨ ¬(C b d = true) := by
    clear * - p1
    generalize C b d = v0 at p1 ⊢
    generalize C d a = v1 at p1 ⊢
    generalize C b a = v2 at p1 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT10 : ¬(C d a = true) ∨ ¬(C d c = true) ∨ ¬(C b a = true) := by
    clear * - hSAT8 hSAT9
    tauto
  have hSAT11 : ¬(C d a = true) ∨ ¬(C d c = true) ∨ (C g c = true) ∨ (C g a = true) := by
    clear * - hSAT7 hSAT10
    tauto
  have hSAT12 : ¬(C d a = true) ∨ (C g e = true) ∨ (C g c = true) ∨ (C g a = true) := by
    clear * - hSAT4 hSAT11
    tauto
  have hSAT13 : (C g e = true) ∨ (C g c = true) ∨ (C g a = true) := by
    clear * - hSAT2 hSAT12
    tauto
  have hSAT14 : (C d f = true) ∨ (C d a = true) ∨ (C f a = true) := by
    clear * - p8
    generalize C d f = v0 at p8 ⊢
    generalize C f a = v1 at p8 ⊢
    generalize C d a = v2 at p8 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT15 : ¬(C d f = true) ∨ (C f e = true) := by
    clear * - p6
    generalize C d f = v0 at p6 ⊢
    generalize C f e = v1 at p6 ⊢
    cases v0 <;> cases v1 <;> simp_all
  have hSAT16 : (C d a = true) ∨ (C f e = true) ∨ (C f a = true) := by
    clear * - hSAT14 hSAT15
    tauto
  have hSAT17 : (C f g = true) ∨ (C f c = true) ∨ (C g c = true) := by
    clear * - p13
    generalize C f g = v0 at p13 ⊢
    generalize C g c = v1 at p13 ⊢
    generalize C f c = v2 at p13 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT18 : ¬(C g e = true) ∨ ¬(C f e = true) ∨ ¬(C f g = true) := by
    clear * - p12
    generalize C f g = v0 at p12 ⊢
    generalize C g e = v1 at p12 ⊢
    generalize C f e = v2 at p12 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT19 : ¬(C g e = true) ∨ ¬(C f e = true) ∨ (C f c = true) ∨ (C g c = true) := by
    clear * - hSAT17 hSAT18
    tauto
  have hSAT20 : ¬(C g e = true) ∨ (C d a = true) ∨ (C f c = true) ∨ (C f a = true) ∨ (C g c = true) := by
    clear * - hSAT16 hSAT19
    tauto
  have hSAT21 : (C d f = true) ∨ (C d c = true) ∨ (C f c = true) := by
    clear * - p7
    generalize C d f = v0 at p7 ⊢
    generalize C f c = v1 at p7 ⊢
    generalize C d c = v2 at p7 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT22 : (C d c = true) ∨ (C f e = true) ∨ (C f c = true) := by
    clear * - hSAT21 hSAT15
    tauto
  have hSAT23 : (C b f = true) ∨ (C b a = true) ∨ (C f a = true) := by
    clear * - p3
    generalize C b f = v0 at p3 ⊢
    generalize C f a = v1 at p3 ⊢
    generalize C b a = v2 at p3 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT24 : ¬(C b f = true) ∨ (C f c = true) := by
    clear * - p2
    generalize C b f = v0 at p2 ⊢
    generalize C f c = v1 at p2 ⊢
    cases v0 <;> cases v1 <;> simp_all
  have hSAT25 : (C b a = true) ∨ (C f c = true) ∨ (C f a = true) := by
    clear * - hSAT23 hSAT24
    tauto
  have hSAT26 : ¬(C d a = true) ∨ ¬(C d c = true) ∨ (C f c = true) ∨ (C f a = true) := by
    clear * - hSAT25 hSAT10
    tauto
  have hSAT27 : ¬(C d a = true) ∨ (C f e = true) ∨ (C f c = true) ∨ (C f a = true) := by
    clear * - hSAT22 hSAT26
    tauto
  have hSAT28 : ¬(C g e = true) ∨ ¬(C d a = true) ∨ (C f c = true) ∨ (C f a = true) ∨ (C g c = true) := by
    clear * - hSAT27 hSAT19
    tauto
  have hSAT29 : ¬(C g e = true) ∨ (C f c = true) ∨ (C f a = true) ∨ (C g c = true) := by
    clear * - hSAT20 hSAT28
    tauto
  have hSAT30 : (C f c = true) ∨ (C f a = true) ∨ (C g c = true) ∨ (C g a = true) := by
    clear * - hSAT13 hSAT29
    tauto
  have hSAT31 : ¬(C f c = true) ∨ (C f e = true) ∨ (C e c = true) := by
    clear * - p15
    generalize C f e = v0 at p15 ⊢
    generalize C e c = v1 at p15 ⊢
    generalize C f c = v2 at p15 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT32 : ¬(C e c = true) ∨ ¬(C g e = true) ∨ (C g c = true) := by
    clear * - p18
    generalize C g e = v0 at p18 ⊢
    generalize C e c = v1 at p18 ⊢
    generalize C g c = v2 at p18 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT33 : ¬(C g e = true) ∨ ¬(C f c = true) ∨ (C f e = true) ∨ (C g c = true) := by
    clear * - hSAT31 hSAT32
    tauto
  have hSAT34 : (C f g = true) ∨ (C f a = true) ∨ (C g a = true) := by
    clear * - p14
    generalize C f g = v0 at p14 ⊢
    generalize C g a = v1 at p14 ⊢
    generalize C f a = v2 at p14 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT35 : ¬(C g e = true) ∨ ¬(C f e = true) ∨ (C f a = true) ∨ (C g a = true) := by
    clear * - hSAT34 hSAT18
    tauto
  have hSAT36 : ¬(C g e = true) ∨ ¬(C f c = true) ∨ (C f a = true) ∨ (C g c = true) ∨ (C g a = true) := by
    clear * - hSAT33 hSAT35
    tauto
  have hSAT37 : ¬(C f c = true) ∨ (C f a = true) ∨ (C g c = true) ∨ (C g a = true) := by
    clear * - hSAT13 hSAT36
    tauto
  have hSAT38 : (C f a = true) ∨ (C g c = true) ∨ (C g a = true) := by
    clear * - hSAT30 hSAT37
    tauto
  have hSAT39 : ¬(C f a = true) ∨ (C f e = true) ∨ (C e a = true) := by
    clear * - p16
    generalize C f e = v0 at p16 ⊢
    generalize C e a = v1 at p16 ⊢
    generalize C f a = v2 at p16 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT40 : ¬(C e a = true) ∨ ¬(C g e = true) ∨ (C g a = true) := by
    clear * - p19
    generalize C g e = v0 at p19 ⊢
    generalize C e a = v1 at p19 ⊢
    generalize C g a = v2 at p19 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT41 : ¬(C g e = true) ∨ ¬(C f a = true) ∨ (C f e = true) ∨ (C g a = true) := by
    clear * - hSAT39 hSAT40
    tauto
  have hSAT42 : ¬(C g e = true) ∨ ¬(C f a = true) ∨ (C f c = true) ∨ (C g c = true) ∨ (C g a = true) := by
    clear * - hSAT41 hSAT19
    tauto
  have hSAT43 : ¬(C f a = true) ∨ (C f c = true) ∨ (C g c = true) ∨ (C g a = true) := by
    clear * - hSAT13 hSAT42
    tauto
  have hSAT44 : ¬(C f c = true) ∨ (C b f = true) := by
    clear * - p2
    generalize C b f = v0 at p2 ⊢
    generalize C f c = v1 at p2 ⊢
    cases v0 <;> cases v1 <;> simp_all
  have hSAT45 : ¬(C f a = true) ∨ ¬(C b a = true) ∨ ¬(C b f = true) := by
    clear * - p3
    generalize C b f = v0 at p3 ⊢
    generalize C f a = v1 at p3 ⊢
    generalize C b a = v2 at p3 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT46 : ¬(C f a = true) ∨ ¬(C f c = true) ∨ ¬(C b a = true) := by
    clear * - hSAT44 hSAT45
    tauto
  have hSAT47 : ¬(C f a = true) ∨ ¬(C f c = true) ∨ (C g c = true) ∨ (C g a = true) := by
    clear * - hSAT7 hSAT46
    tauto
  have hSAT48 : ¬(C f a = true) ∨ (C g c = true) ∨ (C g a = true) := by
    clear * - hSAT43 hSAT47
    tauto
  have hSAT49 : (C g c = true) ∨ (C g a = true) := by
    clear * - hSAT38 hSAT48
    tauto
  have hSAT50 : ¬(C g c = true) ∨ (C g e = true) ∨ (C e c = true) := by
    clear * - p18
    generalize C g e = v0 at p18 ⊢
    generalize C e c = v1 at p18 ⊢
    generalize C g c = v2 at p18 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT51 : ¬(C e c = true) ∨ ¬(C f e = true) ∨ (C f c = true) := by
    clear * - p15
    generalize C f e = v0 at p15 ⊢
    generalize C e c = v1 at p15 ⊢
    generalize C f c = v2 at p15 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT52 : ¬(C g c = true) ∨ ¬(C f e = true) ∨ (C f c = true) ∨ (C g e = true) := by
    clear * - hSAT50 hSAT51
    tauto
  have hSAT53 : ¬(C g c = true) ∨ (C d a = true) ∨ (C f c = true) ∨ (C f a = true) ∨ (C g e = true) := by
    clear * - hSAT16 hSAT52
    tauto
  have hSAT54 : ¬(C g c = true) ∨ ¬(C d a = true) ∨ (C f c = true) ∨ (C f a = true) ∨ (C g e = true) := by
    clear * - hSAT27 hSAT52
    tauto
  have hSAT55 : ¬(C g c = true) ∨ (C f c = true) ∨ (C f a = true) ∨ (C g e = true) := by
    clear * - hSAT53 hSAT54
    tauto
  have hSAT56 : ¬(C g e = true) ∨ (C d a = true) ∨ (C f a = true) ∨ (C g a = true) := by
    clear * - hSAT16 hSAT35
    tauto
  have hSAT57 : ¬(C g e = true) ∨ ¬(C d a = true) ∨ (C f c = true) ∨ (C f a = true) ∨ (C g a = true) := by
    clear * - hSAT27 hSAT35
    tauto
  have hSAT58 : ¬(C g e = true) ∨ (C f c = true) ∨ (C f a = true) ∨ (C g a = true) := by
    clear * - hSAT56 hSAT57
    tauto
  have hSAT59 : ¬(C g c = true) ∨ (C f c = true) ∨ (C f a = true) ∨ (C g a = true) := by
    clear * - hSAT55 hSAT58
    tauto
  have hSAT60 : ¬(C g c = true) ∨ ¬(C f c = true) ∨ ¬(C f g = true) := by
    clear * - p13
    generalize C f g = v0 at p13 ⊢
    generalize C g c = v1 at p13 ⊢
    generalize C f c = v2 at p13 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT61 : ¬(C g c = true) ∨ ¬(C f c = true) ∨ (C f a = true) ∨ (C g a = true) := by
    clear * - hSAT34 hSAT60
    tauto
  have hSAT62 : ¬(C g c = true) ∨ (C f a = true) ∨ (C g a = true) := by
    clear * - hSAT59 hSAT61
    tauto
  have hSAT63 : ¬(C f a = true) ∨ (C f c = true) ∨ (C c a = true) := by
    clear * - p17
    generalize C f c = v0 at p17 ⊢
    generalize C c a = v1 at p17 ⊢
    generalize C f a = v2 at p17 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT64 : ¬(C c a = true) ∨ ¬(C g c = true) ∨ (C g a = true) := by
    clear * - p20
    generalize C g c = v0 at p20 ⊢
    generalize C c a = v1 at p20 ⊢
    generalize C g a = v2 at p20 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT65 : ¬(C g c = true) ∨ ¬(C f a = true) ∨ (C f c = true) ∨ (C g a = true) := by
    clear * - hSAT63 hSAT64
    tauto
  have hSAT66 : (C f g = true) ∨ (C f e = true) ∨ (C g e = true) := by
    clear * - p12
    generalize C f g = v0 at p12 ⊢
    generalize C g e = v1 at p12 ⊢
    generalize C f e = v2 at p12 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT67 : ¬(C g c = true) ∨ ¬(C f c = true) ∨ (C f e = true) ∨ (C g e = true) := by
    clear * - hSAT66 hSAT60
    tauto
  have hSAT68 : (C b d = true) ∨ (C b a = true) ∨ (C d a = true) := by
    clear * - p1
    generalize C b d = v0 at p1 ⊢
    generalize C d a = v1 at p1 ⊢
    generalize C b a = v2 at p1 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT69 : ¬(C b d = true) ∨ (C d c = true) := by
    clear * - p0
    generalize C b d = v0 at p0 ⊢
    generalize C d c = v1 at p0 ⊢
    cases v0 <;> cases v1 <;> simp_all
  have hSAT70 : (C b a = true) ∨ (C d c = true) ∨ (C d a = true) := by
    clear * - hSAT68 hSAT69
    tauto
  have hSAT71 : ¬(C f a = true) ∨ ¬(C f c = true) ∨ (C d c = true) ∨ (C d a = true) := by
    clear * - hSAT70 hSAT46
    tauto
  have hSAT72 : ¬(C f e = true) ∨ (C d f = true) := by
    clear * - p6
    generalize C d f = v0 at p6 ⊢
    generalize C f e = v1 at p6 ⊢
    cases v0 <;> cases v1 <;> simp_all
  have hSAT73 : ¬(C f c = true) ∨ ¬(C d c = true) ∨ ¬(C d f = true) := by
    clear * - p7
    generalize C d f = v0 at p7 ⊢
    generalize C f c = v1 at p7 ⊢
    generalize C d c = v2 at p7 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT74 : ¬(C f c = true) ∨ ¬(C f e = true) ∨ ¬(C d c = true) := by
    clear * - hSAT72 hSAT73
    tauto
  have hSAT75 : ¬(C f a = true) ∨ ¬(C f c = true) ∨ ¬(C f e = true) ∨ (C d a = true) := by
    clear * - hSAT71 hSAT74
    tauto
  have hSAT76 : ¬(C g c = true) ∨ ¬(C f a = true) ∨ ¬(C f c = true) ∨ (C d a = true) ∨ (C g e = true) := by
    clear * - hSAT67 hSAT75
    tauto
  have hSAT77 : ¬(C f a = true) ∨ ¬(C d a = true) ∨ ¬(C d f = true) := by
    clear * - p8
    generalize C d f = v0 at p8 ⊢
    generalize C f a = v1 at p8 ⊢
    generalize C d a = v2 at p8 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT78 : ¬(C f a = true) ∨ ¬(C f e = true) ∨ ¬(C d a = true) := by
    clear * - hSAT72 hSAT77
    tauto
  have hSAT79 : ¬(C g c = true) ∨ ¬(C f a = true) ∨ ¬(C f c = true) ∨ ¬(C d a = true) ∨ (C g e = true) := by
    clear * - hSAT67 hSAT78
    tauto
  have hSAT80 : ¬(C g c = true) ∨ ¬(C f a = true) ∨ ¬(C f c = true) ∨ (C g e = true) := by
    clear * - hSAT76 hSAT79
    tauto
  have hSAT81 : ¬(C g e = true) ∨ ¬(C f a = true) ∨ ¬(C f c = true) ∨ (C d a = true) ∨ (C g a = true) := by
    clear * - hSAT41 hSAT75
    tauto
  have hSAT82 : ¬(C g e = true) ∨ ¬(C f a = true) ∨ ¬(C d a = true) ∨ (C g a = true) := by
    clear * - hSAT41 hSAT78
    tauto
  have hSAT83 : ¬(C g e = true) ∨ ¬(C f a = true) ∨ ¬(C f c = true) ∨ (C g a = true) := by
    clear * - hSAT81 hSAT82
    tauto
  have hSAT84 : ¬(C g c = true) ∨ ¬(C f a = true) ∨ ¬(C f c = true) ∨ (C g a = true) := by
    clear * - hSAT80 hSAT83
    tauto
  have hSAT85 : ¬(C g c = true) ∨ ¬(C f a = true) ∨ (C g a = true) := by
    clear * - hSAT65 hSAT84
    tauto
  have hSAT86 : ¬(C g c = true) ∨ (C g a = true) := by
    clear * - hSAT62 hSAT85
    tauto
  have hSAT87 : (C g a = true) := by
    clear * - hSAT49 hSAT86
    tauto
  have hSAT88 : ¬(C g a = true) ∨ (C g e = true) ∨ (C e a = true) := by
    clear * - p19
    generalize C g e = v0 at p19 ⊢
    generalize C e a = v1 at p19 ⊢
    generalize C g a = v2 at p19 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT89 : ¬(C e a = true) ∨ ¬(C f e = true) ∨ (C f a = true) := by
    clear * - p16
    generalize C f e = v0 at p16 ⊢
    generalize C e a = v1 at p16 ⊢
    generalize C f a = v2 at p16 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT90 : ¬(C g a = true) ∨ ¬(C f e = true) ∨ (C f a = true) ∨ (C g e = true) := by
    clear * - hSAT88 hSAT89
    tauto
  have hSAT91 : ¬(C g a = true) ∨ (C d a = true) ∨ (C f a = true) ∨ (C g e = true) := by
    clear * - hSAT16 hSAT90
    tauto
  have hSAT92 : ¬(C g a = true) ∨ ¬(C d a = true) ∨ (C f c = true) ∨ (C f a = true) ∨ (C g e = true) := by
    clear * - hSAT27 hSAT90
    tauto
  have hSAT93 : ¬(C g a = true) ∨ (C f c = true) ∨ (C f a = true) ∨ (C g e = true) := by
    clear * - hSAT91 hSAT92
    tauto
  have hSAT94 : ¬(C g a = true) ∨ (C f c = true) ∨ (C f a = true) ∨ (C g c = true) := by
    clear * - hSAT93 hSAT29
    tauto
  have hSAT95 : ¬(C g a = true) ∨ (C g c = true) ∨ (C c a = true) := by
    clear * - p20
    generalize C g c = v0 at p20 ⊢
    generalize C c a = v1 at p20 ⊢
    generalize C g a = v2 at p20 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT96 : ¬(C c a = true) ∨ ¬(C f c = true) ∨ (C f a = true) := by
    clear * - p17
    generalize C f c = v0 at p17 ⊢
    generalize C c a = v1 at p17 ⊢
    generalize C f a = v2 at p17 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT97 : ¬(C g a = true) ∨ ¬(C f c = true) ∨ (C f a = true) ∨ (C g c = true) := by
    clear * - hSAT95 hSAT96
    tauto
  have hSAT98 : ¬(C g a = true) ∨ (C f a = true) ∨ (C g c = true) := by
    clear * - hSAT94 hSAT97
    tauto
  have hSAT99 : ¬(C g a = true) ∨ ¬(C f a = true) ∨ ¬(C f g = true) := by
    clear * - p14
    generalize C f g = v0 at p14 ⊢
    generalize C g a = v1 at p14 ⊢
    generalize C f a = v2 at p14 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT100 : ¬(C g a = true) ∨ ¬(C f a = true) ∨ (C f c = true) ∨ (C g c = true) := by
    clear * - hSAT17 hSAT99
    tauto
  have hSAT101 : ¬(C g a = true) ∨ ¬(C f a = true) ∨ (C f e = true) ∨ (C g e = true) := by
    clear * - hSAT66 hSAT99
    tauto
  have hSAT102 : ¬(C g a = true) ∨ ¬(C f a = true) ∨ ¬(C f c = true) ∨ (C d a = true) ∨ (C g e = true) := by
    clear * - hSAT101 hSAT75
    tauto
  have hSAT103 : ¬(C g a = true) ∨ ¬(C f a = true) ∨ ¬(C d a = true) ∨ (C g e = true) := by
    clear * - hSAT101 hSAT78
    tauto
  have hSAT104 : ¬(C g a = true) ∨ ¬(C f a = true) ∨ ¬(C f c = true) ∨ (C g e = true) := by
    clear * - hSAT102 hSAT103
    tauto
  have hSAT105 : ¬(C g e = true) ∨ ¬(C f a = true) ∨ ¬(C f c = true) ∨ (C d a = true) ∨ (C g c = true) := by
    clear * - hSAT33 hSAT75
    tauto
  have hSAT106 : ¬(C g e = true) ∨ ¬(C f a = true) ∨ ¬(C f c = true) ∨ ¬(C d a = true) ∨ (C g c = true) := by
    clear * - hSAT33 hSAT78
    tauto
  have hSAT107 : ¬(C g e = true) ∨ ¬(C f a = true) ∨ ¬(C f c = true) ∨ (C g c = true) := by
    clear * - hSAT105 hSAT106
    tauto
  have hSAT108 : ¬(C g a = true) ∨ ¬(C f a = true) ∨ ¬(C f c = true) ∨ (C g c = true) := by
    clear * - hSAT104 hSAT107
    tauto
  have hSAT109 : ¬(C g a = true) ∨ ¬(C f a = true) ∨ (C g c = true) := by
    clear * - hSAT100 hSAT108
    tauto
  have hSAT110 : ¬(C g a = true) ∨ (C g c = true) := by
    clear * - hSAT98 hSAT109
    tauto
  have hSAT111 : ¬(C g c = true) ∨ (C b g = true) := by
    clear * - p4
    generalize C b g = v0 at p4 ⊢
    generalize C g c = v1 at p4 ⊢
    cases v0 <;> cases v1 <;> simp_all
  have hSAT112 : ¬(C g a = true) ∨ ¬(C b a = true) ∨ ¬(C b g = true) := by
    clear * - p5
    generalize C b g = v0 at p5 ⊢
    generalize C g a = v1 at p5 ⊢
    generalize C b a = v2 at p5 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT113 : ¬(C g a = true) ∨ ¬(C g c = true) ∨ ¬(C b a = true) := by
    clear * - hSAT111 hSAT112
    tauto
  have hSAT114 : ¬(C g a = true) ∨ ¬(C g c = true) ∨ (C f c = true) ∨ (C f a = true) := by
    clear * - hSAT25 hSAT113
    tauto
  have hSAT115 : ¬(C g a = true) ∨ ¬(C g c = true) ∨ ¬(C f c = true) ∨ (C f a = true) ∨ (C g e = true) := by
    clear * - hSAT67 hSAT90
    tauto
  have hSAT116 : ¬(C g a = true) ∨ ¬(C g c = true) ∨ (C d c = true) ∨ (C d a = true) := by
    clear * - hSAT70 hSAT113
    tauto
  have hSAT117 : ¬(C g e = true) ∨ (C d g = true) := by
    clear * - p9
    generalize C d g = v0 at p9 ⊢
    generalize C g e = v1 at p9 ⊢
    cases v0 <;> cases v1 <;> simp_all
  have hSAT118 : ¬(C g c = true) ∨ ¬(C d c = true) ∨ ¬(C d g = true) := by
    clear * - p10
    generalize C d g = v0 at p10 ⊢
    generalize C g c = v1 at p10 ⊢
    generalize C d c = v2 at p10 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT119 : ¬(C g c = true) ∨ ¬(C g e = true) ∨ ¬(C d c = true) := by
    clear * - hSAT117 hSAT118
    tauto
  have hSAT120 : ¬(C g a = true) ∨ ¬(C g c = true) ∨ ¬(C g e = true) ∨ (C d a = true) := by
    clear * - hSAT116 hSAT119
    tauto
  have hSAT121 : ¬(C g a = true) ∨ ¬(C d a = true) ∨ ¬(C d g = true) := by
    clear * - p11
    generalize C d g = v0 at p11 ⊢
    generalize C g a = v1 at p11 ⊢
    generalize C d a = v2 at p11 ⊢
    cases v0 <;> cases v1 <;> cases v2 <;> simp_all
  have hSAT122 : ¬(C g a = true) ∨ ¬(C g e = true) ∨ ¬(C d a = true) := by
    clear * - hSAT117 hSAT121
    tauto
  have hSAT123 : ¬(C g a = true) ∨ ¬(C g c = true) ∨ ¬(C g e = true) := by
    clear * - hSAT120 hSAT122
    tauto
  have hSAT124 : ¬(C g a = true) ∨ ¬(C g c = true) ∨ ¬(C f c = true) ∨ (C f a = true) := by
    clear * - hSAT115 hSAT123
    tauto
  have hSAT125 : ¬(C g a = true) ∨ ¬(C g c = true) ∨ (C f a = true) := by
    clear * - hSAT114 hSAT124
    tauto
  have hSAT126 : ¬(C g a = true) ∨ ¬(C g c = true) ∨ ¬(C f a = true) ∨ (C f c = true) ∨ (C g e = true) := by
    clear * - hSAT101 hSAT52
    tauto
  have hSAT127 : ¬(C g a = true) ∨ ¬(C g c = true) ∨ ¬(C f a = true) ∨ (C f c = true) := by
    clear * - hSAT126 hSAT123
    tauto
  have hSAT128 : ¬(C g a = true) ∨ ¬(C g c = true) ∨ ¬(C f a = true) ∨ ¬(C f c = true) := by
    clear * - hSAT80 hSAT123
    tauto
  have hSAT129 : ¬(C g a = true) ∨ ¬(C g c = true) ∨ ¬(C f a = true) := by
    clear * - hSAT127 hSAT128
    tauto
  have hSAT130 : ¬(C g a = true) ∨ ¬(C g c = true) := by
    clear * - hSAT125 hSAT129
    tauto
  have hSAT131 : ¬(C g a = true) := by
    clear * - hSAT110 hSAT130
    tauto
  have hSAT132 : False := by
    clear * - hSAT87 hSAT131
    tauto
  exact hSAT132

inductive Tree where
  | leaf
  | branch (label : ℕ) (left right : Tree)

def Tree.leaves : Tree → ℕ
  | .leaf => 1
  | .branch _ l r => l.leaves + r.leaves

def Tree.height : Tree → ℕ
  | .leaf => 0
  | .branch _ l r => max l.height r.height + 1

def Tree.labeled : Tree → ℕ → Prop
  | .leaf, _ => True
  | .branch a l r, m => a < m ∧ l.labeled a ∧ r.labeled a

/-- The gap labels between selected leaves, listed in order. -/
inductive Profile : Tree → List ℕ → Prop
  | nil (t) : Profile t []
  | left {a l r s} : Profile l s → Profile (.branch a l r) s
  | right {a l r s} : Profile r s → Profile (.branch a l r) s
  | split {a l r s u} :
      Profile l s → Profile r u → Profile (.branch a l r) (s ++ a :: u)

def Shattered (t : Tree) (s : List ℕ) : Prop :=
  ∀ q, q.Sublist s → Profile t q

def Independent (C : ℕ → ℕ → Bool) (t : Tree) : Prop :=
  ∀ a b c, Profile t [a,b,c] → ¬edge C a b c

/-- A sequence of selected branch nodes on one path. Each Boolean says which subtree continues the path. -/
inductive Spine : Tree → List Bool → List ℕ → Prop
  | root {a l r} : Spine (.branch a l r) [] [a]
  | left {a l r w s} : Spine l w s → Spine (.branch a l r) w s
  | right {a l r w s} : Spine r w s → Spine (.branch a l r) w s
  | takeLeft {a l r w s} : Spine l w s → Spine (.branch a l r) (false :: w) (a :: s)
  | takeRight {a l r w s} : Spine r w s → Spine (.branch a l r) (true :: w) (a :: s)

def arrange : List Bool → List ℕ → List ℕ
  | b :: w, a :: s => if b then a :: arrange w s else arrange w s ++ [a]
  | _, s => s

theorem spine_props {t w s} (h : Spine t w s) :
    s.length = w.length + 1 ∧
      Shattered t (arrange w s) ∧
      ∀ m, t.labeled m → s.Pairwise (· > ·) ∧ ∀ a ∈ s, a < m := by
  induction h with
  | root =>
    refine ⟨rfl, ?_, ?_⟩
    · intro q hq
      change q.Sublist [_] at hq
      cases hq with
      | cons _ hq => cases hq; exact .nil _
      | cons_cons _ hq =>
        cases hq
        exact Profile.split (.nil _) (.nil _)
    · intro m hm
      exact ⟨by simp, by simpa using hm.1⟩
  | left h ih =>
    refine ⟨ih.1, fun q hq => .left (ih.2.1 q hq), fun m hm => ?_⟩
    exact ⟨(ih.2.2 _ hm.2.1).1, fun a ha => ((ih.2.2 _ hm.2.1).2 a ha).trans hm.1⟩
  | right h ih =>
    refine ⟨ih.1, fun q hq => .right (ih.2.1 q hq), fun m hm => ?_⟩
    exact ⟨(ih.2.2 _ hm.2.2).1, fun a ha => ((ih.2.2 _ hm.2.2).2 a ha).trans hm.1⟩
  | takeLeft h ih =>
    refine ⟨by simp [ih.1], ?_, fun m hm => ?_⟩
    · intro q hq
      simp only [arrange, Bool.false_eq_true, if_false, List.sublist_append_iff] at hq
      obtain ⟨u, v, rfl, hu, hv⟩ := hq
      cases hv with
      | cons _ h => cases h; simpa using Profile.left (ih.2.1 u hu)
      | cons_cons _ h =>
        cases h
        exact Profile.split (ih.2.1 u hu) (.nil _)
    · obtain ⟨hs, hlt⟩ := ih.2.2 _ hm.2.1
      exact ⟨List.pairwise_cons.mpr ⟨hlt, hs⟩, fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hm.1
        · exact (hlt b hb).trans hm.1⟩
  | takeRight h ih =>
    refine ⟨by simp [ih.1], ?_, fun m hm => ?_⟩
    · intro q hq
      rw [arrange, if_pos rfl] at hq
      cases hq with
      | cons _ hq => exact Profile.right (ih.2.1 _ hq)
      | cons_cons _ hq => exact Profile.split (.nil _) (ih.2.1 _ hq)
    · obtain ⟨hs, hlt⟩ := ih.2.2 _ hm.2.2
      exact ⟨List.pairwise_cons.mpr ⟨hlt, hs⟩, fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hm.1
        · exact (hlt b hb).trans hm.1⟩

/-- A perfect binary tree of the given height can be embedded by descending past extra nodes. -/
inductive Full : ℕ → Tree → Prop
  | zero (t) : Full 0 t
  | branch {k a l r} : Full k l → Full k r → Full (k+1) (.branch a l r)
  | left {k a l r} : Full k l → Full k (.branch a l r)
  | right {k a l r} : Full k r → Full k (.branch a l r)

theorem full_spine {k t} (hf : Full k t) {w : List Bool} (hw : w.length < k) :
    ∃ s, Spine t w s := by
  induction hf generalizing w with
  | zero t => omega
  | @branch k a l r hl hr il ir =>
    cases w with
    | nil => exact ⟨_, .root⟩
    | cons b w =>
      have hw' : w.length < k := by simpa using hw
      cases b
      · obtain ⟨s, hs⟩ := il hw'
        exact ⟨_, .takeLeft hs⟩
      · obtain ⟨s, hs⟩ := ir hw'
        exact ⟨_, .takeRight hs⟩
  | left hl il =>
    obtain ⟨s, hs⟩ := il hw
    exact ⟨s, .left hs⟩
  | right hr ir =>
    obtain ⟨s, hs⟩ := ir hw
    exact ⟨s, .right hs⟩


theorem Spine.subword {t w s} (h : Spine t w s) {u} (hu : u.Sublist w) :
    ∃ v, Spine t u v := by
  induction h generalizing u with
  | root =>
    cases hu
    exact ⟨_, .root⟩
  | left _ ih =>
    obtain ⟨v, hv⟩ := ih hu
    exact ⟨v, .left hv⟩
  | right _ ih =>
    obtain ⟨v, hv⟩ := ih hu
    exact ⟨v, .right hv⟩
  | takeLeft _ ih =>
    cases hu with
    | cons _ hu =>
      obtain ⟨v, hv⟩ := ih hu
      exact ⟨v, .left hv⟩
    | cons_cons _ hu =>
      obtain ⟨v, hv⟩ := ih hu
      exact ⟨_, .takeLeft hv⟩
  | takeRight _ ih =>
    cases hu with
    | cons _ hu =>
      obtain ⟨v, hv⟩ := ih hu
      exact ⟨v, .right hv⟩
    | cons_cons _ hu =>
      obtain ⟨v, hv⟩ := ih hu
      exact ⟨_, .takeRight hv⟩

theorem height_spine (t : Tree) (h : 0 < t.height) :
    ∃ w s, Spine t w s ∧ w.length + 1 = t.height := by
  induction t with
  | leaf => simp [Tree.height] at h
  | branch a l r il ir =>
    by_cases hl : 0 < l.height
    · by_cases hle : r.height ≤ l.height
      · obtain ⟨w,s,hs,hw⟩ := il hl
        exact ⟨_, _, .takeLeft hs, by simp only [List.length_cons, Tree.height, max_eq_left hle]; omega⟩
      · obtain ⟨w,s,hs,hw⟩ := ir (by omega)
        exact ⟨_, _, .takeRight hs, by simp only [List.length_cons, Tree.height, max_eq_right (by omega : l.height ≤ r.height)]; omega⟩
    · by_cases hr : 0 < r.height
      · obtain ⟨w,s,hs,hw⟩ := ir hr
        exact ⟨_, _, .takeRight hs, by simp only [List.length_cons, Tree.height, max_eq_right (by omega : l.height ≤ r.height)]; omega⟩
      · exact ⟨[], _, .root, by simp [Tree.height, show l.height = 0 by omega, show r.height = 0 by omega]⟩

theorem arrange_right (n : ℕ) (s : List ℕ) :
    arrange (List.replicate n true) s = s := by
  induction n generalizing s with
  | zero => simp [arrange]
  | succ n ih =>
    cases s <;> simp [List.replicate_succ, arrange, ih]

theorem arrange_left (n : ℕ) (s : List ℕ) (h : s.length ≤ n + 1) :
    arrange (List.replicate n false) s = s.reverse := by
  induction n generalizing s with
  | zero =>
    rcases s with _ | ⟨a, _ | ⟨b,s⟩⟩
    · rfl
    · rfl
    · simp at h
  | succ n ih =>
    cases s with
    | nil => simp [List.replicate_succ, arrange]
    | cons a s =>
      simp only [List.length_cons] at h
      simp [List.replicate_succ, arrange, ih s (by omega)]

def Rich (C : ℕ → ℕ → Bool) (M n : ℕ) : Prop :=
  ∀ S : Finset ℕ, S.card = n → (∀ x ∈ S, x < M) →
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < b ∧ b < c ∧ good C a b c

def SymmetricColor (C : ℕ → ℕ → Bool) : Prop := ∀ a b, C a b = C b a

theorem no_monotone_spine {C M n t} (hr : Rich C M (n+1)) (hc : SymmetricColor C)
    (ht : t.labeled M) (hi : Independent C t) (dir : Bool)
    {s} (hs : Spine t (List.replicate n dir) s) : False := by
  obtain ⟨hlen, hp, hbounds⟩ := spine_props hs
  obtain ⟨hdec, hbound⟩ := hbounds M ht
  have hcard : s.toFinset.card = n+1 := by simpa [List.toFinset_card_of_nodup hdec.nodup] using hlen
  obtain ⟨a, ha, b, hb, c, hc', hab, hbc, hg⟩ := hr s.toFinset hcard
    (fun _ hx => hbound _ (List.mem_toFinset.mp hx))
  have ha' := List.mem_toFinset.mp ha
  have hb' := List.mem_toFinset.mp hb
  have hc'' := List.mem_toFinset.mp hc'
  cases dir
  · rw [arrange_left n s (by simpa using hlen.le)] at hp
    have hinc : s.reverse.Pairwise (· < ·) := List.pairwise_reverse.mpr hdec
    have hsmall : [a,b,c].Pairwise (· < ·) := by simp [hab, hbc, hab.trans hbc]
    have hsub : [a,b,c].Sublist s.reverse :=
      List.sublist_of_subperm_of_pairwise
        (List.subperm_of_subset hsmall.nodup (by simpa using And.intro ha' (And.intro hb' hc'')))
        hsmall hinc
    exact hi _ _ _ (hp _ hsub) (Or.inl ⟨Or.inl ⟨hab,hbc⟩,hg⟩)
  · rw [arrange_right] at hp
    have hsmall : [c,b,a].Pairwise (· > ·) := by simp [hab, hbc, hab.trans hbc]
    have hsub : [c,b,a].Sublist s :=
      List.sublist_of_subperm_of_pairwise
        (List.subperm_of_subset hsmall.nodup (by simpa using And.intro hc'' (And.intro hb' ha')))
        hsmall hdec
    have hrev : good C c b a := by
      unfold good at hg ⊢
      rw [hc c b, hc b a, hc c a]
      exact ⟨hg.1.symm, hg.1 ▸ hg.2⟩
    exact hi _ _ _ (hp _ hsub) (Or.inl ⟨Or.inr ⟨hab,hbc⟩,hrev⟩)

theorem independent_height {C M n t} (hr : Rich C M (n+1)) (hc : SymmetricColor C)
    (ht : t.labeled M) (hi : Independent C t) : t.height ≤ 2*n := by
  by_contra! hn
  obtain ⟨w, s, hs, hw⟩ := height_spine t (by omega)
  have hcount := List.count_false_add_count_true w
  have hex : ∃ b : Bool, n ≤ w.count b := by
    by_cases hh : n ≤ w.count false
    · exact ⟨false, hh⟩
    · exact ⟨true, by omega⟩
  obtain ⟨b, hb⟩ := hex
  obtain ⟨v, hv⟩ := hs.subword (List.replicate_sublist_iff.mpr hb)
  exact no_monotone_spine hr hc ht hi b hv

theorem leaves_of_not_full (t : Tree) (k : ℕ) (hn : ¬ Full (k+1) t) :
    t.leaves ≤ (t.height+1)^k := by
  induction t generalizing k with
  | leaf => simp [Tree.leaves, Tree.height]
  | branch a l r il ir =>
    cases k with
    | zero => exact (hn (.branch (.zero _) (.zero _))).elim
    | succ k =>
      let h := max l.height r.height + 1
      have ll := il (k+1) (fun h => hn (.left h))
      have rr := ir (k+1) (fun h => hn (.right h))
      have lh : l.height+1 ≤ h := Nat.add_le_add_right (le_max_left _ _) 1
      have rh : r.height+1 ≤ h := Nat.add_le_add_right (le_max_right _ _) 1
      have step : h^(k+1) + h^k ≤ (h+1)^(k+1) := by
        have hpow : h^k ≤ (h+1)^k := Nat.pow_le_pow_left (Nat.le_succ h) k
        calc
          h^(k+1) + h^k = h^k*h + h^k := congrArg (· + h^k) (pow_succ h k)
          _ = h^k*(h+1) := (Nat.mul_succ _ _).symm
          _ ≤ (h+1)^k*(h+1) := Nat.mul_le_mul_right _ hpow
          _ = (h+1)^(k+1) := (pow_succ _ _).symm
      change l.leaves + r.leaves ≤ (h+1)^(k+1)
      by_cases hlf : Full (k+1) l
      · have hrn : ¬ Full (k+1) r := fun h => hn (.branch hlf h)
        exact (Nat.add_le_add (ll.trans (Nat.pow_le_pow_left lh (k+1)))
          ((ir k hrn).trans (Nat.pow_le_pow_left rh k))).trans step
      · exact ((Nat.add_le_add ((il k hlf).trans (Nat.pow_le_pow_left lh k))
          (rr.trans (Nat.pow_le_pow_left rh (k+1)))).trans_eq (Nat.add_comm _ _)).trans step

theorem no_alternating_right {C M t s} (ht : t.labeled M) (hi : Independent C t)
    (hs : Spine t [true,false,true,false,true,false] s) : False := by
  obtain ⟨hlen, hp, hl⟩ := spine_props hs
  have hlen' : s.length = 7 := hlen
  clear hlen hs
  obtain ⟨a,b,c,d,e,f,g,rfl⟩ : ∃ a b c d e f g, s = [a,b,c,d,e,f,g] := by
    cases s with | nil => simp at hlen' | cons a s =>
    cases s with | nil => simp at hlen' | cons b s =>
    cases s with | nil => simp at hlen' | cons c s =>
    cases s with | nil => simp at hlen' | cons d s =>
    cases s with | nil => simp at hlen' | cons e s =>
    cases s with | nil => simp at hlen' | cons f s =>
    cases s with | nil => simp at hlen' | cons g s =>
    cases s with
    | nil => exact ⟨a,b,c,d,e,f,g,rfl⟩
    | cons => simp at hlen'
  have hdec := (hl M ht).1
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at hdec
  change Shattered t [a,c,e,g,f,d,b] at hp
  apply alternating_right C a b c d e f g <;> try tauto
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))

theorem no_alternating_left {C M t s} (ht : t.labeled M) (hi : Independent C t)
    (hs : Spine t [false,true,false,true,false,true] s) : False := by
  obtain ⟨hlen, hp, hl⟩ := spine_props hs
  have hlen' : s.length = 7 := hlen
  clear hlen hs
  obtain ⟨a,b,c,d,e,f,g,rfl⟩ : ∃ a b c d e f g, s = [a,b,c,d,e,f,g] := by
    cases s with | nil => simp at hlen' | cons a s =>
    cases s with | nil => simp at hlen' | cons b s =>
    cases s with | nil => simp at hlen' | cons c s =>
    cases s with | nil => simp at hlen' | cons d s =>
    cases s with | nil => simp at hlen' | cons e s =>
    cases s with | nil => simp at hlen' | cons f s =>
    cases s with | nil => simp at hlen' | cons g s =>
    cases s with
    | nil => exact ⟨a,b,c,d,e,f,g,rfl⟩
    | cons => simp at hlen'
  have hdec := (hl M ht).1
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at hdec
  change Shattered t [b,d,f,g,e,c,a] at hp
  apply alternating_left C a b c d e f g <;> try tauto
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))
  · exact hi _ _ _ (hp _ (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _))

/-- A subtree with six levels of branching supplies five prescribed directions.
The branch above it completes one of the two forbidden alternating paths. -/
theorem independent_leaves {C M n t} (hr : Rich C M (n+1)) (hc : SymmetricColor C)
    (ht : t.labeled M) (hi : Independent C t) : t.leaves ≤ 2*(2*n+1)^5 := by
  cases t with
  | leaf =>
    have hp : 0 < (2*n+1)^5 := by positivity
    simp only [Tree.leaves]
    omega
  | branch a l r =>
    have hl : ¬ Full 6 l := by
      intro h
      obtain ⟨s, hs⟩ := full_spine h (w := [true,false,true,false,true]) (by decide)
      exact no_alternating_left ht hi (.takeLeft hs)
    have hr' : ¬ Full 6 r := by
      intro h
      obtain ⟨s, hs⟩ := full_spine h (w := [false,true,false,true,false]) (by decide)
      exact no_alternating_right ht hi (.takeRight hs)
    have hh := independent_height hr hc ht hi
    have hlh : l.height+1 ≤ 2*n+1 := by
      simp only [Tree.height] at hh
      have := le_max_left l.height r.height
      omega
    have hrh : r.height+1 ≤ 2*n+1 := by
      simp only [Tree.height] at hh
      have := le_max_right l.height r.height
      omega
    rw [Tree.leaves, two_mul]
    exact Nat.add_le_add ((leaves_of_not_full l 5 hl).trans (Nat.pow_le_pow_left hlh 5))
      ((leaves_of_not_full r 5 hr').trans (Nat.pow_le_pow_left hrh 5))

open scoped Classical

def pairKey {M : ℕ} (a b : Fin M) : Fin M × Fin M := (min a b, max a b)

def prefers {M : ℕ} (C : Fin M × Fin M → Bool) (a b : Fin M) : Prop :=
  a ≠ b ∧ C (pairKey a b) = decide (a < b)

theorem prefers_total {M} (C : Fin M × Fin M → Bool) {a b : Fin M} (h : a ≠ b) :
    prefers C a b ↔ ¬ prefers C b a := by
  have hk : pairKey a b = pairKey b a := by simp [pairKey, min_comm, max_comm]
  rcases lt_or_gt_of_ne h with hab | hba
  · cases hc : C (pairKey a b) <;>
      simp [prefers, h, Ne.symm h, hab, hab.not_gt, ← hk, hc]
  · cases hc : C (pairKey a b) <;>
      simp [prefers, h, Ne.symm h, hba, hba.not_gt, ← hk, hc]

theorem prefers_trans {M} {C : Fin M × Fin M → Bool} {a b c : Fin M}
    (hab : prefers C a b) (hbc : prefers C b c)
    (hn : ∀ x y z, x ∈ ({a,b,c} : Finset _) → y ∈ ({a,b,c} : Finset _) →
      z ∈ ({a,b,c} : Finset _) → x < y → y < z →
      ¬ good (fun i j : ℕ => if hi : i < M then if hj : j < M then
        C (pairKey ⟨i,hi⟩ ⟨j,hj⟩) else false else false) x.val y.val z.val) :
    prefers C a c := by
  have hn' (x y z : Fin M) (hx : x ∈ ({a,b,c} : Finset _))
      (hy : y ∈ ({a,b,c} : Finset _)) (hz : z ∈ ({a,b,c} : Finset _))
      (hxy : x < y) (hyz : y < z) :
      ¬ (C (pairKey x y) = C (pairKey y z) ∧ C (pairKey x y) ≠ C (pairKey x z)) := by
    simpa [good, x.isLt, y.isLt, z.isLt] using hn x y z hx hy hz hxy hyz
  have hac : a ≠ c := by
    rintro rfl
    exact (prefers_total C hab.1).mp hab hbc
  by_contra h
  have hca := (prefers_total C hac.symm).mpr h
  have symmKey (x y : Fin M) : pairKey x y = pairKey y x := by
    simp [pairKey, min_comm, max_comm]
  have forward {x y : Fin M} (hh : prefers C x y) (hlt : x<y) :
      C (pairKey x y) = true := by simpa [hlt] using hh.2
  have backward {x y : Fin M} (hh : prefers C y x) (hlt : x<y) :
      C (pairKey x y) = false := by simpa [symmKey y x, hlt.not_gt] using hh.2
  rcases lt_or_gt_of_ne hab.1 with h₁ | h₁
  all_goals rcases lt_or_gt_of_ne hbc.1 with h₂ | h₂
  all_goals rcases lt_or_gt_of_ne hac with h₃ | h₃
  · exact hn' a b c (by simp) (by simp) (by simp) h₁ h₂ (by
      rw [forward hab h₁, forward hbc h₂, backward hca h₃]
      decide)
  · exact (h₁.trans h₂).not_gt h₃
  · exact hn' a c b (by simp) (by simp) (by simp) h₃ h₂ (by
      rw [backward hca h₃, backward hbc h₂, forward hab h₁]
      decide)
  · exact hn' c a b (by simp) (by simp) (by simp) h₃ h₁ (by
      rw [forward hca h₃, forward hab h₁, backward hbc h₂]
      decide)
  · exact hn' b a c (by simp) (by simp) (by simp) h₁ h₃ (by
      rw [backward hab h₁, backward hca h₃, forward hbc h₂]
      decide)
  · exact hn' b c a (by simp) (by simp) (by simp) h₂ h₃ (by
      rw [forward hbc h₂, forward hca h₃, backward hab h₁]
      decide)
  · exact (h₂.trans h₁).not_gt h₃
  · exact hn' c b a (by simp) (by simp) (by simp) h₂ h₁ (by
      rw [backward hbc h₂, backward hab h₁, forward hca h₃]
      decide)

def extendColor {M : ℕ} (C : Fin M × Fin M → Bool) (i j : ℕ) : Bool :=
  if hi : i < M then if hj : j < M then C (pairKey ⟨i,hi⟩ ⟨j,hj⟩) else false else false

def Bad {M n : ℕ} (f : Fin n ↪ Fin M) :=
  { C : Fin M × Fin M → Bool // ∀ i j k, f i < f j → f j < f k →
      ¬ good (extendColor C) (f i).val (f j).val (f k).val }

theorem rank_strict {M n} {f : Fin n ↪ Fin M} (C : Bad f) {i j : Fin n}
    (hij : prefers C.val (f i) (f j)) :
    (Finset.univ.filter (fun x => prefers C.val (f x) (f i))).card <
    (Finset.univ.filter (fun x => prefers C.val (f x) (f j))).card := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    apply prefers_trans hx hij
    intro a b c ha hb hc hab hbc
    have ex (z : Fin M) (hz : z ∈ ({f x,f i,f j} : Finset _)) : ∃ y, f y = z := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨x,rfl⟩
      · exact ⟨i,rfl⟩
      · exact ⟨j,rfl⟩
    obtain ⟨p,rfl⟩ := ex a ha
    obtain ⟨q,rfl⟩ := ex b hb
    obtain ⟨r,rfl⟩ := ex c hc
    exact C.property p q r hab hbc
  · intro he
    have hmem : i ∈ Finset.univ.filter (fun x => prefers C.val (f x) (f j)) := by simp [hij]
    rw [← he] at hmem
    simpa [prefers] using hmem

noncomputable def rankCode {M n} {f : Fin n ↪ Fin M} (C : Bad f) (i : Fin n) : Fin (n+1) :=
  ⟨(Finset.univ.filter (fun x => prefers C.val (f x) (f i))).card,
    Nat.lt_succ_of_le (by simpa using
      (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun x => prefers C.val (f x) (f i))))⟩

theorem rank_iff {M n} {f : Fin n ↪ Fin M} (C : Bad f) {i j : Fin n}
    (hij : i ≠ j) : prefers C.val (f i) (f j) ↔ rankCode C i < rankCode C j := by
  refine ⟨rank_strict C, fun h => ?_⟩
  by_contra hn
  have hne : f j ≠ f i := fun h => hij (f.injective h.symm)
  have h' := rank_strict C (i := j) (j := i) ((prefers_total C.val hne).mpr hn)
  exact (not_lt_of_ge (le_of_lt h)) h'

def cross {M m} (f : Fin (2*m) ↪ Fin M) (p : Fin m × Fin m) : Fin M × Fin M :=
  pairKey (f ⟨p.1.val, by omega⟩) (f ⟨m+p.2.val, by omega⟩)

theorem cross_injective {M m} (f : Fin (2*m) ↪ Fin M) : Function.Injective (cross f) := by
  intro p q h
  rcases p with ⟨p₁,p₂⟩
  rcases q with ⟨q₁,q₂⟩
  let a (i : Fin m) : Fin (2*m) := ⟨i.val, by omega⟩
  let b (i : Fin m) : Fin (2*m) := ⟨m+i.val, by omega⟩
  change pairKey (f (a p₁)) (f (b p₂)) = pairKey (f (a q₁)) (f (b q₂)) at h
  have ab (i j) : a i ≠ b j := fun hh => by
    have hv := congrArg Fin.val hh
    dsimp [a,b] at hv
    omega
  have ai : Function.Injective a := fun _ _ hh => Fin.ext (congrArg (fun v : Fin (2*m) => v.val) hh)
  have bi : Function.Injective b := fun _ _ hh => Fin.ext (by
    have hv := congrArg Fin.val hh
    dsimp [b] at hv
    omega)
  by_cases hp : f (a p₁) ≤ f (b p₂) <;> by_cases hq : f (a q₁) ≤ f (b q₂)
  · simp [pairKey, min_eq_left hp, max_eq_right hp, min_eq_left hq, max_eq_right hq] at h
    exact Prod.ext (ai h.1) (bi h.2)
  · simp [pairKey, min_eq_left hp, max_eq_right hp, min_eq_right (le_of_not_ge hq), max_eq_left (le_of_not_ge hq)] at h
    exact (ab _ _ h.1).elim
  · simp [pairKey, min_eq_right (le_of_not_ge hp), max_eq_left (le_of_not_ge hp), min_eq_left hq, max_eq_right hq] at h
    exact (ab _ _ h.1.symm).elim
  · simp [pairKey, min_eq_right (le_of_not_ge hp), max_eq_left (le_of_not_ge hp),
      min_eq_right (le_of_not_ge hq), max_eq_left (le_of_not_ge hq)] at h
    exact Prod.ext (ai h.2) (bi h.1)

/-- A coloring without a good triple on the specified vertices gives a transitive tournament.
The vertex ranks recover its colors on the cross pairs between the two halves. -/
noncomputable def badCode {M m} (f : Fin (2*m) ↪ Fin M) (C : Bad f) :
    (Fin (2*m) → Fin (2*m+1)) × ({p : Fin M × Fin M // p ∉ Set.range (cross f)} → Bool) :=
  (rankCode C, fun p => C.val p)

theorem badCode_injective {M m} (f : Fin (2*m) ↪ Fin M) :
    Function.Injective (badCode f) := by
  intro C D h
  have hR := congrArg Prod.fst h
  have hO := congrArg Prod.snd h
  apply Subtype.ext
  funext p
  by_cases hp : p ∈ Set.range (cross f)
  · obtain ⟨⟨i,j⟩,rfl⟩ := hp
    let a : Fin (2*m) := ⟨i.val, by omega⟩
    let b : Fin (2*m) := ⟨m+j.val, by omega⟩
    have hab : a ≠ b := fun hh => by
      have hv := congrArg Fin.val hh
      dsimp [a,b] at hv
      omega
    have hRank : rankCode C = rankCode D := hR
    have he : prefers C.val (f a) (f b) ↔ prefers D.val (f a) (f b) := by
      rw [rank_iff C hab, rank_iff D hab, hRank]
    change C.val (pairKey (f a) (f b)) = D.val (pairKey (f a) (f b))
    have hn : f a ≠ f b := fun hh => hab (f.injective hh)
    simp only [prefers, ne_eq, hn, true_and] at he
    generalize C.val (pairKey (f a) (f b)) = x at he ⊢
    generalize D.val (pairKey (f a) (f b)) = y at he ⊢
    generalize decide (f a < f b) = z at he
    cases x <;> cases y <;> cases z <;> simp_all
  · exact congrFun hO ⟨p,hp⟩

theorem bad_card {M m} (f : Fin (2*m) ↪ Fin M) :
    Nat.card (Bad f) ≤ (2*m+1)^(2*m) * 2^(M*M-m*m) := by
  classical
  let P := {p : Fin M × Fin M // p ∉ Set.range (cross f)}
  have hp : Fintype.card P = M*M-m*m := by
    change Fintype.card {p : Fin M × Fin M // ¬ p ∈ Set.range (cross f)} = _
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin,
      Set.card_range_of_injective (cross_injective f), Fintype.card_prod, Fintype.card_fin]
  letI : Fintype (Bad f) := by unfold Bad; infer_instance
  rw [Nat.card_eq_fintype_card]
  have h := Fintype.card_le_of_injective (badCode f) (badCode_injective f)
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_fin, hp] at h
  exact h

/-- Count colorings with a bad set of vertices by encoding their ranks and their remaining pair colors. -/
theorem rich_exists (k : ℕ) : ∃ C, SymmetricColor C ∧ Rich C (2^k) (64*(k+1)) := by
  classical
  let M := 2^k
  let m := 32*(k+1)
  let I := Fin (2*m) ↪ Fin M
  have hgood : ∃ C : Fin M × Fin M → Bool, ∀ f : I, ¬ ∀ i j l, f i < f j →
      f j < f l → ¬ good (extendColor C) (f i).val (f j).val (f l).val := by
    by_contra! h
    letI : (f : I) → Fintype (Bad f) := fun f => by unfold Bad; infer_instance
    have hs : Function.Surjective (fun p : Σ f : I, Bad f => p.2.val) := by
      intro C
      obtain ⟨f,hf⟩ := h C
      exact ⟨⟨f,⟨C,hf⟩⟩,rfl⟩
    have hI : Fintype.card I ≤ M^(2*m) := by
      simpa [Fintype.card_fun] using
        Fintype.card_le_of_injective (fun f : I => (f : Fin (2*m) → Fin M))
          (fun _ _ h => Function.Embedding.ext (congrFun h))
    have hcross : m*m ≤ M*M := by
      obtain ⟨f,_⟩ := h (fun _ => false)
      simpa [Fintype.card_prod] using
        Fintype.card_le_of_injective (cross f) (cross_injective f)
    have hbAux (j : ℕ) : 64*(j+1)+1 ≤ 2^(8*(j+1)) := by
      induction j with
      | zero => decide
      | succ j ih =>
        have he : 8*(j+1+1) = 8*(j+1)+8 := by omega
        rw [he, pow_add]
        have hmul := Nat.mul_le_mul_right 256 ih
        change 64*(j+1+1)+1 ≤ 2^(8*(j+1))*256
        omega
    have hb : 2*m+1 ≤ 2^(8*(k+1)) := by simpa only [m, ← Nat.mul_assoc] using hbAux k
    let B := (2*m+1)^(2*m) * 2^(M*M-m*m)
    have hcard := Fintype.card_le_of_surjective _ hs
    rw [Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool, Fintype.card_prod,
      Fintype.card_fin] at hcard
    have hsumb : (∑ f : I, Fintype.card (Bad f)) ≤ Fintype.card I * B := by
      have hh (f : I) : Fintype.card (Bad f) ≤ B := by
        rw [← Nat.card_eq_fintype_card]
        exact bad_card f
      simpa using Finset.sum_le_sum (fun f (_ : f ∈ Finset.univ) => hh f)
    have hest : M^(2*m) * B < 2^(M*M) := by
      calc
        M^(2*m) * B ≤ M^(2*m) * ((2^(8*(k+1)))^(2*m) * 2^(M*M-m*m)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb (2*m)))
        _ = 2^(k*(2*m)+8*(k+1)*(2*m)+(M*M-m*m)) := by
          simp only [M, ← pow_mul, ← pow_add, Nat.add_assoc]
        _ < 2^(M*M) := by
          apply Nat.pow_lt_pow_right (by decide)
          have hm : k*(2*m)+8*(k+1)*(2*m) < m*m := by
            dsimp [m]
            nlinarith
          omega
    exact (not_lt_of_ge (hcard.trans (hsumb.trans (Nat.mul_le_mul_right B hI)))) hest
  obtain ⟨C,hC⟩ := hgood
  refine ⟨extendColor C, ?_, ?_⟩
  · intro a b
    by_cases ha : a < M <;> by_cases hb : b < M <;>
      simp [extendColor, ha, hb, pairKey, min_comm, max_comm]
  · intro S hS hbound
    have hsize : S.card = 2*m := by dsimp [m]; omega
    let e := S.orderEmbOfFin hsize
    let f : I := ⟨fun i => ⟨e i, hbound _ (S.orderEmbOfFin_mem hsize i)⟩,
      fun _ _ h => e.injective (congrArg Fin.val h)⟩
    have hh := hC f
    push Not at hh
    obtain ⟨i,j,l,hij,hjl,hg⟩ := hh
    exact ⟨e i, S.orderEmbOfFin_mem hsize i, e j, S.orderEmbOfFin_mem hsize j,
      e l, S.orderEmbOfFin_mem hsize l, hij, hjl, hg⟩

def delta : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | m+1, o, a, b =>
    if a < o+2^m then
      if b < o+2^m then delta m o a b else m
    else delta m (o+2^m) a b

theorem delta_lt {m o a b : ℕ} (ha : o ≤ a) (hab : a < b) (hb : b < o+2^m) :
    delta m o a b < m := by
  induction m generalizing o a b with
  | zero => simp at hb; omega
  | succ m ih =>
    simp only [pow_succ] at hb
    by_cases h₁ : a < o+2^m <;> by_cases h₂ : b < o+2^m
    · simpa [delta, h₁, h₂] using (ih ha hab h₂).step
    · simp [delta, h₁, h₂]
    · omega
    · rw [delta, if_neg h₁]
      exact (ih (by omega) hab (by omega)).step

theorem delta_three {m o a b c : ℕ} (ha : o ≤ a) (hab : a<b) (hbc : b<c)
    (hc : c < o+2^m) :
    delta m o a b ≠ delta m o b c ∧
      delta m o a c = max (delta m o a b) (delta m o b c) := by
  induction m generalizing o a b c with
  | zero => simp at hc; omega
  | succ m ih =>
    simp only [pow_succ] at hc
    by_cases h₁ : a < o+2^m
    · by_cases h₂ : b < o+2^m
      · by_cases h₃ : c < o+2^m
        · simpa [delta, h₁, h₂, h₃] using ih ha hab hbc h₃
        · have hp := delta_lt ha hab h₂
          simpa [delta, h₁, h₂, h₃, max_eq_right hp.le] using hp.ne
      · have h₃ : ¬ c < o + 2^m := by omega
        have hp : delta m (o+2^m) b c < m := delta_lt (by omega) hbc (by omega)
        simpa [delta, h₁, h₂, h₃, max_eq_left hp.le] using hp.ne.symm
    · have h₂ : ¬ b < o+2^m := by omega
      simpa [delta, h₁, h₂] using ih (o := o+2^m) (by omega) hab hbc (by omega)

inductive Gaps (D : ℕ → ℕ → ℕ) (S : Finset ℕ) : ℕ → ℕ → List ℕ → Prop
  | one {a} : a ∈ S → Gaps D S a a []
  | cons {a b c w} : a ∈ S → a < b → Gaps D S b c w → Gaps D S a c (D a b :: w)

theorem Gaps.ends {D S a b w} (h : Gaps D S a b w) : a ∈ S ∧ b ∈ S := by
  induction h with
  | one h => exact ⟨h,h⟩
  | cons h _ _ ih => exact ⟨h,ih.2⟩

theorem Gaps.transfer {D E S T a b w} (h : Gaps D S a b w) (hs : S ⊆ T)
    (he : ∀ {x y}, x ∈ S → y ∈ S → D x y = E x y) : Gaps E T a b w := by
  induction h with
  | one ha => exact .one (hs ha)
  | cons ha hab hg ih =>
    rw [he ha hg.ends.1]
    exact .cons (hs ha) hab ih

theorem Gaps.join {D S a b c d w u} (hl : Gaps D S a b w) (hr : Gaps D S c d u)
    (hbc : b < c) : Gaps D S a d (w ++ D b c :: u) := by
  induction hl with
  | one ha => exact .cons ha hbc hr
  | cons ha hab _ ih => exact .cons ha hab (ih hbc)

theorem Gaps.quad {D S a d x y z} (h : Gaps D S a d [x,y,z]) :
    ∃ b c, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧ a<b ∧ b<c ∧ c<d ∧
      x = D a b ∧ y = D b c ∧ z = D c d := by
  cases h with | cons ha hab h =>
  cases h with | cons hb hbc h =>
  cases h with | cons hc hcd h =>
  cases h with | one hd =>
  exact ⟨_,_,ha,hb,hc,hd,hab,hbc,hcd,rfl,rfl,rfl⟩

def Realizes (D : ℕ → ℕ → ℕ) (S : Finset ℕ) (t : Tree) : Prop :=
  ∀ w, Profile t w → ∃ a b, Gaps D S a b w

/-- Recursively split the vertex set at the most significant bit and contract single-child branches. -/
theorem tree_exists (m o : ℕ) (S : Finset ℕ) (hs : S.Nonempty)
    (hb : ∀ a ∈ S, o ≤ a ∧ a < o+2^m) :
    ∃ t : Tree, t.leaves = S.card ∧ t.labeled m ∧ Realizes (delta m o) S t := by
  induction m generalizing o S with
  | zero =>
    obtain ⟨a,ha⟩ := hs
    have hle : S.card ≤ 1 := Finset.card_le_one_iff.mpr fun hx hy => by
      have h₁ := hb _ hx
      have h₂ := hb _ hy
      simp at h₁ h₂
      omega
    exact ⟨.leaf, by have := Finset.card_pos.mpr ⟨a,ha⟩; exact Nat.le_antisymm this hle,
      trivial, fun w hw => by cases hw; exact ⟨a,a,.one ha⟩⟩
  | succ m ih =>
    let p := o+2^m
    let L := S.filter (· < p)
    let R := S.filter (¬ · < p)
    have hL {a} (ha : a ∈ L) : a ∈ S ∧ a < p := Finset.mem_filter.mp ha
    have hR {a} (ha : a ∈ R) : a ∈ S ∧ ¬ a < p := Finset.mem_filter.mp ha
    have hB (a) (ha : a ∈ S) : a < p+2^m := by
      have hh := (hb a ha).2
      rw [pow_succ] at hh
      dsimp [p]
      omega
    have hcard : L.card + R.card = S.card := Finset.card_filter_add_card_filter_not _
    have getL (hne : L.Nonempty) :
        ∃ t, t.leaves = L.card ∧ t.labeled m ∧ Realizes (delta (m+1) o) L t := by
      obtain ⟨t, hcard, hlabel, hreal⟩ := ih o L hne
        (fun a ha => ⟨(hb a (hL ha).1).1,(hL ha).2⟩)
      refine ⟨t,hcard,hlabel,fun w hw => ?_⟩
      obtain ⟨a,b,hg⟩ := hreal w hw
      exact ⟨a,b,hg.transfer (fun _ h => h) (fun hx hy => by
        simp [delta,(hL hx).2,(hL hy).2,p])⟩
    have getR (hne : R.Nonempty) :
        ∃ t, t.leaves = R.card ∧ t.labeled m ∧ Realizes (delta (m+1) o) R t := by
      obtain ⟨t, hcard, hlabel, hreal⟩ := ih p R hne
        (fun a ha => ⟨Nat.le_of_not_gt (hR ha).2,hB a (hR ha).1⟩)
      refine ⟨t,hcard,hlabel,fun w hw => ?_⟩
      obtain ⟨a,b,hg⟩ := hreal w hw
      exact ⟨a,b,hg.transfer (fun _ h => h) (fun hx _ => by
        simp [delta,(hR hx).2,p])⟩
    have hlower (t : Tree) (h : t.labeled m) : t.labeled (m+1) := by
      cases t with
      | leaf => trivial
      | branch _ _ _ => exact ⟨h.1.step,h.2⟩
    by_cases hln : L.Nonempty <;> by_cases hrn : R.Nonempty
    · obtain ⟨l,lh,ll,lr⟩ := getL hln
      obtain ⟨r,rh,rl,rr⟩ := getR hrn
      refine ⟨.branch m l r, by simpa [Tree.leaves, lh, rh] using hcard,
        ⟨Nat.lt_succ_self _,ll,rl⟩,fun w hw => ?_⟩
      cases hw with
      | nil =>
        obtain ⟨a,ha⟩ := hs
        exact ⟨a,a,.one ha⟩
      | left hh =>
        obtain ⟨a,b,hg⟩ := lr _ hh
        exact ⟨a,b,hg.transfer (fun _ h => (hL h).1) (fun _ _ => rfl)⟩
      | right hh =>
        obtain ⟨a,b,hg⟩ := rr _ hh
        exact ⟨a,b,hg.transfer (fun _ h => (hR h).1) (fun _ _ => rfl)⟩
      | split hl hr =>
        obtain ⟨a,b,hg⟩ := lr _ hl
        obtain ⟨c,d,hj⟩ := rr _ hr
        have hx := (hL hg.ends.2).2
        have hy := (hR hj.ends.1).2
        have he : delta (m+1) o b c = m := by simp [delta,hx,hy,p]
        refine ⟨a,d,?_⟩
        simpa only [he] using (hg.transfer (fun _ h => (hL h).1) (fun _ _ => rfl)).join
          (hj.transfer (fun _ h => (hR h).1) (fun _ _ => rfl)) (by omega)
    · obtain ⟨t,ht,hl,hr⟩ := getL hln
      have hz : R.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hrn)
      refine ⟨t,by omega,hlower t hl,fun w hw => ?_⟩
      obtain ⟨a,b,hg⟩ := hr w hw
      exact ⟨a,b,hg.transfer (fun _ h => (hL h).1) (fun _ _ => rfl)⟩
    · obtain ⟨t,ht,hl,hr⟩ := getR hrn
      have hz : L.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hln)
      refine ⟨t,by omega,hlower t hl,fun w hw => ?_⟩
      obtain ⟨a,b,hg⟩ := hr w hw
      exact ⟨a,b,hg.transfer (fun _ h => (hR h).1) (fun _ _ => rfl)⟩
    · have hz₁ : L.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hln)
      have hz₂ : R.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hrn)
      have hh := Finset.card_pos.mpr hs
      omega

def Found {α} (C : Finset α → Bool) (k : ℕ) (s : Finset α) (n : ℕ) (b : Bool) : Prop :=
  ∃ t ⊆ s, t.card = n ∧ ∀ e ⊆ t, e.card = k → C e = b

theorem found_mono {α C k} {s t : Finset α} {n b} (h : Found C k s n b)
    (hs : s ⊆ t) : Found C k t n b := by
  obtain ⟨u,hu,hn,hc⟩ := h
  exact ⟨u,hu.trans hs,hn,hc⟩

theorem found_insert {α} [DecidableEq α] {C : Finset α → Bool} {k n b}
    {x : α} {u s : Finset α} (hxs : x ∈ s) (hxu : x ∉ u) (hus : u ⊆ s)
    (hbase : Found C (k+1) u n b)
    (hstep : ∀ e ⊆ u, e.card = k → C (insert x e) = b) : Found C (k+1) s (n+1) b := by
  obtain ⟨t,htu,hn,ht⟩ := hbase
  refine ⟨insert x t, Finset.insert_subset hxs (htu.trans hus),
    by rw [Finset.card_insert_of_notMem (fun h => hxu (htu h)), hn], ?_⟩
  intro e he hc
  by_cases hx : x ∈ e
  · have hh : e.erase x ⊆ u := by
      intro y hy
      have hne := Finset.ne_of_mem_erase hy
      have hym := he (Finset.mem_of_mem_erase hy)
      exact htu ((Finset.mem_insert.mp hym).resolve_left hne)
    have hz : (e.erase x).card = k := by rw [Finset.card_erase_of_mem hx,hc]; omega
    simpa only [Finset.insert_erase hx] using hstep _ hh hz
  · exact ht _ (fun y hy => (Finset.mem_insert.mp (he hy)).resolve_left
      (fun h => hx (h ▸ hy))) hc

theorem ramsey_finite (k a b : ℕ) : ∃ N, ∀ (α : Type) [DecidableEq α]
    (s : Finset α) (C : Finset α → Bool), N ≤ s.card →
      Found C k s a false ∨ Found C k s b true := by
  induction k generalizing a b with
  | zero =>
    refine ⟨max a b, fun α _ s C h => ?_⟩
    cases hC : C ∅
    · obtain ⟨t,ht,hn⟩ := Finset.exists_subset_card_eq ((le_max_left a b).trans h)
      exact Or.inl ⟨t,ht,hn,fun e _ he => (Finset.card_eq_zero.mp he).symm ▸ hC⟩
    · obtain ⟨t,ht,hn⟩ := Finset.exists_subset_card_eq ((le_max_right a b).trans h)
      exact Or.inr ⟨t,ht,hn,fun e _ he => (Finset.card_eq_zero.mp he).symm ▸ hC⟩
  | succ k ih =>
    generalize hs : a+b = m
    induction m using Nat.strong_induction_on generalizing a b with
    | h m ih' =>
      cases a with
      | zero =>
        exact ⟨0, fun _ _ _ _ _ => Or.inl ⟨∅,Finset.empty_subset _,rfl,fun e he hc => by
          have := Finset.card_le_card he
          rw [hc, Finset.card_empty] at this
          omega⟩⟩
      | succ a =>
        cases b with
        | zero =>
          exact ⟨0, fun _ _ _ _ _ => Or.inr ⟨∅,Finset.empty_subset _,rfl,fun e he hc => by
            have := Finset.card_le_card he
            rw [hc, Finset.card_empty] at this
            omega⟩⟩
        | succ b =>
          obtain ⟨A,hA⟩ := ih' (a+(b+1)) (by omega) a (b+1) rfl
          obtain ⟨B,hB⟩ := ih' (a+1+b) (by omega) (a+1) b rfl
          obtain ⟨D,hD⟩ := ih (max A B) (max A B)
          refine ⟨D+1,fun α _ s C h => ?_⟩
          obtain ⟨x,hxs⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
          have htail : D ≤ (s.erase x).card := by rw [Finset.card_erase_of_mem hxs]; omega
          have hs' := Finset.erase_subset x s
          rcases hD α (s.erase x) (fun e => C (insert x e)) htail with
            ⟨u,hu,hn,hc⟩ | ⟨u,hu,hn,hc⟩
          · rcases hA α u C (hn ▸ le_max_left A B) with hleft | hright
            · exact Or.inl (found_insert hxs (fun h => (Finset.notMem_erase x s) (hu h))
                (hu.trans hs') hleft hc)
            · exact Or.inr (found_mono hright (hu.trans hs'))
          · rcases hB α u C (hn ▸ le_max_right A B) with hleft | hright
            · exact Or.inl (found_mono hleft (hu.trans hs'))
            · exact Or.inr (found_insert hxs (fun h => (Finset.notMem_erase x s) (hu h))
                (hu.trans hs') hright hc)

def Ramsey (N n : ℕ) : Prop :=
  ∀ C : Finset (Fin N) → Bool,
    Found C 4 Finset.univ 5 true ∨ Found C 4 Finset.univ n false

theorem ramsey_mono {N M n} (h : N ≤ M) (hr : Ramsey N n) : Ramsey M n := by
  intro C
  let f : Fin N ↪ Fin M := Fin.castLEEmb h
  have map_found {a b} (h : Found (fun e => C (e.map f)) 4 Finset.univ a b) :
      Found C 4 Finset.univ a b := by
    obtain ⟨t,_,hc,ht⟩ := h
    refine ⟨t.map f,Finset.subset_univ _,by simpa using hc,fun e he hen => ?_⟩
    obtain ⟨u,hu,rfl⟩ := Finset.subset_map_iff.mp he
    exact ht _ hu (by simpa using hen)
  exact (hr _).imp map_found map_found

theorem ramsey_iff_hypergraph (N n : ℕ) : Ramsey N n ↔
    ∀ H : Finset (Finset (Fin N)), (∀ e ∈ H, e.card = 4) →
      ((∃ S : Finset (Fin N), S.card = 5 ∧
          ∀ e : Finset (Fin N), e ⊆ S → e.card = 4 → e ∈ H) ∨
       (∃ T : Finset (Fin N), T.card = n ∧
          ∀ e : Finset (Fin N), e ⊆ T → e.card = 4 → e ∉ H)) := by
  classical
  constructor
  · intro h H _
    rcases h (fun e => decide (e ∈ H)) with ⟨s,_,hs,hc⟩ | ⟨s,_,hs,hc⟩
    · exact Or.inl ⟨s,hs,by simpa using hc⟩
    · exact Or.inr ⟨s,hs,by simpa using hc⟩
  · intro h C
    let H := (Finset.univ.powersetCard 4).filter fun e => C e = true
    have hm (e : Finset (Fin N)) (he : e.card = 4) : e ∈ H ↔ C e = true := by
      simp [H, Finset.mem_powersetCard, he]
    rcases h H (by simp [H,Finset.mem_powersetCard]; tauto) with ⟨s,hs,hc⟩ | ⟨s,hs,hc⟩
    · exact Or.inl ⟨s,Finset.subset_univ _,hs,fun e he hn => (hm e hn).mp (hc _ he hn)⟩
    · exact Or.inr ⟨s,Finset.subset_univ _,hs,fun e he hn => by
        have := mt (hm e hn).mpr (hc _ he hn)
        simpa using this⟩

theorem r_gt {M n} (hn : ¬ Ramsey M n) : M < OMA.S_arxiv_2605_04105.r 4 5 n := by
  let P : Set ℕ := {N | Ramsey N n}
  have hp : P.Nonempty := by
    obtain ⟨D,hD⟩ := ramsey_finite 4 n 5
    exact ⟨D,fun C => (hD (Fin D) Finset.univ C (by simp)).symm⟩
  have hmem : sInf P ∈ P := Nat.sInf_mem hp
  have heq : OMA.S_arxiv_2605_04105.r 4 5 n = sInf P := by
    unfold OMA.S_arxiv_2605_04105.r
    congr 1
    exact Set.ext fun N => (ramsey_iff_hypergraph N n).symm
  rw [heq]
  exact lt_of_not_ge fun h => hn (ramsey_mono h hmem)

noncomputable def hyperColor (C : ℕ → ℕ → Bool) (M : ℕ)
    (e : Finset (Fin (2^M))) : Bool := by
  classical
  exact if h : e.card = 4 then
    let f := e.orderEmbOfFin h
    decide (edge C (delta M 0 (f 0).val (f 1).val)
      (delta M 0 (f 1).val (f 2).val) (delta M 0 (f 2).val (f 3).val))
    else false

theorem ordered4 {α : Type} [LinearOrder α] {a b c d : α}
    (hab : a<b) (hbc : b<c) (hcd : c<d) : StrictMono (![a,b,c,d] : Fin 4 → α) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try (exfalso; exact (by decide : ¬ _ < _) hij)
  all_goals first | exact hab | exact hbc | exact hcd |
    exact hab.trans hbc | exact hbc.trans hcd | exact hab.trans (hbc.trans hcd)

def quad {α : Type} [DecidableEq α] (a b c d : α) : Finset α :=
  Finset.univ.image (![a,b,c,d] : Fin 4 → α)

theorem quad_card {α : Type} [LinearOrder α] {a b c d : α}
    (hab : a<b) (hbc : b<c) (hcd : c<d) : (quad a b c d).card = 4 := by
  rw [quad, Finset.card_image_of_injective _ (ordered4 hab hbc hcd).injective]
  simp

theorem quad_subset {α : Type} [DecidableEq α] {a b c d : α} {s : Finset α}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) : quad a b c d ⊆ s := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  fin_cases i <;> assumption

theorem hyper_quad {C M} {a b c d : Fin (2^M)}
    (hab : a<b) (hbc : b<c) (hcd : c<d) :
    hyperColor C M (quad a b c d) = true ↔
      edge C (delta M 0 a.val b.val) (delta M 0 b.val c.val) (delta M 0 c.val d.val) := by
  classical
  let h := quad_card hab hbc hcd
  have he := Finset.orderEmbOfFin_unique h
    (f := (![a,b,c,d] : Fin 4 → Fin (2^M)))
    (fun i => Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩) (ordered4 hab hbc hcd)
  unfold hyperColor
  rw [dif_pos h]
  simp [← he]

theorem clique_free {C M} : ¬ Found (hyperColor C M) 4 Finset.univ 5 true := by
  rintro ⟨S,_,hS,hc⟩
  let f := S.orderEmbOfFin hS
  let a := f 0
  let b := f 1
  let c := f 2
  let d := f 3
  let e := f 4
  have ha : a ∈ S := S.orderEmbOfFin_mem hS _
  have hb : b ∈ S := S.orderEmbOfFin_mem hS _
  have hh : c ∈ S := S.orderEmbOfFin_mem hS _
  have hd : d ∈ S := S.orderEmbOfFin_mem hS _
  have he : e ∈ S := S.orderEmbOfFin_mem hS _
  have hab : a<b := f.strictMono (by decide : (0 : Fin 5) < 1)
  have hbc : b<c := f.strictMono (by decide : (1 : Fin 5) < 2)
  have hcd : c<d := f.strictMono (by decide : (2 : Fin 5) < 3)
  have hde : d<e := f.strictMono (by decide : (3 : Fin 5) < 4)
  have get {x y z w : Fin (2^M)} (hx : x∈S) (hy : y∈S) (hz : z∈S) (hw : w∈S)
      (hxy : x<y) (hyz : y<z) (hzw : z<w) :
      edge C (delta M 0 x.val y.val) (delta M 0 y.val z.val) (delta M 0 z.val w.val) :=
    (hyper_quad hxy hyz hzw).mp (hc _ (quad_subset hx hy hz hw) (quad_card hxy hyz hzw))
  have hD {u v w : Fin (2^M)} (huv : u<v) (hvw : v<w) :=
    delta_three (m := M) (o := 0) (Nat.zero_le u.val) huv hvw (by simpa using w.isLt)
  have da := hD hab hbc
  have db := hD hbc hcd
  have dc := hD hcd hde
  have dd := hD (hab.trans hbc) hcd
  have df := hD (hbc.trans hcd) hde
  have dg := hD hab (hbc.trans (hcd.trans hde))
  have dbe := hD hbc (hcd.trans hde)
  apply clique_obstruction C _ _ _ _ da.1 db.1 dc.1 (da.2 ▸ dd.1) (db.2 ▸ df.1)
  · intro hb
    rw [dbe.2, dc.2, max_eq_right hb] at dg
    exact dg.1
  · exact get ha hb hh hd hab hbc hcd
  · exact get hb hh hd he hbc hcd hde
  · exact da.2 ▸ get ha hh hd he (hab.trans hbc) hcd hde
  · exact db.2 ▸ get ha hb hd he hab (hbc.trans hcd) hde
  · exact dc.2 ▸ get ha hb hh he hab hbc (hcd.trans hde)

theorem independence_size {C M n k} (hr : Rich C M (k+1)) (hc : SymmetricColor C)
    (hn : 0 < n) (h : Found (hyperColor C M) 4 Finset.univ n false) :
    n ≤ 2*(2*k+1)^5 := by
  obtain ⟨S,_,hcard,hS⟩ := h
  let e : Fin (2^M) ↪ ℕ := ⟨Fin.val, fun _ _ h => Fin.ext h⟩
  let T := S.map e
  have hT : T.card = n := by simpa [T] using hcard
  have hbound (a) (ha : a∈T) : 0 ≤ a ∧ a < 0+2^M := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp ha
    exact ⟨Nat.zero_le _, by change x.val < 0+2^M; simpa using x.isLt⟩
  obtain ⟨t,ht,hlab,hreal⟩ := tree_exists M 0 T (Finset.card_pos.mp (hT ▸ hn)) hbound
  have hi : Independent C t := by
    intro x y z hp hedge
    obtain ⟨a,d,hg⟩ := hreal _ hp
    obtain ⟨b,c,ha,hb,hc',hd,hab,hbc,hcd,rfl,rfl,rfl⟩ := hg.quad
    obtain ⟨a',ha',rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b',hb',rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨c',hc'',rfl⟩ := Finset.mem_map.mp hc'
    obtain ⟨d',hd',rfl⟩ := Finset.mem_map.mp hd
    have hh := hS _ (quad_subset ha' hb' hc'' hd') (quad_card hab hbc hcd)
    have he := (hyper_quad hab hbc hcd).mpr hedge
    simp_all
  simpa only [ht,hT] using independent_leaves hr hc hlab hi

/-- The finite stepping-up bound before converting to real powers. -/
theorem numerical_bound (k n : ℕ) (h : 2*(128*(k+1))^5 < n) :
    2^(2^k) < OMA.S_arxiv_2605_04105.r 4 5 n := by
  apply r_gt
  obtain ⟨C,hC,hr⟩ := rich_exists k
  let l := 64*(k+1)-1
  have hl : l+1 = 64*(k+1) := by dsimp [l]; omega
  rw [← hl] at hr
  intro H
  rcases H (hyperColor C (2^k)) with h₁ | h₂
  · exact clique_free h₁
  · have hi := independence_size hr hC (by omega) h₂
    have hle : 2*l+1 ≤ 128*(k+1) := by dsimp [l]; omega
    exact (not_lt_of_ge (hi.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 5)))) h

theorem eventually_bound : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
    (2 : ℝ) ^ ((2 : ℝ) ^ (c * (n : ℝ) ^ ((1 : ℝ) / 5))) ≤
      (OMA.S_arxiv_2605_04105.r 4 5 n : ℝ) := by
  refine ⟨1/1024,by norm_num,Filter.eventually_atTop.mpr ⟨2048^5, ?_⟩⟩
  intro n hn
  let x := (n : ℝ)^((1:ℝ)/5)
  have hx0 : 0 ≤ x := Real.rpow_nonneg (by positivity) _
  have hx5 : x^5 = (n : ℝ) := by
    change ((n:ℝ)^((1:ℝ)/5))^(5:ℕ) = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0:ℝ) ≤ n)]
    norm_num
  have hx : (2048:ℝ) ≤ x := by
    by_contra! h
    have hlt := pow_lt_pow_left₀ h hx0 (by decide : 5 ≠ 0)
    rw [hx5] at hlt
    exact (not_lt_of_ge (by exact_mod_cast hn : (2048:ℝ)^5 ≤ n)) hlt
  let k := ⌊x/512⌋₊
  have hk₁ : (k:ℝ) ≤ x/512 := Nat.floor_le (by positivity)
  have hk₂ : x/512 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hsmall : (1/1024:ℝ)*x ≤ k := by linarith
  have hl : (256:ℝ)*((k:ℝ)+1) < x := by linarith
  have hp := pow_lt_pow_left₀ hl (by positivity : 0 ≤ (256:ℝ)*((k:ℝ)+1)) (by decide : 5 ≠ 0)
  rw [hx5] at hp
  have he : 2*(128*(k+1))^5 < n := by
    have hq : 2*(128*(k+1))^5 ≤ (256*(k+1))^5 := by
      calc
        2*(128*(k+1))^5 ≤ 2^5*(128*(k+1))^5 :=
          Nat.mul_le_mul_right _ (by decide : 2 ≤ 2^5)
        _ = (256*(k+1))^5 := by rw [← mul_pow]; congr 1; omega
    exact hq.trans_lt (by exact_mod_cast hp)
  have hR := numerical_bound k n he
  have hR' : (2:ℝ) ^ (2:ℕ)^k ≤ (OMA.S_arxiv_2605_04105.r 4 5 n : ℝ) := by
    exact_mod_cast hR.le
  refine le_trans ?_ hR'
  rw [← Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hsmall)

end Proof_S_arxiv_2605_04105

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_04105.main := by
  exact Proof_S_arxiv_2605_04105.eventually_bound
