import OMAReductions.R_Erdos101_erdos_101_R18_H2_R3
import Mathlib

/-!
# Proof of step `Erdos101.erdos_101.R18.H2.R3.H2`

Count the nondegenerate 3-paths of four-point lines (ordered quadruples `(a, b, c, d)`) by their
second vertex `b`.  Write `N = #S`, let `L` be the set of four-point lines of `S` and let
`deg b = #{a ∈ S | a ≠ b ∧ line(a,b) ∈ L}` be the number of four-point neighbours of `b`.
The "rich" centres are `R = {b ∈ S | t·N ≤ deg b}`.

* Rich part: a quadruple is determined by `(b, a, c, d) ∈ R × S × S × S`, so at most `#R·N³`.
* Poor part: for `b ∉ R` the quadruples with second vertex `b` are determined by
  `(a, c, d) ∈ (neighbours of b) × S × S`, so at most `deg b · N² < t·N·N² = t·N³` for each of the
  at most `N` vertices, giving at most `t·N⁴` in total.

Both estimates are summed up over the split `Q = Q_rich ⊔ Q_poor`.
-/

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical BigOperators

private lemma prod4_ext {α β γ δ : Type*} {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ} {d₁ d₂ : δ}
    (h1 : a₁ = a₂) (h2 : b₁ = b₂) (h3 : c₁ = c₂) (h4 : d₁ = d₂) :
    (a₁, b₁, c₁, d₁) = (a₂, b₂, c₂, d₂) := by
  rw [h1, h2, h3, h4]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R18_H2_R3.H2 := by
  intro t ht S
  classical
  let L : Set (AffineSubspace ℝ ℝ²) := linesWithPointsFor 4 (S : Set ℝ²)
  let Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²) :=
    (S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
      let (a, b, c', d) := q
      a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧
      line[ℝ, a, b] ∈ L ∧ line[ℝ, b, c'] ∈ L ∧ line[ℝ, c', d] ∈ L ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧ line[ℝ, b, c'] ≠ line[ℝ, c', d])
  let deg : ℝ² → ℕ := fun b => (S.filter (fun a => a ≠ b ∧ line[ℝ, a, b] ∈ L)).card
  let rich : Finset ℝ² := S.filter (fun b => t * (S.card : ℝ) ≤ (deg b : ℝ))
  let Qr : Finset (ℝ² × ℝ² × ℝ² × ℝ²) := Q.filter (fun q => q.2.1 ∈ rich)
  let Qn : Finset (ℝ² × ℝ² × ℝ² × ℝ²) := Q.filter (fun q => ¬ q.2.1 ∈ rich)
  let Sr : Finset ℝ² := S.filter (fun b => ¬ b ∈ rich)
  have hrich : ∀ b : ℝ², b ∈ rich ↔ b ∈ S ∧ t * (S.card : ℝ) ≤ (deg b : ℝ) := by
    intro b
    simp only [rich, Finset.mem_filter]
  have hQmem : ∀ q : ℝ² × ℝ² × ℝ² × ℝ², q ∈ Q ↔
      (q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S) ∧
      (q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2.1 ∧ q.2.2.1 ≠ q.2.2.2 ∧
       line[ℝ, q.1, q.2.1] ∈ L ∧ line[ℝ, q.2.1, q.2.2.1] ∈ L ∧ line[ℝ, q.2.2.1, q.2.2.2] ∈ L ∧
       line[ℝ, q.1, q.2.1] ≠ line[ℝ, q.2.1, q.2.2.1] ∧
       line[ℝ, q.2.1, q.2.2.1] ≠ line[ℝ, q.2.2.1, q.2.2.2]) := by
    intro q
    simp only [Q, Finset.mem_filter, Finset.mem_product, and_assoc]
  -- ## the rich part: inject into `rich × S × S × S`
  have hrich_card : (Qr.card : ℝ) ≤ (rich.card : ℝ) * (S.card : ℝ) ^ 3 := by
    have hmaps : Set.MapsTo (fun q : ℝ² × ℝ² × ℝ² × ℝ² => (q.2.1, q.1, q.2.2.1, q.2.2.2))
        ↑Qr ↑(rich ×ˢ S ×ˢ S ×ˢ S) := by
      intro q hq
      obtain ⟨hqQ, hqr⟩ := Finset.mem_filter.mp hq
      obtain ⟨⟨hs1, hs2, hs3, hs4⟩, _⟩ := (hQmem q).mp hqQ
      exact Finset.mem_product.mpr
        ⟨hqr, Finset.mem_product.mpr ⟨hs1, Finset.mem_product.mpr ⟨hs3, hs4⟩⟩⟩
    have hinj : (↑Qr : Set (ℝ² × ℝ² × ℝ² × ℝ²)).InjOn
        (fun q : ℝ² × ℝ² × ℝ² × ℝ² => (q.2.1, q.1, q.2.2.1, q.2.2.2)) := by
      intro q₁ _ q₂ _ heq
      have e1 : q₁.2.1 = q₂.2.1 := congrArg (fun p => p.1) heq
      have e2 : q₁.1 = q₂.1 := congrArg (fun p => p.2.1) heq
      have e3 : q₁.2.2.1 = q₂.2.2.1 := congrArg (fun p => p.2.2.1) heq
      have e4 : q₁.2.2.2 = q₂.2.2.2 := congrArg (fun p => p.2.2.2) heq
      exact prod4_ext e2 e1 e3 e4
    have hle := Finset.card_le_card_of_injOn
      (fun q : ℝ² × ℝ² × ℝ² × ℝ² => (q.2.1, q.1, q.2.2.1, q.2.2.2)) hmaps hinj
    have hcard : (rich ×ˢ S ×ˢ S ×ˢ S).card = rich.card * S.card ^ 3 := by
      rw [Finset.card_product, Finset.card_product, Finset.card_product]
      ring
    have hnat : Qr.card ≤ rich.card * S.card ^ 3 := hle.trans_eq hcard
    calc (Qr.card : ℝ) ≤ ((rich.card * S.card ^ 3 : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = (rich.card : ℝ) * (S.card : ℝ) ^ 3 := by push_cast; ring
  -- ## the poor part: fibre bounds over `b`
  have hfiber : ∀ b ∈ Sr, (Qn.filter (fun q => q.2.1 = b)).card ≤ deg b * S.card ^ 2 := by
    intro b hb
    obtain ⟨hbS, hbr⟩ := Finset.mem_filter.mp hb
    let nb : Finset ℝ² := S.filter (fun a => a ≠ b ∧ line[ℝ, a, b] ∈ L)
    have hdeg : deg b = nb.card := rfl
    have hmaps : Set.MapsTo (fun q : ℝ² × ℝ² × ℝ² × ℝ² => (q.1, q.2.2.1, q.2.2.2))
        ↑(Qn.filter (fun q => q.2.1 = b)) ↑(nb ×ˢ S ×ˢ S) := by
      intro q hq
      obtain ⟨hqQn, hqb⟩ := Finset.mem_filter.mp hq
      have hqQ : q ∈ Q := (Finset.mem_filter.mp hqQn).1
      obtain ⟨⟨hs1, hs2, hs3, hs4⟩, hne1, hne2, hne3, hlin1, hlin2, hlin3, _⟩ :=
        (hQmem q).mp hqQ
      have ha : q.1 ∈ nb := by
        refine Finset.mem_filter.mpr ⟨hs1, ?_, ?_⟩
        · rw [← hqb]; exact hne1
        · rw [← hqb]; exact hlin1
      exact Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hs3, hs4⟩⟩
    have hinj : (↑(Qn.filter (fun q => q.2.1 = b)) : Set (ℝ² × ℝ² × ℝ² × ℝ²)).InjOn
        (fun q : ℝ² × ℝ² × ℝ² × ℝ² => (q.1, q.2.2.1, q.2.2.2)) := by
      intro q₁ hq₁ q₂ hq₂ heq
      have hb₁ : q₁.2.1 = b := (Finset.mem_filter.mp hq₁).2
      have hb₂ : q₂.2.1 = b := (Finset.mem_filter.mp hq₂).2
      have e1 : q₁.1 = q₂.1 := congrArg (fun p => p.1) heq
      have e2 : q₁.2.2.1 = q₂.2.2.1 := congrArg (fun p => p.2.1) heq
      have e3 : q₁.2.2.2 = q₂.2.2.2 := congrArg (fun p => p.2.2) heq
      exact prod4_ext e1 (hb₁.trans hb₂.symm) e2 e3
    calc (Qn.filter (fun q => q.2.1 = b)).card
        ≤ (nb ×ˢ S ×ˢ S).card :=
          Finset.card_le_card_of_injOn
            (fun q : ℝ² × ℝ² × ℝ² × ℝ² => (q.1, q.2.2.1, q.2.2.2)) hmaps hinj
      _ = nb.card * S.card ^ 2 := by
          rw [Finset.card_product, Finset.card_product]; ring
      _ = deg b * S.card ^ 2 := by rw [hdeg]
  have hfiberR : ∀ b ∈ Sr, ((Qn.filter (fun q => q.2.1 = b)).card : ℝ) ≤
      t * (S.card : ℝ) ^ 3 := by
    intro b hb
    obtain ⟨hbs, hbr⟩ := Finset.mem_filter.mp hb
    have hlt : (deg b : ℝ) < t * (S.card : ℝ) := by
      have hnot : ¬ t * (S.card : ℝ) ≤ (deg b : ℝ) :=
        fun hcon => hbr ((hrich b).mpr ⟨hbs, hcon⟩)
      linarith
    have h1 : ((Qn.filter (fun q => q.2.1 = b)).card : ℝ) ≤
        (deg b : ℝ) * (S.card : ℝ) ^ 2 := by
      have h := hfiber b hb
      calc ((Qn.filter (fun q => q.2.1 = b)).card : ℝ)
          ≤ ((deg b * S.card ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
        _ = (deg b : ℝ) * (S.card : ℝ) ^ 2 := by push_cast; ring
    have h2 : (deg b : ℝ) * (S.card : ℝ) ^ 2 ≤ t * (S.card : ℝ) ^ 3 := by
      have h0 : (0 : ℝ) ≤ (S.card : ℝ) ^ 2 := by positivity
      calc (deg b : ℝ) * (S.card : ℝ) ^ 2 ≤ (t * (S.card : ℝ)) * (S.card : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_of_lt hlt) h0
        _ = t * (S.card : ℝ) ^ 3 := by ring
    linarith
  have hfib : (Qn.card : ℝ) = ∑ b ∈ Sr, ((Qn.filter (fun q => q.2.1 = b)).card : ℝ) := by
    have hmaps : (↑Qn : Set (ℝ² × ℝ² × ℝ² × ℝ²)).MapsTo (fun q => q.2.1) ↑Sr := by
      intro q hq
      obtain ⟨hqQ, hqr⟩ := Finset.mem_filter.mp hq
      obtain ⟨⟨hs1, hs2, hs3, hs4⟩, _⟩ := (hQmem q).mp hqQ
      exact Finset.mem_filter.mpr ⟨hs2, hqr⟩
    have h := Finset.card_eq_sum_card_fiberwise
      (f := fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.2.1) (s := Qn) (t := Sr) hmaps
    rw [h]
    push_cast
    rfl
  have hnr : (Qn.card : ℝ) ≤ t * (S.card : ℝ) ^ 4 := by
    rw [hfib]
    calc ∑ b ∈ Sr, ((Qn.filter (fun q => q.2.1 = b)).card : ℝ)
        ≤ ∑ b ∈ Sr, (t * (S.card : ℝ) ^ 3) := Finset.sum_le_sum hfiberR
      _ = (Sr.card : ℝ) * (t * (S.card : ℝ) ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S.card : ℝ) * (t * (S.card : ℝ) ^ 3) := by
          have h0 : (0 : ℝ) ≤ t * (S.card : ℝ) ^ 3 :=
            mul_nonneg (le_of_lt ht) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ h0
          have hSr : Sr.card ≤ S.card := Finset.card_filter_le S (fun b => ¬ b ∈ rich)
          exact_mod_cast hSr
      _ = t * (S.card : ℝ) ^ 4 := by ring
  -- ## combine
  have hsplit : Q.card = Qr.card + Qn.card := by
    have h := Finset.card_filter_add_card_filter_not (s := Q)
      (p := fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.2.1 ∈ rich)
    rw [← h]
  have hsplitR : (Q.card : ℝ) = (Qr.card : ℝ) + (Qn.card : ℝ) := by
    rw [hsplit]; push_cast; ring
  calc (Q.card : ℝ) = (Qr.card : ℝ) + (Qn.card : ℝ) := hsplitR
    _ ≤ (rich.card : ℝ) * (S.card : ℝ) ^ 3 + t * (S.card : ℝ) ^ 4 :=
        add_le_add hrich_card hnr
    _ = t * (S.card : ℝ) ^ 4 + (rich.card : ℝ) * (S.card : ℝ) ^ 3 := by ring

