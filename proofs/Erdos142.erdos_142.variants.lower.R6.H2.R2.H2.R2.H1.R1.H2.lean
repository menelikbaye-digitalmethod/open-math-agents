import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R2_H1_R1
import Mathlib

/-!
A finite Varnavides averaging argument. We sample all affine images of the
first M indices of the prime field and count the hits in T. A dense sample
supplies a progression by the interval hypothesis. Remembering the start and
step of its indices gives an injective encoding using at most M² choices.
-/

namespace VarnavidesCounting

open Finset

private lemma translate_sum {p : ℕ} [Fact p.Prime] (T : Finset (ZMod p)) (u : ZMod p) :
    (∑ a : ZMod p, if a + u ∈ T then (1 : ℝ) else 0) = T.card := by
  classical
  calc
    _ = ∑ a : ZMod p, if a ∈ T then (1 : ℝ) else 0 := by
      exact Fintype.sum_equiv (Equiv.addRight u) _ _ (fun _ => rfl)
    _ = T.card := by rw [← Finset.sum_filter]; simp

lemma good_count (M p : ℕ) [Fact p.Prime] (T : Finset (ZMod p)) (x : ℝ)
    (hM : 0 < M) (hx : 2 ≤ x) (hT : 2 * (p : ℝ) ≤ x * T.card) :
    (p : ℝ)^2 ≤ x * ((Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun z => (M : ℝ) ≤ x * (((Finset.range M).filter
        (fun (i : ℕ) => z.1 + (i : ZMod p) * z.2 ∈ T)).card : ℝ))).card := by
  classical
  let hit (z : ZMod p × ZMod p) := ((range M).filter
    (fun (i : ℕ) => z.1 + (i : ZMod p) * z.2 ∈ T)).card
  let good (z : ZMod p × ZMod p) := (M : ℝ) ≤ x * hit z
  let goodSet := (univ : Finset (ZMod p × ZMod p)).filter good
  change (p : ℝ)^2 ≤ x * goodSet.card
  have hsum : (∑ z : ZMod p × ZMod p, (hit z : ℝ)) = M * p * T.card := by
    calc
      _ = ∑ z : ZMod p × ZMod p, ∑ i ∈ range M,
          if z.1 + (i : ZMod p) * z.2 ∈ T then (1 : ℝ) else 0 := by
        apply sum_congr rfl
        intro z _
        exact Finset.natCast_card_filter _ _
      _ = ∑ i ∈ range M, ∑ b : ZMod p, ∑ a : ZMod p,
          if a + (i : ZMod p) * b ∈ T then (1 : ℝ) else 0 := by
        rw [Finset.sum_comm]
        apply sum_congr rfl
        intro i _
        rw [Fintype.sum_prod_type, Finset.sum_comm]
      _ = M * p * T.card := by
        simp only [translate_sum]
        simp [ZMod.card, mul_assoc]
  have hpoint (z : ZMod p × ZMod p) :
      x * hit z ≤ M + (if good z then x * M else 0) := by
    have hupper : (hit z : ℝ) ≤ M := by
      exact_mod_cast (show hit z ≤ M by
        simpa [hit] using (Finset.card_filter_le (s := range M)
          (p := fun (i : ℕ) => z.1 + (i : ZMod p) * z.2 ∈ T)))
    split_ifs with h
    · nlinarith [mul_nonneg (show 0 ≤ x by linarith) (sub_nonneg.mpr hupper)]
    · exact (le_of_lt (lt_of_not_ge h)).trans (by simp)
  have htotal := Finset.sum_le_sum (s := (univ : Finset (ZMod p × ZMod p))) (fun z _ => hpoint z)
  have hgood : (∑ z : ZMod p × ZMod p, if good z then x * M else 0) =
      (goodSet.card : ℝ) * (x * M) := by rw [← Finset.sum_filter]; simp [goodSet]
  rw [← Finset.mul_sum, hsum, Finset.sum_add_distrib, hgood] at htotal
  simp [ZMod.card, Fintype.card_prod] at htotal
  have hsc := mul_le_mul_of_nonneg_left hT (show 0 ≤ (M : ℝ) * p by positivity)
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  apply le_of_mul_le_mul_left (a := (M : ℝ)) _ hm
  nlinarith

/-- A good length-M affine sample contains an indexed progression. Its start index
and step uniquely reconstruct the sample from the resulting progression over the field. -/
theorem good_le_progressions (k M p : ℕ) [Fact p.Prime] (T : Finset (ZMod p)) (x : ℝ)
    (hk : 5 ≤ k) (hMp : M < p)
    (hlocal : ∀ A : Finset ℕ, A ⊆ Finset.range M → (M : ℝ) ≤ x * A.card →
      ∃ a d : ℕ, 0 < d ∧ ∀ i ∈ Finset.range k, a + i * d ∈ A) :
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun z => (M : ℝ) ≤
      x * (((Finset.range M).filter (fun (i : ℕ) => z.1 + (i : ZMod p) * z.2 ∈ T)).card : ℝ))).card
      ≤ M ^ 2 * (((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun z =>
        ∀ i ∈ Finset.range k, z.1 + (i : ZMod p) * z.2 ∈ T)).card) := by
  classical
  let hit (z : ZMod p × ZMod p) := (Finset.range M).filter (fun (i : ℕ) => z.1 + (i : ZMod p) * z.2 ∈ T)
  let good := (Finset.univ : Finset (ZMod p × ZMod p)).filter
    (fun z => (M : ℝ) ≤ x * (hit z).card)
  let progressions := (Finset.univ : Finset (ZMod p × ZMod p)).filter
    (fun z => ∀ i ∈ Finset.range k, z.1 + (i : ZMod p) * z.2 ∈ T)
  change good.card ≤ M ^ 2 * progressions.card
  have pick (z : ↥good) : ∃ a d : ℕ, 0 < d ∧ ∀ i ∈ Finset.range k, a + i * d ∈ hit z := by
    exact hlocal _ (Finset.filter_subset _ _) (Finset.mem_filter.mp z.property).2
  choose a d hd hprog using pick
  have ha (z : ↥good) : a z < M := by
    have ha₀ := hprog z 0 (Finset.mem_range.mpr (by omega))
    simpa [hit] using (Finset.mem_range.mp (Finset.mem_filter.mp ha₀).1)
  have hdM (z : ↥good) : d z < M := by
    have hd₁ := hprog z 1 (Finset.mem_range.mpr (by omega))
    have := Finset.mem_range.mp (Finset.mem_filter.mp hd₁).1
    omega
  let loc (z : ↥good) : ZMod p × ZMod p :=
    (z.val.1 + (a z : ZMod p) * z.val.2, (d z : ZMod p) * z.val.2)
  have hloc (z : ↥good) : loc z ∈ progressions := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro i hi
    have h := (Finset.mem_filter.mp (hprog z i hi)).2
    change z.val.1 + ((a z + i * d z : ℕ) : ZMod p) * z.val.2 ∈ T at h
    convert h using 1
    dsimp [loc]
    push_cast
    ring
  let encode (z : ↥good) : Fin M × Fin M × ↥progressions :=
    (⟨a z, ha z⟩, ⟨d z, hdM z⟩, ⟨loc z, hloc z⟩)
  have inj : Function.Injective encode := by
    intro z w eq
    have ea : a z = a w := congrArg (fun v : Fin M × Fin M × ↥progressions => v.1.val) eq
    have ed : d z = d w := congrArg (fun v : Fin M × Fin M × ↥progressions => v.2.1.val) eq
    have es : z.val.1 + (a z : ZMod p) * z.val.2 = w.val.1 + (a w : ZMod p) * w.val.2 :=
      congrArg (fun v : Fin M × Fin M × ↥progressions => v.2.2.val.1) eq
    have et : (d z : ZMod p) * z.val.2 = (d w : ZMod p) * w.val.2 :=
      congrArg (fun v : Fin M × Fin M × ↥progressions => v.2.2.val.2) eq
    have hne : (d w : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (hd w) (lt_trans (hdM w) hMp)
    rw [ed] at et
    have h2 := mul_left_cancel₀ hne et
    rw [ea, h2] at es
    exact Subtype.ext (Prod.ext (add_right_cancel es) h2)
  simpa [pow_two, Nat.mul_assoc] using Fintype.card_le_of_injective encode inj

/-- The diagonal progressions are distinct and all their terms belong to T. -/
theorem diagonal_le_progressions (k p : ℕ) [NeZero p] (T : Finset (ZMod p)) :
    T.card ≤ ((Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun z => ∀ i ∈ Finset.range k, z.1 + (i : ZMod p) * z.2 ∈ T)).card := by
  classical
  let f : ZMod p ↪ ZMod p × ZMod p := ⟨fun t => (t, 0), fun _ _ h => congrArg Prod.fst h⟩
  have sub : T.map f ⊆ (Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun z => ∀ i ∈ Finset.range k, z.1 + (i : ZMod p) * z.2 ∈ T) := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hz
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro i _
    change t + (i : ZMod p) * 0 ∈ T
    simpa using ht
  simpa using Finset.card_le_card sub

theorem small_modulus (k M p : ℕ) [Fact p.Prime] (T : Finset (ZMod p)) (x : ℝ)
    (_hM : 0 < M) (hx : 2 ≤ x) (hpM : p ≤ M) (hd : 2*(p:ℝ) ≤ x*T.card) :
    (p : ℝ)^2 ≤ (2*x*(M : ℝ)^2) *
      (((Finset.univ : Finset (ZMod p × ZMod p)).filter
        (fun z => ∀ i ∈ Finset.range k, z.1+(i : ZMod p)*z.2 ∈ T)).card : ℝ) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hT : 0 < T.card := by
    by_contra! h
    have hz : T.card = 0 := by omega
    have hpr : (0 : ℝ) < p := by exact_mod_cast hp
    rw [hz, Nat.cast_zero, mul_zero] at hd
    linarith
  have hcard := lt_of_lt_of_le hT (diagonal_le_progressions k p T)
  have hone : (1 : ℝ) ≤ ((Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun z => ∀ i ∈ Finset.range k, z.1+(i : ZMod p)*z.2 ∈ T)).card := by
    exact_mod_cast hcard
  calc
    (p : ℝ)^2 ≤ (M : ℝ)^2 := by gcongr
    _ = 1 * (M : ℝ)^2 * 1 := by ring
    _ ≤ _ := by gcongr; linarith

end VarnavidesCounting

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R2_H1_R1.H2 := by
  intro k M x hk hM hx hlocal p inst T hd
  by_cases small : p ≤ M
  · exact VarnavidesCounting.small_modulus k M p T x hM hx small hd
  let good := (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun z =>
    (M : ℝ) ≤ x * (((Finset.range M).filter
      (fun (i : ℕ) => z.1 + (i : ZMod p) * z.2 ∈ T)).card : ℝ))
  let progressions := (Finset.univ : Finset (ZMod p × ZMod p)).filter
    (fun z => ∀ i ∈ Finset.range k, z.1 + (i : ZMod p) * z.2 ∈ T)
  have sample : (p : ℝ)^2 ≤ x * good.card := VarnavidesCounting.good_count M p T x hM hx hd
  have mult : (good.card : ℝ) ≤ (M : ℝ)^2 * (progressions.card : ℝ) := by
    exact_mod_cast VarnavidesCounting.good_le_progressions k M p T x hk (by omega) hlocal
  change (p : ℝ)^2 ≤ (2 * x * (M : ℝ)^2) * (progressions.card : ℝ)
  calc
    _ ≤ x * ((M : ℝ)^2 * (progressions.card : ℝ)) :=
      sample.trans (mul_le_mul_of_nonneg_left mult (by linarith))
    _ ≤ _ := by
      have hx0 : 0 ≤ x := by linarith
      have hpos : 0 ≤ x * ((M : ℝ)^2 * (progressions.card : ℝ)) := by positivity
      nlinarith only [hpos]
