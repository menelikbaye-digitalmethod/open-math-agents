import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R2_H3_R1

open Filter Real Finset Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R2 (apFree_iff)

private lemma card_le_interval {p k : ℕ} (hp : p.Prime) (hk : 1 < k)
    (E : Finset (ZMod p))
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧
      ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    E.card ≤ r k p := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hcast (x : ZMod p) : (x.val : ZMod p) = x :=
    ZMod.natCast_zmod_val x
  let f : ZMod p → ℕ := fun x => x.val + 1
  have hf : Function.Injective f := by
    intro x y hxy
    change x.val + 1 = y.val + 1 at hxy
    have hv : x.val = y.val := by omega
    calc
      x = (x.val : ZMod p) := (hcast x).symm
      _ = (y.val : ZMod p) := congrArg (fun n : ℕ => (n : ZMod p)) hv
      _ = y := hcast y
  let S : Finset ℕ := E.image f
  have hcard : S.card = E.card := Finset.card_image_of_injective _ hf
  have himage {n : ℕ} (hn : n ∈ S) : ∃ x ∈ E, x.val + 1 = n := by
    change n ∈ E.image f at hn
    exact Finset.mem_image.mp hn
  have hsub : S ⊆ Finset.Icc 1 p := by
    intro n hn
    obtain ⟨x, _, rfl⟩ := himage hn
    have hxlt : x.val < p := ZMod.val_lt x
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hSfree : (S : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff hk).mpr
    rintro ⟨a, d, hd, hterms⟩
    have hm (i : ℕ) (hi : i < k) : a + i * d ∈ S := hterms i hi
    have ha : a ∈ S := by simpa using hm 0 (show 0 < k by omega)
    have had : a + d ∈ S := by simpa using hm 1 hk
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (hsub ha)).1
    have hadp : a + d ≤ p := (Finset.mem_Icc.mp (hsub had)).2
    have hdp : d < p := by omega
    have hdne : (d : ZMod p) ≠ 0 := by
      intro hz
      have hv := congrArg (fun z : ZMod p => z.val) hz
      change (d : ZMod p).val = (0 : ZMod p).val at hv
      rw [ZMod.val_natCast_of_lt hdp] at hv
      have hd0 : d = 0 := by simpa using hv
      exact (Nat.ne_of_gt hd) hd0
    apply hfree
    refine ⟨(a : ZMod p) - 1, (d : ZMod p), hdne, ?_⟩
    intro i hi
    obtain ⟨x, hx, hxval⟩ := himage (hm i hi)
    have hz : x + 1 = (a : ZMod p) + (i : ZMod p) * (d : ZMod p) := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, hcast] using
        congrArg (fun n : ℕ => (n : ZMod p)) hxval
    have he : (a : ZMod p) - 1 + (i : ZMod p) * (d : ZMod p) = x := by
      calc
        _ = ((a : ZMod p) + (i : ZMod p) * (d : ZMod p)) - 1 := by ring
        _ = (x + 1) - 1 := by rw [← hz]
        _ = x := by ring
    simpa only [he] using hx
  let B : Set ℕ := {m | ∃ T : Finset ℕ, ∃ _ : T ⊆ Finset.Icc 1 p,
    ∃ _ : (T : Set ℕ).IsAPOfLengthFree k, T.card = m}
  have hB : BddAbove B := by
    refine ⟨p, ?_⟩
    rintro _ ⟨T, hT, -, rfl⟩
    simpa using Finset.card_le_card hT
  have hS : S.card ∈ B := ⟨S, hsub, hSfree, rfl⟩
  rw [← hcard]
  change S.card ≤ sSup B
  exact le_csSup hB hS

private lemma transfer_bound {k l : ℕ} (hl : 1 < l) (hkl : k ≤ l) {C c η : ℝ}
    (h : ∀ᶠ N : ℕ in atTop,
      (r l N : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ (1 + η))) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧
        ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ (1 + η)) := by
  filter_upwards [h] with p hp hpPrime E hfree
  have hcard : E.card ≤ r l p := by
    apply card_le_interval hpPrime hl E
    rintro ⟨a, d, hd, hmem⟩
    exact hfree ⟨a, d, hd, fun i hi => hmem i (lt_of_lt_of_le hi hkl)⟩
  have hcardReal : (E.card : ℝ) ≤ (r l p : ℝ) := by exact_mod_cast hcard
  exact hcardReal.trans hp

def H1 : Prop :=
  ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧
    ∀ᶠ N : ℕ in atTop,
      (r 6 N : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ (1 + η))

def H2 : Prop :=
  ∀ k : ℕ, 7 ≤ k → ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧
    ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ (1 + η))

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R2.H3 := by
  classical
  intro h6 hlong
  unfold H1 at h6
  unfold H2 at hlong
  obtain ⟨C, c, η, hC, hc, hη, hbound⟩ := h6
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R2.H3
  constructor
  · refine ⟨1 + η, c / 2, by linarith, by positivity, ?_⟩
    have hcyc := transfer_bound (by decide : 1 < 6) (by decide : 5 ≤ 6) hbound
    have hlog : Tendsto (fun q : ℕ => Real.log (q : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hloglog : Tendsto (fun q : ℕ => Real.log (Real.log (q : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp hlog
    have hpow : Tendsto (fun q : ℕ => Real.log (Real.log (q : ℝ)) ^ (1 + η)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 + η)).comp hloglog
    filter_upwards [hcyc, hpow.eventually_ge_atTop (Real.log C / (c / 2))] with q hq hdom
    intro hprime E
    dsimp only
    intro hdense _hspec
    by_contra hfree
    have hE := hq (@Fact.out (q.Prime) hprime) E hfree
    let t : ℝ := Real.log (Real.log (q : ℝ)) ^ (1 + η)
    have ht : Real.log C / (c / 2) ≤ t := hdom
    have hcHalf : 0 < c / 2 := by positivity
    have hCexp : C ≤ Real.exp ((c / 2) * t) := by
      apply (Real.log_le_iff_le_exp hC).mp
      calc
        Real.log C ≤ t * (c / 2) := (div_le_iff₀ hcHalf).mp ht
        _ = (c / 2) * t := mul_comm _ _
    have hexp : Real.exp ((c / 2) * t) * Real.exp (-c * t) =
        Real.exp (-(c / 2) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hupper : (E.card : ℝ) ≤ (q : ℝ) * Real.exp (-(c / 2) * t) := by
      calc
        (E.card : ℝ) ≤ C * (q : ℝ) * Real.exp (-c * t) := hE
        _ = (q : ℝ) * (C * Real.exp (-c * t)) := by ring
        _ ≤ (q : ℝ) * (Real.exp ((c / 2) * t) * Real.exp (-c * t)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hCexp (Real.exp_pos _).le) (Nat.cast_nonneg q)
        _ = (q : ℝ) * Real.exp (-(c / 2) * t) := by rw [hexp]
    exact (not_lt_of_ge hupper) hdense
  · intro k hk
    by_cases hkl : k ≤ 6
    · exact ⟨C, c, η, hC, hc, hη, transfer_bound (by decide : 1 < 6) hkl hbound⟩
    · have hk7 : 7 ≤ k := by omega
      obtain ⟨C', c', η', hC', hc', hη', hbound'⟩ := hlong k hk7
      exact ⟨C', c', η', hC', hc', hη',
        transfer_bound (show 1 < k by omega) (le_refl k) hbound'⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R2_H3_R1
