import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2
import Mathlib

/-!
Peel a pivot and a cover of its incident three-term progressions. The pivots form a
three-term-progression-free set. The surviving four-term-progression-free set
still contains a triple through each of its points after any D other points are
deleted. At D = floor(sqrt(N/(r₃(N)+1))) the discarded mass is at most
2 sqrt(N r₃(N)), so the quantitative Roth estimate disposes of that mass.

The three-term input is the Kelley–Meka bound in the merged Erdos3KM.pg proof.
The lemmas free_of_no_step and card_le_r are from the merged reduction
Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1

open Erdos142 Filter Real Finset

/-- Quantitative Roth for the discarded vertices. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    (r 3 N : ℝ) ≤ (N : ℝ) * exp (-c * log (N : ℝ) ^ (1/12 : ℝ))

/-- The four-term estimate restricted to sets with a robust supply of triples
through every vertex. The deleted vertices may depend on the vertex. -/
def H2 : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
    ∀ U : Finset ℕ, U ⊆ Icc 1 N →
      (∀ v ∈ U, ∀ E : Finset ℕ, v ∉ E → E.card ≤ Nat.sqrt (N / (r 3 N + 1)) →
        ∃ a d : ℕ, 0 < d ∧ v ∈ ({a,a+d,a+2*d} : Finset ℕ) ∧
          ({a,a+d,a+2*d} : Finset ℕ) ⊆ U \ E) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a+i*d ∈ U) →
      (U.card : ℝ) ≤ C * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε)

/-- In a three-uniform progression hypergraph, peeling a point with a small
link cover costs at most D+1 vertices per independent point retained. -/
theorem peel (D : ℕ) (S : Finset ℕ) :
    ∃ B ⊆ S, ∃ U ⊆ S, (∀ T ⊆ B, ¬ (∃ a d : ℕ, 0 < d ∧ T = {a, a+d, a+2*d})) ∧ (∀ v ∈ U, ∀ E : Finset ℕ, v ∉ E → E.card ≤ D → ∃ a d : ℕ, 0 < d ∧ v ∈ ({a,a+d,a+2*d} : Finset ℕ) ∧ ({a,a+d,a+2*d} : Finset ℕ) ⊆ U \ E) ∧
      S.card ≤ (D + 1) * B.card + U.card := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  ·
    by_cases h : ∀ v ∈ S, ∀ E : Finset ℕ, v ∉ E → E.card ≤ D → ∃ a d : ℕ, 0 < d ∧ v ∈ ({a,a+d,a+2*d} : Finset ℕ) ∧ ({a,a+d,a+2*d} : Finset ℕ) ⊆ S \ E
    · exact ⟨∅, empty_subset _, S, Subset.rfl, by
             rintro T hT ⟨a,d,hd,rfl⟩
             exact Finset.notMem_empty a (hT (by simp)), h, by simp⟩
    push Not at h
    obtain ⟨v,hv,E,hvE,hD,hblock⟩ := h
    let R := S \ insert v E
    have hRS : R ⊆ S := sdiff_subset
    have hvr : v ∉ R := by simp [R]
    have hproper : R ⊂ S := Finset.ssubset_iff_subset_ne.mpr
      ⟨hRS, fun he => hvr (he.symm ▸ hv)⟩
    obtain ⟨B,hBR,U,hUR,hfree,hres,hsize⟩ := ih R hproper
    have hvB : v ∉ B := fun hvb => hvr (hBR hvb)
    refine ⟨insert v B, insert_subset hv (hBR.trans hRS), U, hUR.trans hRS,
      ?_, hres, ?_⟩
    · intro T hT ht
      by_cases hvT : v ∈ T
      · obtain ⟨a,d,hd,rfl⟩ := ht
        apply hblock a d hd hvT
        intro x hx
        rcases mem_insert.mp (hT hx) with rfl | hxB
        · exact mem_sdiff.mpr ⟨hv,hvE⟩
        · obtain ⟨hxS,hxE⟩ := mem_sdiff.mp (hBR hxB)
          exact mem_sdiff.mpr ⟨hxS,fun h' => hxE (mem_insert_of_mem h')⟩
      · exact hfree T (fun x hx => (mem_insert.mp (hT hx)).resolve_left (fun he => hvT (he ▸ hx))) ht
    · have hcover : S ⊆ R ∪ insert v E := by
        intro x hx
        by_cases hx' : x ∈ insert v E
        · exact mem_union_right _ hx'
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hx'⟩)
      have hcount := (card_le_card hcover).trans (card_union_le _ _)
      rw [card_insert_of_notMem hvB, Nat.mul_succ]
      rw [card_insert_of_notMem hvE] at hcount
      omega

/-- A set with no k-term progression of positive step is k-AP-free in the library sense. -/
lemma free_of_no_step {A : Set ℕ} {k : ℕ} (hk : 1 < k)
    (hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) : A.IsAPOfLengthFree k := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  intro T hsub hT
  obtain ⟨a, d, hcard, hterms⟩ := hT
  have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
    rw [hterms]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  have hd : 0 < d := by
    by_contra! h
    have he : d = 0 := Nat.eq_zero_of_le_zero h
    have hs : T = {a} := by
      apply Set.Subset.antisymm
      · rw [hterms, he]
        rintro _ ⟨i, -, rfl⟩
        simp
      · apply Set.singleton_subset_iff.mpr
        simpa using hmem 0 (by omega)
    rw [hs] at hcard
    exact hk'.ne (by simpa using hcard)
  exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

/-- The loss from deleting cheap links fits under the square root of the Roth density. -/
lemma peeled_bound (N b : ℕ) (hb : b ≤ r 3 N) (hbN : b ≤ N)
    (c t : ℝ) (hr : (r 3 N : ℝ) ≤ (N : ℝ) * exp (-c*t)) :
    (((Nat.sqrt (N / (r 3 N + 1)) + 1) * b : ℕ) : ℝ) ≤
        2 * (N : ℝ) * exp (-(c/2)*t) := by
  let D := Nat.sqrt (N / (r 3 N + 1))
  have hd : D ^ 2 * b ≤ N := calc
    D ^ 2 * b ≤ (N / (r 3 N + 1)) * (r 3 N + 1) := by
      exact Nat.mul_le_mul (Nat.sqrt_le' _) (by omega)
    _ ≤ N := Nat.div_mul_le_self _ _
  have hD : (D : ℝ)^2 * (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast hd
  have hb' : (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast hbN
  have hB : (b : ℝ) ≤ (N : ℝ) * exp (-c*t) := (by exact_mod_cast hb : (b : ℝ) ≤ (r 3 N : ℝ)) |>.trans hr
  let z := (N : ℝ) * exp (-(c/2)*t)
  have hsq : z^2 = (N : ℝ)^2 * exp (-c*t) := by
    dsimp [z]
    rw [mul_pow, sq (exp _), ← exp_add]
    ring_nf
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hn : (0 : ℝ) ≤ N := by positivity
  have hb0 : (0 : ℝ) ≤ b := by positivity
  have hprod := mul_le_mul_of_nonneg_left hB hn
  have hfirst : (D : ℝ) * (b : ℝ) ≤ z := by
    nlinarith only [mul_le_mul_of_nonneg_right hD hb0, hsq, hprod, hz,
      sq_nonneg ((D : ℝ) * (b : ℝ) - z)]
  have hsecond : (b : ℝ) ≤ z := by
    nlinarith only [mul_le_mul_of_nonneg_right hb' hb0, hsq, hprod, hz,
      sq_nonneg ((b : ℝ)-z)]
  change (((D+1)*b : ℕ) : ℝ) ≤ _
  push_cast
  dsimp [z] at hfirst hsecond
  linarith only [hfirst,hsecond]

lemma weaken_exp {x c c' e e' : ℝ} (hx : 1 ≤ x) (hc : 0 ≤ c') (hcc : c' ≤ c)
    (hee : e' ≤ e) : exp (-c*x^e) ≤ exp (-c'*x^e') := by
  apply exp_le_exp.mpr
  have h := mul_le_mul (show c' ≤ c from hcc) (Real.rpow_le_rpow_of_exponent_le hx hee)
    (Real.rpow_nonneg (by linarith : 0 ≤ x) _) (hc.trans hcc)
  linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2.H1 := by
  rintro ⟨c₁,hc₁,hRoth⟩ ⟨C,c₂,e,hC,hc₂,he,hcore⟩
  let c := min (c₁/2) c₂
  let ε := min (1/12 : ℝ) e
  have hc : 0 < c := lt_min (by positivity) hc₂
  refine ⟨2+C,c,ε,by linarith,hc,lt_min (by norm_num) he,?_⟩
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hRoth,hcore,hlog] with N hR hcoreN hlogN
  change 1 ≤ log (N : ℝ) at hlogN
  intro S hS hlarge
  by_contra hno
  obtain ⟨B,hBS,U,hUS,hfree,hrob,hcover⟩ := peel (Nat.sqrt (N / (r 3 N + 1))) S
  have hBsub := hBS.trans hS
  have hbN : B.card ≤ N := by simpa using card_le_card hBsub
  have hb : B.card ≤ r 3 N := by
    apply card_le_r hBsub (free_of_no_step (by decide) ?_)
    rintro ⟨a,d,hd,h⟩
    apply hfree {a,a+d,a+2*d} _ ⟨a,d,hd,rfl⟩
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using (show a ∈ B ∧ a+d ∈ B ∧ a+2*d ∈ B from
      ⟨by simpa using h 0 (by decide),by simpa using h 1 (by decide),h 2 (by decide)⟩)
  have hU := hcoreN U (hUS.trans hS) hrob (by
    rintro ⟨a,d,hd,h⟩
    exact hno ⟨a,d,hd,fun i hi => hUS (h i hi)⟩)
  have hpiece := peeled_bound N B.card hb hbN c₁ _ hR
  have h1 := weaken_exp hlogN hc.le (min_le_left _ _) (min_le_left _ _ : ε ≤ 1/12)
  have h2 := weaken_exp hlogN hc.le (min_le_right _ _) (min_le_right _ _ : ε ≤ e)
  have h1' := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*(N : ℝ) by positivity)
  have h2' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C*(N : ℝ) by positivity)
  have hcover' := Nat.cast_le (α := ℝ) |>.mpr hcover
  push_cast at hcover' hpiece
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1
