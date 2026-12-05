import OMAStatements.S_wp_hadwiger_conjecture

-- Reduction wp-hadwiger-conjecture.R1 of Hadwiger conjecture
-- Credit: @goncalomsdias
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split by dimension. The case `n = 1` is proved here: a compact convex `K ⊆ ℝ¹` with nonempty
interior is a segment `[a, b]`, `a < b`; two copies scaled by `3/4` cover it, one smaller copy
cannot (it is too short), and `K` is the affine image `t ↦ a + (b - a) t` of `[0, 1]`.

* `H1`: the plane, `n = 2` (Levi's theorem, 1955: every planar convex body is covered by four
  smaller homothets, and three suffice unless it is a parallelogram).
* `H2`: all dimensions `n ≥ 3` (open: the Levi–Hadwiger–Gohberg–Markus covering conjecture).
-/

namespace OMA.R_wp_hadwiger_conjecture_R1

open OMA.S_wp_hadwiger_conjecture

/-- The plane case (Levi 1955). -/
def H1 : Prop :=
  ∀ K : Set (Fin 2 → ℝ), IsCompact K → Convex ℝ K → (interior K).Nonempty →
    CoveredBy K (2 ^ 2) ∧ (¬ CoveredBy K (2 ^ 2 - 1) ↔ IsParallelepiped K)

/-- Dimensions three and up (open). -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ K : Set (Fin n → ℝ), IsCompact K → Convex ℝ K →
    (interior K).Nonempty →
      CoveredBy K (2 ^ n) ∧ (¬ CoveredBy K (2 ^ n - 1) ↔ IsParallelepiped K)

/-- A compact convex set in `ℝ¹` with nonempty interior is a nondegenerate segment. -/
theorem segment_form (K : Set (Fin 1 → ℝ)) (hc : IsCompact K) (hv : Convex ℝ K)
    (hi : (interior K).Nonempty) :
    ∃ a b : ℝ, a < b ∧ K = {x | x 0 ∈ Set.Icc a b} := by
  set S : Set ℝ := (fun x : Fin 1 → ℝ => x 0) '' K with hS
  have hSc : IsCompact S := hc.image (continuous_apply 0)
  have hSv : Convex ℝ S := hv.linear_image (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)
  have hKne : K.Nonempty := hi.mono interior_subset
  have hSne : S.Nonempty := hKne.image _
  have hinj : ∀ x y : Fin 1 → ℝ, x 0 = y 0 → x = y := fun x y h => by
    funext i; rw [Subsingleton.elim i 0]; exact h
  have hKS : K = {x | x 0 ∈ S} := by
    ext x; constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩; rwa [hinj x y hyx.symm]
  have hSeq : S = Set.Icc (sInf S) (sSup S) := by
    apply Set.Subset.antisymm
    · intro t ht
      exact ⟨csInf_le hSc.bddBelow ht, le_csSup hSc.bddAbove ht⟩
    · exact hSv.ordConnected.out (hSc.sInf_mem hSne) (hSc.sSup_mem hSne)
  refine ⟨sInf S, sSup S, ?_, by rw [hKS, ← hSeq]⟩
  rcases (csInf_le hSc.bddBelow (hSc.sSup_mem hSne)).lt_or_eq with h | h
  · exact h
  · exfalso
    obtain ⟨z, hz⟩ := hi
    have hsub : K ⊆ {z} := by
      intro x hx
      have hx' : x 0 ∈ Set.Icc (sInf S) (sSup S) := hSeq ▸ (⟨x, hx, rfl⟩ : x 0 ∈ S)
      have hz' : z 0 ∈ Set.Icc (sInf S) (sSup S) :=
        hSeq ▸ (⟨z, interior_subset hz, rfl⟩ : z 0 ∈ S)
      exact hinj x z (by rw [h] at hx' hz'; linarith [hx'.1, hx'.2, hz'.1, hz'.2])
    have := interior_mono hsub hz
    rw [interior_singleton] at this
    exact this

/-- Two copies scaled by `3/4` cover a segment. -/
theorem covered_two (a b : ℝ) (hab : a < b) :
    CoveredBy {x : Fin 1 → ℝ | x 0 ∈ Set.Icc a b} 2 := by
  refine ⟨fun _ => 3 / 4, ![fun _ => a / 4, fun _ => b / 4], fun _ => by norm_num, ?_⟩
  rintro y ⟨hy1, hy2⟩
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc]
  by_cases hy : y 0 ≤ (3 * b + a) / 4
  · refine ⟨0, fun _ => (4 * y 0 - a) / 3, ⟨by linarith, by linarith⟩, ?_⟩
    funext i; rw [Subsingleton.elim i 0]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]; ring
  · refine ⟨1, fun _ => (4 * y 0 - b) / 3, ⟨by linarith, by linarith⟩, ?_⟩
    funext i; rw [Subsingleton.elim i 0]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- One smaller copy cannot cover a segment. -/
theorem not_covered_one (a b : ℝ) (hab : a < b) :
    ¬ CoveredBy {x : Fin 1 → ℝ | x 0 ∈ Set.Icc a b} 1 := by
  rintro ⟨s, v, hs, hcov⟩
  have ha : (fun _ : Fin 1 => a) ∈ {x : Fin 1 → ℝ | x 0 ∈ Set.Icc a b} := ⟨le_rfl, hab.le⟩
  have hb : (fun _ : Fin 1 => b) ∈ {x : Fin 1 → ℝ | x 0 ∈ Set.Icc a b} := ⟨hab.le, le_rfl⟩
  obtain ⟨i, xa, hxa, hea⟩ := Set.mem_iUnion.1 (hcov ha)
  obtain ⟨j, xb, hxb, heb⟩ := Set.mem_iUnion.1 (hcov hb)
  rw [Subsingleton.elim j i] at heb
  have ea := congrFun hea 0
  have eb := congrFun heb 0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ea eb
  have h1 := hxa.1; have h2 := hxb.2
  have hs0 := (hs i).1; have hs1 := (hs i).2
  nlinarith

/-- A segment is a parallelepiped. -/
theorem segment_parallelepiped (a b : ℝ) (hab : a < b) :
    IsParallelepiped {x : Fin 1 → ℝ | x 0 ∈ Set.Icc a b} := by
  have hne : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  refine ⟨(LinearEquiv.smulOfNeZero ℝ (Fin 1 → ℝ) (b - a) hne).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ (Fin 1 → ℝ) (fun _ => a)), ?_⟩
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_image, AffineEquiv.trans_apply,
    LinearEquiv.coe_toAffineEquiv, LinearEquiv.smulOfNeZero_apply, AffineEquiv.constVAdd_apply,
    vadd_eq_add, Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun _ => (y 0 - a) / (b - a), fun _ => ⟨?_, ?_⟩, ?_⟩
    · exact div_nonneg (by linarith) (by linarith)
    · rw [div_le_one (by linarith)]; linarith
    · funext i; rw [Subsingleton.elim i 0]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp; ring
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h0, h1⟩ := hx 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> nlinarith

/-- The case `n = 1`. -/
theorem case_one (K : Set (Fin 1 → ℝ)) (hc : IsCompact K) (hv : Convex ℝ K)
    (hi : (interior K).Nonempty) :
    CoveredBy K (2 ^ 1) ∧ (¬ CoveredBy K (2 ^ 1 - 1) ↔ IsParallelepiped K) := by
  obtain ⟨a, b, hab, rfl⟩ := segment_form K hc hv hi
  exact ⟨covered_two a b hab,
    iff_of_true (not_covered_one a b hab) (segment_parallelepiped a b hab)⟩

theorem main : H1 → H2 → type_of% @OMA.S_wp_hadwiger_conjecture.main := by
  intro h1 h2 n hn K hc hv hi
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n
    · exact case_one K hc hv hi
    · exact h1 K hc hv hi
  · exact h2 n h K hc hv hi

end OMA.R_wp_hadwiger_conjecture_R1
