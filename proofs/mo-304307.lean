import OMAStatements.S_mo_304307
import Mathlib

namespace OMA.S_mo_304307

private abbrev R3 := Fin 3 → ℝ

private def dot3 (u v : R3) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

private def cross (u v : R3) : R3 :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private def det3 (u v w : R3) : ℝ := dot3 u (cross v w)

private lemma dot3_sub_right (u v w : R3) : dot3 u (v - w) = dot3 u v - dot3 u w := by
  unfold dot3; simp; ring

private lemma dot3_smul_right (u v : R3) (s : ℝ) : dot3 u (s • v) = s * dot3 u v := by
  unfold dot3; simp; ring

private lemma dot3_cross_eq_zero_left (u v : R3) : dot3 u (cross u v) = 0 := by
  unfold dot3 cross; simp; ring

private lemma dot3_cross_eq_zero_right (u v : R3) : dot3 v (cross u v) = 0 := by
  unfold dot3 cross; simp; ring

private lemma cross_eq_zero_iff (u v : R3) :
    cross u v = 0 ↔
      u 1 * v 2 - u 2 * v 1 = 0 ∧ u 2 * v 0 - u 0 * v 2 = 0 ∧ u 0 * v 1 - u 1 * v 0 = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [cross] using congrFun h 0
    · simpa [cross] using congrFun h 1
    · simpa [cross] using congrFun h 2
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i <;> simp [cross, h0, h1, h2]

private lemma smul_of_cross_eq_zero {u v : R3} (hu : u ≠ 0) (hc : cross u v = 0) :
    ∃ s : ℝ, v = s • u := by
  obtain ⟨h0, h1, h2⟩ := (cross_eq_zero_iff u v).mp hc
  by_cases hu0 : u 0 ≠ 0
  · refine ⟨v 0 / u 0, ?_⟩
    funext i; fin_cases i <;> simp <;> field_simp
    · linear_combination h2
    · linear_combination -h1
  · push Not at hu0
    by_cases hu1 : u 1 ≠ 0
    · refine ⟨v 1 / u 1, ?_⟩
      funext i; fin_cases i <;> simp <;> field_simp
      · linear_combination -h2
      · linear_combination h0
    · push Not at hu1
      have hu2 : u 2 ≠ 0 := by
        intro h
        apply hu
        funext i; fin_cases i <;> assumption
      refine ⟨v 2 / u 2, ?_⟩
      funext i; fin_cases i <;> simp <;> field_simp
      · linear_combination h1
      · linear_combination -h0

private lemma prop_of_two_orth {n1 n2 w : R3}
    (h1 : dot3 n1 w = 0) (h2 : dot3 n2 w = 0) (i j : Fin 3) :
    cross n1 n2 i * w j = w i * cross n1 n2 j := by
  unfold dot3 at h1 h2
  fin_cases i <;> fin_cases j <;> simp [cross]
  · ring
  · linear_combination n2 2 * h1 - n1 2 * h2
  · linear_combination -n2 1 * h1 + n1 1 * h2
  · linear_combination -n2 2 * h1 + n1 2 * h2
  · ring
  · linear_combination n2 0 * h1 - n1 0 * h2
  · linear_combination n2 1 * h1 - n1 1 * h2
  · linear_combination -n2 0 * h1 + n1 0 * h2
  · ring

private lemma mem_span_of_two_planes {n1 n2 p q v : R3} {c1 c2 t : ℝ}
    (hcr : cross n1 n2 ≠ 0) (hpq : q ≠ p)
    (hp1 : dot3 n1 p = c1) (hq1 : dot3 n1 q = c1)
    (hp2 : dot3 n2 p = c2) (hq2 : dot3 n2 q = c2)
    (hv1 : dot3 n1 v = c1 * t) (hv2 : dot3 n2 v = c2 * t) :
    ∃ a b : ℝ, v = a • p + b • q := by
  have hi : ∃ i : Fin 3, cross n1 n2 i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hcr (funext hall)
  obtain ⟨i, hui⟩ := hi
  have hd1 : dot3 n1 (q - p) = 0 := by rw [dot3_sub_right, hq1, hp1, sub_self]
  have hd2 : dot3 n2 (q - p) = 0 := by rw [dot3_sub_right, hq2, hp2, sub_self]
  have hw1 : dot3 n1 (v - t • p) = 0 := by
    rw [dot3_sub_right, dot3_smul_right, hv1, hp1]; ring
  have hw2 : dot3 n2 (v - t • p) = 0 := by
    rw [dot3_sub_right, dot3_smul_right, hv2, hp2]; ring
  have hqi : (q - p) i ≠ 0 := by
    intro h0
    apply hpq
    apply sub_eq_zero.mp
    funext j
    have := prop_of_two_orth hd1 hd2 i j
    rw [h0, zero_mul] at this
    exact (mul_eq_zero.mp this).resolve_left hui
  let s : ℝ := (v - t • p) i / (q - p) i
  have hs : (q - p) i * s = (v - t • p) i := mul_div_cancel₀ _ hqi
  have hvec : v - t • p = s • (q - p) := by
    funext j
    have h1 := prop_of_two_orth hd1 hd2 i j
    have h2 := prop_of_two_orth hw1 hw2 i j
    have h3 : (cross n1 n2 i * (q - p) i) * ((v - t • p) j - s * (q - p) j) = 0 := by
      linear_combination (q - p) i * h2 - (v - t • p) i * h1 -
        cross n1 n2 i * (q - p) j * hs
    have h4 := (mul_eq_zero.mp h3).resolve_left (mul_ne_zero hui hqi)
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  refine ⟨t - s, s, ?_⟩
  funext j
  have hj := congrFun hvec j
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hj ⊢
  linarith

private lemma mem_span_pair_of_det3_zero {p q w : R3}
    (hcr : cross p q ≠ 0) (hdet : dot3 (cross p q) w = 0) :
    ∃ a b : ℝ, w = a • p + b • q := by
  unfold dot3 cross at hdet
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdet
  by_cases h0 : cross p q 0 ≠ 0
  · have h0' : p 1 * q 2 - p 2 * q 1 ≠ 0 := by simpa [cross] using h0
    let α : ℝ := (w 1 * q 2 - w 2 * q 1) / (p 1 * q 2 - p 2 * q 1)
    let β : ℝ := (p 1 * w 2 - p 2 * w 1) / (p 1 * q 2 - p 2 * q 1)
    have hα : (p 1 * q 2 - p 2 * q 1) * α = w 1 * q 2 - w 2 * q 1 := mul_div_cancel₀ _ h0'
    have hβ : (p 1 * q 2 - p 2 * q 1) * β = p 1 * w 2 - p 2 * w 1 := mul_div_cancel₀ _ h0'
    refine ⟨α, β, ?_⟩
    funext i
    apply mul_left_cancel₀ h0'
    fin_cases i
    · change (p 1 * q 2 - p 2 * q 1) * w 0 = (p 1 * q 2 - p 2 * q 1) * (α * p 0 + β * q 0)
      linear_combination hdet - p 0 * hα - q 0 * hβ
    · change (p 1 * q 2 - p 2 * q 1) * w 1 = (p 1 * q 2 - p 2 * q 1) * (α * p 1 + β * q 1)
      linear_combination -p 1 * hα - q 1 * hβ
    · change (p 1 * q 2 - p 2 * q 1) * w 2 = (p 1 * q 2 - p 2 * q 1) * (α * p 2 + β * q 2)
      linear_combination -p 2 * hα - q 2 * hβ
  · push Not at h0
    by_cases h1 : cross p q 1 ≠ 0
    · have h1' : p 2 * q 0 - p 0 * q 2 ≠ 0 := by simpa [cross] using h1
      let α : ℝ := (w 2 * q 0 - w 0 * q 2) / (p 2 * q 0 - p 0 * q 2)
      let β : ℝ := (p 2 * w 0 - p 0 * w 2) / (p 2 * q 0 - p 0 * q 2)
      have hα : (p 2 * q 0 - p 0 * q 2) * α = w 2 * q 0 - w 0 * q 2 := mul_div_cancel₀ _ h1'
      have hβ : (p 2 * q 0 - p 0 * q 2) * β = p 2 * w 0 - p 0 * w 2 := mul_div_cancel₀ _ h1'
      refine ⟨α, β, ?_⟩
      funext i
      apply mul_left_cancel₀ h1'
      fin_cases i
      · change (p 2 * q 0 - p 0 * q 2) * w 0 = (p 2 * q 0 - p 0 * q 2) * (α * p 0 + β * q 0)
        linear_combination -p 0 * hα - q 0 * hβ
      · change (p 2 * q 0 - p 0 * q 2) * w 1 = (p 2 * q 0 - p 0 * q 2) * (α * p 1 + β * q 1)
        linear_combination hdet - p 1 * hα - q 1 * hβ
      · change (p 2 * q 0 - p 0 * q 2) * w 2 = (p 2 * q 0 - p 0 * q 2) * (α * p 2 + β * q 2)
        linear_combination -p 2 * hα - q 2 * hβ
    · push Not at h1
      have h2 : cross p q 2 ≠ 0 := by
        intro hc2
        exact hcr (funext fun i => by fin_cases i <;> assumption)
      have h2' : p 0 * q 1 - p 1 * q 0 ≠ 0 := by simpa [cross] using h2
      let α : ℝ := (w 0 * q 1 - w 1 * q 0) / (p 0 * q 1 - p 1 * q 0)
      let β : ℝ := (p 0 * w 1 - p 1 * w 0) / (p 0 * q 1 - p 1 * q 0)
      have hα : (p 0 * q 1 - p 1 * q 0) * α = w 0 * q 1 - w 1 * q 0 := mul_div_cancel₀ _ h2'
      have hβ : (p 0 * q 1 - p 1 * q 0) * β = p 0 * w 1 - p 1 * w 0 := mul_div_cancel₀ _ h2'
      refine ⟨α, β, ?_⟩
      funext i
      apply mul_left_cancel₀ h2'
      fin_cases i
      · change (p 0 * q 1 - p 1 * q 0) * w 0 = (p 0 * q 1 - p 1 * q 0) * (α * p 0 + β * q 0)
        linear_combination -p 0 * hα - q 0 * hβ
      · change (p 0 * q 1 - p 1 * q 0) * w 1 = (p 0 * q 1 - p 1 * q 0) * (α * p 1 + β * q 1)
        linear_combination -p 1 * hα - q 1 * hβ
      · change (p 0 * q 1 - p 1 * q 0) * w 2 = (p 0 * q 1 - p 1 * q 0) * (α * p 2 + β * q 2)
        linear_combination hdet - p 2 * hα - q 2 * hβ

private lemma not_collinear_three_unit {n : ℕ}
    {P Q R : EuclideanSpace ℝ (Fin (n + 1))}
    (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (hR : ‖R‖ = 1)
    (hPQ : P ≠ Q) (hQR : Q ≠ R) (hRP : R ≠ P)
    (s : ℝ) (hcol : R - P = s • (Q - P)) : False := by
  have h1 : ‖P + (Q - P)‖ ^ 2 = 1 := by simp [hQ]
  rw [norm_add_sq_real, hP] at h1
  have h2 : ‖P + s • (Q - P)‖ ^ 2 = 1 := by
    have : P + s • (Q - P) = R := by rw [← hcol]; abel
    rw [this, hR]; norm_num
  rw [norm_add_sq_real, hP, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs] at h2
  have hsq : (s ^ 2 - s) * ‖Q - P‖ ^ 2 = 0 := by linear_combination h2 - s * h1
  have hne : ‖Q - P‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hPQ.symm)
  have hs : s = 0 ∨ s = 1 := by
    have h0 : s ^ 2 - s = 0 := (mul_eq_zero.mp hsq).resolve_right (pow_ne_zero 2 hne)
    have hfac : s * (s - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hs0 | hs1
    · exact Or.inl hs0
    · exact Or.inr (by linarith)
  rcases hs with rfl | rfl
  · simp at hcol
    exact hRP (sub_eq_zero.mp hcol)
  · simp at hcol
    have : R = Q := by
      have := congrArg (· + P) hcol
      simpa using this
    exact hQR this.symm

private lemma mem_affineSpan_three {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P Q R X : E} (hX : X ∈ affineSpan ℝ ({P, Q, R} : Set E)) :
    ∃ s t : ℝ, X = (1 - s - t) • P + s • Q + t • R := by
  let S : AffineSubspace ℝ E := AffineSubspace.mk' P (Submodule.span ℝ ({Q - P, R - P} : Set E))
  have hle : affineSpan ℝ ({P, Q, R} : Set E) ≤ S := by
    rw [affineSpan_le]
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    change y -ᵥ P ∈ Submodule.span ℝ ({Q - P, R - P} : Set E)
    rcases hy with rfl | rfl | rfl
    · simp
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  have hXS : X ∈ S := hle hX
  change X -ᵥ P ∈ Submodule.span ℝ ({Q - P, R - P} : Set E) at hXS
  rw [vsub_eq_sub, Submodule.mem_span_pair] at hXS
  rcases hXS with ⟨s, t, hst⟩
  refine ⟨s, t, ?_⟩
  have h1 : X = P + (s • (Q - P) + t • (R - P)) := by rw [hst]; abel
  rw [h1, smul_sub, smul_sub, sub_smul, sub_smul, one_smul]
  abel

private lemma plane_normal_eq (p q r w : R3) (s t : ℝ)
    (hw : w = (1 - s - t) • p + s • q + t • r) :
    dot3 (cross (q - p) (r - p)) w = dot3 (cross (q - p) (r - p)) p := by
  rw [hw]
  unfold dot3 cross
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem w_main : ∀ (n : ℕ) (A B C D E F X Y Z : EuclideanSpace ℝ (Fin (n + 1))),
    ‖A‖ = 1 → ‖B‖ = 1 → ‖C‖ = 1 → LinearIndependent ℝ ![A, B, C] →
    ‖D‖ = 1 → ‖E‖ = 1 → ‖F‖ = 1 →
    D ∈ Submodule.span ℝ {B, C} → E ∈ Submodule.span ℝ {C, A} → F ∈ Submodule.span ℝ {A, B} →
    A ≠ E → E ≠ F → F ≠ A → B ≠ F → F ≠ D → D ≠ B → C ≠ D → D ≠ E → E ≠ C →
    ‖X‖ = 1 → ‖Y‖ = 1 → ‖Z‖ = 1 →
    X ∈ affineSpan ℝ {B, F, D} → X ∈ affineSpan ℝ {C, D, E} → X ≠ D → X ≠ -D →
    Y ∈ affineSpan ℝ {C, D, E} → Y ∈ affineSpan ℝ {A, E, F} → Y ≠ E → Y ≠ -E →
    Z ∈ affineSpan ℝ {A, E, F} → Z ∈ affineSpan ℝ {B, F, D} → Z ≠ F → Z ≠ -F →
    ∃ P : EuclideanSpace ℝ (Fin (n + 1)), ‖P‖ = 1 ∧ P ∈ Submodule.span ℝ {D, X} ∧
      P ∈ Submodule.span ℝ {E, Y} ∧ P ∈ Submodule.span ℝ {F, Z} := by
  intro n A B C D E F X Y Z hA hB hC hLI hD hE hF hDsp hEsp hFsp
    hAE hEF hFA hBF hFD hDB hCD hDE hEC hX hY hZ
    hX1 hX2 hXD hXnD hY1 hY2 hYE hYnE hZ1 hZ2 hZF hZnF
  let ι : R3 →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    { toFun := fun u => u 0 • A + u 1 • B + u 2 • C
      map_add' := fun u v => by simp [add_smul]; abel
      map_smul' := fun r u => by simp [smul_add, mul_smul] }
  have hι_inj : Function.Injective ι := by
    intro u v huv
    have h0 : ∑ i : Fin 3, (u i - v i) • ![A, B, C] i = 0 := by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        sub_smul]
      have hsub : ι u - ι v = 0 := sub_eq_zero.mpr huv
      dsimp [ι] at hsub
      rw [← hsub]
      abel
    have hzero := Fintype.linearIndependent_iff.mp hLI (fun i => u i - v i) h0
    funext i
    exact sub_eq_zero.mp (hzero i)
  let a : R3 := ![1, 0, 0]
  let b : R3 := ![0, 1, 0]
  let c : R3 := ![0, 0, 1]
  have ha_eq : ι a = A := by simp [ι, a]
  have hb_eq : ι b = B := by simp [ι, b]
  have hc_eq : ι c = C := by simp [ι, c]
  have hAB : A ≠ B := fun h => by
    have hab : a = b := hι_inj (ha_eq.trans (h.trans hb_eq.symm))
    have := congrFun hab 0; simp [a, b] at this
  have hBC : B ≠ C := fun h => by
    have hbc : b = c := hι_inj (hb_eq.trans (h.trans hc_eq.symm))
    have := congrFun hbc 1; simp [b, c] at this
  have hCA : C ≠ A := fun h => by
    have hca : c = a := hι_inj (hc_eq.trans (h.trans ha_eq.symm))
    have := congrFun hca 2; simp [c, a] at this
  obtain ⟨d1, d2, hd_eq'⟩ := Submodule.mem_span_pair.mp hDsp
  obtain ⟨e2, e0, he_eq'⟩ := Submodule.mem_span_pair.mp hEsp
  obtain ⟨f0, f1, hf_eq'⟩ := Submodule.mem_span_pair.mp hFsp
  let d : R3 := ![0, d1, d2]
  let e : R3 := ![e0, 0, e2]
  let f : R3 := ![f0, f1, 0]
  have hd_eq : ι d = D := by simp [ι, d, hd_eq']
  have he_eq : ι e = E := by simp [ι, e, ← he_eq', add_comm]
  have hf_eq : ι f = F := by simp [ι, f, hf_eq']
  obtain ⟨sx1, tx1, hX1'⟩ := mem_affineSpan_three hX1
  obtain ⟨sx2, tx2, hX2'⟩ := mem_affineSpan_three hX2
  obtain ⟨sy1, ty1, hY1'⟩ := mem_affineSpan_three hY1
  obtain ⟨sy2, ty2, hY2'⟩ := mem_affineSpan_three hY2
  obtain ⟨sz1, tz1, hZ1'⟩ := mem_affineSpan_three hZ1
  obtain ⟨sz2, tz2, hZ2'⟩ := mem_affineSpan_three hZ2
  let x : R3 := (1 - sx1 - tx1) • b + sx1 • f + tx1 • d
  let y : R3 := (1 - sy1 - ty1) • c + sy1 • d + ty1 • e
  let z : R3 := (1 - sz1 - tz1) • a + sz1 • e + tz1 • f
  have hx_eq : ι x = X := by
    simp only [x, map_add, map_smul, hb_eq, hf_eq, hd_eq]; exact hX1'.symm
  have hy_eq : ι y = Y := by
    simp only [y, map_add, map_smul, hc_eq, hd_eq, he_eq]; exact hY1'.symm
  have hz_eq : ι z = Z := by
    simp only [z, map_add, map_smul, ha_eq, he_eq, hf_eq]; exact hZ1'.symm
  have hx_eq2 : x = (1 - sx2 - tx2) • c + sx2 • d + tx2 • e := by
    apply hι_inj
    simp only [hx_eq, map_add, map_smul, hc_eq, hd_eq, he_eq]
    exact hX2'
  have hy_eq2 : y = (1 - sy2 - ty2) • a + sy2 • e + ty2 • f := by
    apply hι_inj
    simp only [hy_eq, map_add, map_smul, ha_eq, he_eq, hf_eq]
    exact hY2'
  have hz_eq2 : z = (1 - sz2 - tz2) • b + sz2 • f + tz2 • d := by
    apply hι_inj
    simp only [hz_eq, map_add, map_smul, hb_eq, hf_eq, hd_eq]
    exact hZ2'
  let nA : R3 := cross (e - a) (f - a)
  let cA : ℝ := dot3 nA a
  let nB : R3 := cross (f - b) (d - b)
  let cB : ℝ := dot3 nB b
  let nC : R3 := cross (d - c) (e - c)
  let cC : ℝ := dot3 nC c
  have hAe : dot3 nA e = cA := by
    have := plane_normal_eq a e f e 1 0 (by simp)
    simpa [nA, cA] using this
  have hAf : dot3 nA f = cA := by
    have := plane_normal_eq a e f f 0 1 (by simp)
    simpa [nA, cA] using this
  have hAy : dot3 nA y = cA := plane_normal_eq a e f y sy2 ty2 hy_eq2
  have hAz : dot3 nA z = cA := plane_normal_eq a e f z sz1 tz1 rfl
  have hBf : dot3 nB f = cB := by
    have := plane_normal_eq b f d f 1 0 (by simp)
    simpa [nB, cB] using this
  have hBd : dot3 nB d = cB := by
    have := plane_normal_eq b f d d 0 1 (by simp)
    simpa [nB, cB] using this
  have hBx : dot3 nB x = cB := plane_normal_eq b f d x sx1 tx1 rfl
  have hBz : dot3 nB z = cB := plane_normal_eq b f d z sz2 tz2 hz_eq2
  have hCd : dot3 nC d = cC := by
    have := plane_normal_eq c d e d 1 0 (by simp)
    simpa [nC, cC] using this
  have hCe : dot3 nC e = cC := by
    have := plane_normal_eq c d e e 0 1 (by simp)
    simpa [nC, cC] using this
  have hCx : dot3 nC x = cC := plane_normal_eq c d e x sx2 tx2 hx_eq2
  have hCy : dot3 nC y = cC := plane_normal_eq c d e y sy1 ty1 rfl
  have hnA_ne : nA ≠ 0 := by
    intro h0
    have hea : e - a ≠ 0 := fun h => hAE (by rw [← ha_eq, ← he_eq, sub_eq_zero.mp h])
    obtain ⟨s, hs⟩ := smul_of_cross_eq_zero hea h0
    have hcol : F - A = s • (E - A) := by
      have := congrArg ι hs
      simpa [map_sub, map_smul, ha_eq, he_eq, hf_eq] using this
    exact not_collinear_three_unit hA hE hF hAE hEF hFA s hcol
  have hnB_ne : nB ≠ 0 := by
    intro h0
    have hfb : f - b ≠ 0 := fun h => hBF (by rw [← hb_eq, ← hf_eq, sub_eq_zero.mp h])
    obtain ⟨s, hs⟩ := smul_of_cross_eq_zero hfb h0
    have hcol : D - B = s • (F - B) := by
      have := congrArg ι hs
      simpa [map_sub, map_smul, hb_eq, hf_eq, hd_eq] using this
    exact not_collinear_three_unit hB hF hD hBF hFD hDB s hcol
  have hnC_ne : nC ≠ 0 := by
    intro h0
    have hdc : d - c ≠ 0 := fun h => hCD (by rw [← hc_eq, ← hd_eq, sub_eq_zero.mp h])
    obtain ⟨s, hs⟩ := smul_of_cross_eq_zero hdc h0
    have hcol : E - C = s • (D - C) := by
      have := congrArg ι hs
      simpa [map_sub, map_smul, hc_eq, hd_eq, he_eq] using this
    exact not_collinear_three_unit hC hD hE hCD hDE hEC s hcol
  have hcross_ne_of_unit : ∀ (p q : R3), ‖ι p‖ = 1 → ‖ι q‖ = 1 → ι q ≠ ι p → ι q ≠ -ι p →
      cross p q ≠ 0 := by
    intro p q hp hq h1 h2 hcr
    have hp0 : p ≠ 0 := fun h => by rw [h, map_zero, norm_zero] at hp; norm_num at hp
    obtain ⟨s, hs⟩ := smul_of_cross_eq_zero hp0 hcr
    have hiq : ι q = s • ι p := by rw [hs, map_smul]
    have hnorm : |s| = 1 := by
      have := congrArg (fun v => ‖v‖) hiq
      rw [hq, norm_smul, hp, mul_one, Real.norm_eq_abs] at this
      exact this.symm
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hnorm with rfl | rfl
    · exact h1 (by simpa using hiq)
    · exact h2 (by simpa using hiq)
  have hcrDX : cross d x ≠ 0 := hcross_ne_of_unit d x (by rw [hd_eq]; exact hD)
    (by rw [hx_eq]; exact hX) (by rw [hd_eq, hx_eq]; exact hXD) (by rw [hd_eq, hx_eq]; exact hXnD)
  have hcrEY : cross e y ≠ 0 := hcross_ne_of_unit e y (by rw [he_eq]; exact hE)
    (by rw [hy_eq]; exact hY) (by rw [he_eq, hy_eq]; exact hYE) (by rw [he_eq, hy_eq]; exact hYnE)
  have hcrFZ : cross f z ≠ 0 := hcross_ne_of_unit f z (by rw [hf_eq]; exact hF)
    (by rw [hz_eq]; exact hZ) (by rw [hf_eq, hz_eq]; exact hZF) (by rw [hf_eq, hz_eq]; exact hZnF)
  have finish : ∀ v : R3, v ≠ 0 →
      (∃ α β : ℝ, v = α • d + β • x) →
      (∃ α β : ℝ, v = α • e + β • y) →
      (∃ α β : ℝ, v = α • f + β • z) →
      ∃ P : EuclideanSpace ℝ (Fin (n + 1)), ‖P‖ = 1 ∧ P ∈ Submodule.span ℝ {D, X} ∧
        P ∈ Submodule.span ℝ {E, Y} ∧ P ∈ Submodule.span ℝ {F, Z} := by
    intro v hv ⟨a1, b1, h1⟩ ⟨a2, b2, h2⟩ ⟨a3, b3, h3⟩
    have hιv : ι v ≠ 0 := fun h => hv (hι_inj (by rw [h, map_zero]))
    have hn : ‖ι v‖ ≠ 0 := norm_ne_zero_iff.mpr hιv
    refine ⟨‖ι v‖⁻¹ • ι v, ?_, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn]
    · apply Submodule.smul_mem
      rw [h1, map_add, map_smul, map_smul, hd_eq, hx_eq]
      exact Submodule.mem_span_pair.mpr ⟨a1, b1, rfl⟩
    · apply Submodule.smul_mem
      rw [h2, map_add, map_smul, map_smul, he_eq, hy_eq]
      exact Submodule.mem_span_pair.mpr ⟨a2, b2, rfl⟩
    · apply Submodule.smul_mem
      rw [h3, map_add, map_smul, map_smul, hf_eq, hz_eq]
      exact Submodule.mem_span_pair.mpr ⟨a3, b3, rfl⟩
  have hcoplanar : ∀ (k : Fin 3) (w0 : R3), w0 ≠ 0 →
      d k = 0 → x k = 0 → e k = 0 → y k = 0 → f k = 0 → z k = 0 → w0 k = 0 →
      ∃ P : EuclideanSpace ℝ (Fin (n + 1)), ‖P‖ = 1 ∧ P ∈ Submodule.span ℝ {D, X} ∧
        P ∈ Submodule.span ℝ {E, Y} ∧ P ∈ Submodule.span ℝ {F, Z} := by
    intro k w0 hw0 hdk hxk hek hyk hfk hzk hw0k
    have hdet0 : ∀ p q : R3, p k = 0 → q k = 0 → dot3 (cross p q) w0 = 0 := by
      intro p q hpk hqk
      fin_cases k
      · have hp0 : p 0 = 0 := hpk
        have hq0 : q 0 = 0 := hqk
        have hw00 : w0 0 = 0 := hw0k
        unfold dot3 cross; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [hp0, hq0, hw00]; ring
      · have hp1 : p 1 = 0 := hpk
        have hq1 : q 1 = 0 := hqk
        have hw01 : w0 1 = 0 := hw0k
        unfold dot3 cross; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [hp1, hq1, hw01]; ring
      · have hp2 : p 2 = 0 := hpk
        have hq2 : q 2 = 0 := hqk
        have hw02 : w0 2 = 0 := hw0k
        unfold dot3 cross; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [hp2, hq2, hw02]; ring
    exact finish w0 hw0
      (mem_span_pair_of_det3_zero hcrDX (hdet0 d x hdk hxk))
      (mem_span_pair_of_det3_zero hcrEY (hdet0 e y hek hyk))
      (mem_span_pair_of_det3_zero hcrFZ (hdet0 f z hfk hzk))
  by_cases hBC_cr : cross nB nC = 0
  · obtain ⟨s, hs⟩ := smul_of_cross_eq_zero hnB_ne hBC_cr
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs; exact hnC_ne hs
    have hcc : cC = s * cB := by
      calc cC = dot3 nC d := hCd.symm
      _ = s * dot3 nB d := by rw [hs]; unfold dot3; simp; ring
      _ = s * cB := by rw [hBd]
    have hBc : dot3 nB c = cB := by
      have : s * dot3 nB c = s * cB := by
        calc s * dot3 nB c = dot3 nC c := by rw [hs]; unfold dot3; simp; ring
        _ = cC := rfl
        _ = s * cB := hcc
      exact mul_left_cancel₀ hs0 this
    have hBe : dot3 nB e = cB := by
      have : s * dot3 nB e = s * cB := by
        calc s * dot3 nB e = dot3 nC e := by rw [hs]; unfold dot3; simp; ring
        _ = cC := hCe
        _ = s * cB := hcc
      exact mul_left_cancel₀ hs0 this
    have hBy : dot3 nB y = cB := by
      have : s * dot3 nB y = s * cB := by
        calc s * dot3 nB y = dot3 nC y := by rw [hs]; unfold dot3; simp; ring
        _ = cC := hCy
        _ = s * cB := hcc
      exact mul_left_cancel₀ hs0 this
    have hnB1 : nB 1 = cB := by
      have h : dot3 nB b = cB := rfl
      unfold dot3 at h; simpa [b] using h
    have hnB2 : nB 2 = cB := by
      unfold dot3 at hBc; simpa [c] using hBc
    have hcB0 : cB = 0 := by
      by_contra hcB_ne
      have hd12 : d1 + d2 = 1 := by
        have hBd' : nB 1 * d1 + nB 2 * d2 = cB := by unfold dot3 at hBd; simpa [d] using hBd
        rw [hnB1, hnB2] at hBd'
        have : (d1 + d2 - 1) * cB = 0 := by linarith
        linarith [(mul_eq_zero.mp this).resolve_right hcB_ne]
      have hcol : D - B = d2 • (C - B) := by
        have h1 : D = d1 • B + d2 • C := hd_eq'.symm
        have hd1 : d1 = 1 - d2 := by linarith
        rw [h1, hd1, sub_smul, one_smul, smul_sub]
        abel
      exact not_collinear_three_unit hB hC hD hBC hCD hDB d2 hcol
    rw [hcB0] at hnB1 hnB2 hBf hBd hBx hBz hBe hBy
    have hnB0 : nB 0 ≠ 0 := by
      intro h0
      apply hnB_ne
      funext i; fin_cases i <;> assumption
    have hzero0 : ∀ u : R3, dot3 nB u = 0 → u 0 = 0 := by
      intro u hu
      unfold dot3 at hu
      rw [hnB1, hnB2] at hu
      have : nB 0 * u 0 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hnB0
    exact hcoplanar 0 b (by intro h; have := congrFun h 1; simp [b] at this)
      (hzero0 d hBd) (hzero0 x hBx) (hzero0 e hBe) (hzero0 y hBy)
      (hzero0 f hBf) (hzero0 z hBz) (by simp [b])
  by_cases hCA_cr : cross nC nA = 0
  · obtain ⟨s, hs⟩ := smul_of_cross_eq_zero hnC_ne hCA_cr
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs; exact hnA_ne hs
    have hca : cA = s * cC := by
      calc cA = dot3 nA e := hAe.symm
      _ = s * dot3 nC e := by rw [hs]; unfold dot3; simp; ring
      _ = s * cC := by rw [hCe]
    have hCa : dot3 nC a = cC := by
      have : s * dot3 nC a = s * cC := by
        calc s * dot3 nC a = dot3 nA a := by rw [hs]; unfold dot3; simp; ring
        _ = cA := rfl
        _ = s * cC := hca
      exact mul_left_cancel₀ hs0 this
    have hCf : dot3 nC f = cC := by
      have : s * dot3 nC f = s * cC := by
        calc s * dot3 nC f = dot3 nA f := by rw [hs]; unfold dot3; simp; ring
        _ = cA := hAf
        _ = s * cC := hca
      exact mul_left_cancel₀ hs0 this
    have hCz : dot3 nC z = cC := by
      have : s * dot3 nC z = s * cC := by
        calc s * dot3 nC z = dot3 nA z := by rw [hs]; unfold dot3; simp; ring
        _ = cA := hAz
        _ = s * cC := hca
      exact mul_left_cancel₀ hs0 this
    have hnC2 : nC 2 = cC := by
      have h : dot3 nC c = cC := rfl
      unfold dot3 at h; simpa [c] using h
    have hnC0 : nC 0 = cC := by
      unfold dot3 at hCa; simpa [a] using hCa
    have hcC0 : cC = 0 := by
      by_contra hcC_ne
      have he02 : e0 + e2 = 1 := by
        have hCe' : nC 0 * e0 + nC 2 * e2 = cC := by unfold dot3 at hCe; simpa [e] using hCe
        rw [hnC0, hnC2] at hCe'
        have : (e0 + e2 - 1) * cC = 0 := by linarith
        linarith [(mul_eq_zero.mp this).resolve_right hcC_ne]
      have hcol : E - C = e0 • (A - C) := by
        have h1 : E = e2 • C + e0 • A := he_eq'.symm
        have he2 : e2 = 1 - e0 := by linarith
        rw [h1, he2, sub_smul, one_smul, smul_sub]
        abel
      exact not_collinear_three_unit hC hA hE hCA hAE hEC e0 hcol
    rw [hcC0] at hnC0 hnC2 hCd hCe hCx hCy hCf hCz
    have hnC1 : nC 1 ≠ 0 := by
      intro h1
      apply hnC_ne
      funext i; fin_cases i <;> assumption
    have hzero1 : ∀ u : R3, dot3 nC u = 0 → u 1 = 0 := by
      intro u hu
      unfold dot3 at hu
      rw [hnC0, hnC2] at hu
      have : nC 1 * u 1 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hnC1
    exact hcoplanar 1 c (by intro h; have := congrFun h 2; simp [c] at this)
      (hzero1 d hCd) (hzero1 x hCx) (hzero1 e hCe) (hzero1 y hCy)
      (hzero1 f hCf) (hzero1 z hCz) (by simp [c])
  by_cases hAB_cr : cross nA nB = 0
  · obtain ⟨s, hs⟩ := smul_of_cross_eq_zero hnA_ne hAB_cr
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs; exact hnB_ne hs
    have hcb : cB = s * cA := by
      calc cB = dot3 nB f := hBf.symm
      _ = s * dot3 nA f := by rw [hs]; unfold dot3; simp; ring
      _ = s * cA := by rw [hAf]
    have hAb : dot3 nA b = cA := by
      have : s * dot3 nA b = s * cA := by
        calc s * dot3 nA b = dot3 nB b := by rw [hs]; unfold dot3; simp; ring
        _ = cB := rfl
        _ = s * cA := hcb
      exact mul_left_cancel₀ hs0 this
    have hAd : dot3 nA d = cA := by
      have : s * dot3 nA d = s * cA := by
        calc s * dot3 nA d = dot3 nB d := by rw [hs]; unfold dot3; simp; ring
        _ = cB := hBd
        _ = s * cA := hcb
      exact mul_left_cancel₀ hs0 this
    have hAx : dot3 nA x = cA := by
      have : s * dot3 nA x = s * cA := by
        calc s * dot3 nA x = dot3 nB x := by rw [hs]; unfold dot3; simp; ring
        _ = cB := hBx
        _ = s * cA := hcb
      exact mul_left_cancel₀ hs0 this
    have hnA0 : nA 0 = cA := by
      have h : dot3 nA a = cA := rfl
      unfold dot3 at h; simpa [a] using h
    have hnA1 : nA 1 = cA := by
      unfold dot3 at hAb; simpa [b] using hAb
    have hcA0 : cA = 0 := by
      by_contra hcA_ne
      have hf01 : f0 + f1 = 1 := by
        have hAf' : nA 0 * f0 + nA 1 * f1 = cA := by unfold dot3 at hAf; simpa [f] using hAf
        rw [hnA0, hnA1] at hAf'
        have : (f0 + f1 - 1) * cA = 0 := by linarith
        linarith [(mul_eq_zero.mp this).resolve_right hcA_ne]
      have hcol : F - A = f1 • (B - A) := by
        have h1 : F = f0 • A + f1 • B := hf_eq'.symm
        have hf0 : f0 = 1 - f1 := by linarith
        rw [h1, hf0, sub_smul, one_smul, smul_sub]
        abel
      exact not_collinear_three_unit hA hB hF hAB hBF hFA f1 hcol
    rw [hcA0] at hnA0 hnA1 hAe hAf hAy hAz hAd hAx
    have hnA2 : nA 2 ≠ 0 := by
      intro h2
      apply hnA_ne
      funext i; fin_cases i <;> assumption
    have hzero2 : ∀ u : R3, dot3 nA u = 0 → u 2 = 0 := by
      intro u hu
      unfold dot3 at hu
      rw [hnA0, hnA1] at hu
      have : nA 2 * u 2 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hnA2
    exact hcoplanar 2 a (by intro h; have := congrFun h 0; simp [a] at this)
      (hzero2 d hAd) (hzero2 x hAx) (hzero2 e hAe) (hzero2 y hAy)
      (hzero2 f hAf) (hzero2 z hAz) (by simp [a])
  have hxd : x ≠ d := fun h => hXD (by rw [← hx_eq, ← hd_eq, h])
  have hye : y ≠ e := fun h => hYE (by rw [← hy_eq, ← he_eq, h])
  have hzf : z ≠ f := fun h => hZF (by rw [← hz_eq, ← hf_eq, h])
  let t : ℝ := det3 nA nB nC
  by_cases ht : t = 0
  · let v : R3 := cross nB nC
    have hvA : dot3 nA v = cA * 0 := by simpa [v, t, det3] using ht
    have hvB : dot3 nB v = cB * 0 := by simpa [v] using dot3_cross_eq_zero_left nB nC
    have hvC : dot3 nC v = cC * 0 := by simpa [v] using dot3_cross_eq_zero_right nB nC
    exact finish v hBC_cr
      (mem_span_of_two_planes hBC_cr hxd hBd hBx hCd hCx hvB hvC)
      (mem_span_of_two_planes hCA_cr hye hCe hCy hAe hAy hvC hvA)
      (mem_span_of_two_planes hAB_cr hzf hAf hAz hBf hBz hvA hvB)
  · let v : R3 := cA • cross nB nC + cB • cross nC nA + cC • cross nA nB
    have hvA : dot3 nA v = cA * t := by
      unfold v t det3 dot3 cross
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hvB : dot3 nB v = cB * t := by
      unfold v t det3 dot3 cross
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hvC : dot3 nC v = cC * t := by
      unfold v t det3 dot3 cross
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hv_ne : v ≠ 0 := by
      intro hv0
      rw [hv0] at hvB hvC
      have h0B : dot3 nB 0 = 0 := by unfold dot3; simp
      have h0C : dot3 nC 0 = 0 := by unfold dot3; simp
      rw [h0B] at hvB; rw [h0C] at hvC
      have hcB0 : cB = 0 := (mul_eq_zero.mp hvB.symm).resolve_right ht
      have hcC0 : cC = 0 := (mul_eq_zero.mp hvC.symm).resolve_right ht
      have hBd0 : dot3 nB d = 0 := by rw [hBd, hcB0]
      have hCd0 : dot3 nC d = 0 := by rw [hCd, hcC0]
      have hBx0 : dot3 nB x = 0 := by rw [hBx, hcB0]
      have hCx0 : dot3 nC x = 0 := by rw [hCx, hcC0]
      have hcr_zero : cross d x = 0 := by
        have hi : ∃ i : Fin 3, cross nB nC i ≠ 0 := by
          by_contra hall; push Not at hall; exact hBC_cr (funext hall)
        obtain ⟨i, hui⟩ := hi
        rw [cross_eq_zero_iff]
        refine ⟨?_, ?_, ?_⟩
        · have h1 := prop_of_two_orth hBd0 hCd0 i 1
          have h2 := prop_of_two_orth hBd0 hCd0 i 2
          have h3 := prop_of_two_orth hBx0 hCx0 i 1
          have h4 := prop_of_two_orth hBx0 hCx0 i 2
          have hmul : cross nB nC i ^ 2 * (d 1 * x 2 - d 2 * x 1) = 0 := by
            linear_combination (cross nB nC i * x 2) * h1 - (cross nB nC i * x 1) * h2 +
              (d i * cross nB nC 1) * h4 - (d i * cross nB nC 2) * h3
          exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hui)
        · have h1 := prop_of_two_orth hBd0 hCd0 i 2
          have h2 := prop_of_two_orth hBd0 hCd0 i 0
          have h3 := prop_of_two_orth hBx0 hCx0 i 2
          have h4 := prop_of_two_orth hBx0 hCx0 i 0
          have hmul : cross nB nC i ^ 2 * (d 2 * x 0 - d 0 * x 2) = 0 := by
            linear_combination (cross nB nC i * x 0) * h1 - (cross nB nC i * x 2) * h2 +
              (d i * cross nB nC 2) * h4 - (d i * cross nB nC 0) * h3
          exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hui)
        · have h1 := prop_of_two_orth hBd0 hCd0 i 0
          have h2 := prop_of_two_orth hBd0 hCd0 i 1
          have h3 := prop_of_two_orth hBx0 hCx0 i 0
          have h4 := prop_of_two_orth hBx0 hCx0 i 1
          have hmul : cross nB nC i ^ 2 * (d 0 * x 1 - d 1 * x 0) = 0 := by
            linear_combination (cross nB nC i * x 1) * h1 - (cross nB nC i * x 0) * h2 +
              (d i * cross nB nC 0) * h4 - (d i * cross nB nC 1) * h3
          exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hui)
      exact hcrDX hcr_zero
    exact finish v hv_ne
      (mem_span_of_two_planes hBC_cr hxd hBd hBx hCd hCx hvB hvC)
      (mem_span_of_two_planes hCA_cr hye hCe hCy hAe hAy hvC hvA)
      (mem_span_of_two_planes hAB_cr hzf hAf hAz hBf hBz hvA hvB)

end OMA.S_mo_304307

theorem OMA.solution : type_of% @OMA.S_mo_304307.main := OMA.S_mo_304307.w_main
