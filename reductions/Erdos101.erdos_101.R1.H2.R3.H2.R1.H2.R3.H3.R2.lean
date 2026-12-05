import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R3
import Mathlib

/-!
# Irreducible Component Decomposition (`R2`) for `Erdos101.erdos_101.R1.H2.R3.H2.R1.H2.R3.H3`

Reduces the arbitrary degree-`4..d` curve case (with no line in the zero locus through `S`)
to two clean hypotheses:
- `H1`: single irreducible curve of degree `4 ≤ deg ≤ d`;
- `H2`: collinear triples across three irreducible curves `G₁, G₂, G₃` of degree `2 ≤ deg ≤ d`
  with `¬ Associated G₁ G₂`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R3_H3_R2

open EuclideanGeometry MvPolynomial Finset
open scoped Classical BigOperators

/-- Single irreducible curve of degree `4 ≤ deg ≤ d` with non-vertical 4-point lines. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ G : MvPolynomial (Fin 2) ℝ, Irreducible G → 4 ≤ G.totalDegree → G.totalDegree ≤ d →
  (∀ p ∈ S, eval (fun i => p i) G = 0) →
  ∀ A : Finset (AffineSubspace ℝ ℝ²),
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
  (A.card : ℝ) ≤ ε * (n : ℝ) ^ 2

/-- Collinear triples across three irreducible curves of degree `2 ≤ deg ≤ d`
with the first two non-associated. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ G₁ G₂ G₃ : MvPolynomial (Fin 2) ℝ,
    Irreducible G₁ → Irreducible G₂ → Irreducible G₃ → ¬ Associated G₁ G₂ →
    2 ≤ G₁.totalDegree → G₁.totalDegree ≤ d →
    2 ≤ G₂.totalDegree → G₂.totalDegree ≤ d →
    2 ≤ G₃.totalDegree → G₃.totalDegree ≤ d →
  ∀ U V W : Finset ℝ², U.card ≤ n → V.card ≤ n → W.card ≤ n →
    (∀ u ∈ U, eval (fun i => u i) G₁ = 0) →
    (∀ v ∈ V, eval (fun i => v i) G₂ = 0) →
    (∀ w ∈ W, eval (fun i => w i) G₃ = 0) →
    (((U ×ˢ V ×ˢ W).filter (fun t =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      t.2.2 ∈ line[ℝ, t.1, t.2.1])).card : ℝ) ≤ ε * (n : ℝ) ^ 2

lemma isUnit_iff_totalDegree_eq_zero {F : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0) :
    IsUnit F ↔ F.totalDegree = 0 := by
  constructor
  · intro hU
    rcases isUnit_iff_exists_inv.mp hU with ⟨G, hFG⟩
    have hG : G ≠ 0 := by
      intro h0
      simp [h0] at hFG
    have hdeg := MvPolynomial.totalDegree_mul_of_isDomain hF hG
    rw [hFG, MvPolynomial.totalDegree_one] at hdeg
    omega
  · intro hdeg
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg
    rw [hdeg]
    have hc : F.coeff 0 ≠ 0 := by
      intro h0
      apply hF
      rw [hdeg, h0, map_zero]
    exact (IsUnit.mk0 (F.coeff 0) hc).map MvPolynomial.C

lemma exists_irred_factor_list :
    ∀ n : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ n →
      ∃ L : List (MvPolynomial (Fin 2) ℝ),
        L.length ≤ F.totalDegree ∧
        (∀ G ∈ L, Irreducible G ∧ 1 ≤ G.totalDegree ∧ G.totalDegree ≤ F.totalDegree ∧ G ∣ F) ∧
        (∀ p : Fin 2 → ℝ, eval p F = 0 → ∃ G ∈ L, eval p G = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro F hF hFn
    by_cases hdeg0 : F.totalDegree = 0
    · refine ⟨[], by simp, by simp, ?_⟩
      intro p hp
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
      have hc : F.coeff 0 ≠ 0 := by
        intro h0
        apply hF
        rw [hC, h0, map_zero]
      rw [hC, eval_C] at hp
      exact absurd hp hc
    · have hdeg1 : 1 ≤ F.totalDegree := Nat.one_le_iff_ne_zero.mpr hdeg0
      by_cases hirr : Irreducible F
      · refine ⟨[F], by simpa using hdeg1, ?_, ?_⟩
        · intro G hG
          simp only [List.mem_singleton] at hG
          rw [hG]
          exact ⟨hirr, hdeg1, le_rfl, dvd_refl F⟩
        · intro p hp
          exact ⟨F, by simp, hp⟩
      · have hnu : ¬ IsUnit F := by
          rw [isUnit_iff_totalDegree_eq_zero hF]
          exact hdeg0
        have hred : ∃ A B, F = A * B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
          by_contra hno
          push Not at hno
          apply hirr
          refine ⟨hnu, ?_⟩
          intro A B hAB
          by_cases hA : IsUnit A
          · exact Or.inl hA
          · exact Or.inr (hno A B hAB hA)
        rcases hred with ⟨A, B, hFAB, hnuA, hnuB⟩
        have hA : A ≠ 0 := by
          intro h0
          apply hF
          simp [hFAB, h0]
        have hB : B ≠ 0 := by
          intro h0
          apply hF
          simp [hFAB, h0]
        have hdegA1 : 1 ≤ A.totalDegree := by
          have h0 : A.totalDegree ≠ 0 := fun h0 => hnuA ((isUnit_iff_totalDegree_eq_zero hA).mpr h0)
          exact Nat.one_le_iff_ne_zero.mpr h0
        have hdegB1 : 1 ≤ B.totalDegree := by
          have h0 : B.totalDegree ≠ 0 := fun h0 => hnuB ((isUnit_iff_totalDegree_eq_zero hB).mpr h0)
          exact Nat.one_le_iff_ne_zero.mpr h0
        have hdegAB : F.totalDegree = A.totalDegree + B.totalDegree := by
          rw [hFAB]
          exact MvPolynomial.totalDegree_mul_of_isDomain hA hB
        have hAlt : A.totalDegree < n := by omega
        have hBlt : B.totalDegree < n := by omega
        rcases ih A.totalDegree hAlt A hA le_rfl with ⟨LA, hLAlen, hLAprop, hLAeval⟩
        rcases ih B.totalDegree hBlt B hB le_rfl with ⟨LB, hLBlen, hLBprop, hLBeval⟩
        refine ⟨LA ++ LB, ?_, ?_, ?_⟩
        · simp only [List.length_append]
          omega
        · intro G hG
          rcases List.mem_append.mp hG with hGA | hGB
          · rcases hLAprop G hGA with ⟨hi, h1, hle, hdvd⟩
            exact ⟨hi, h1, by omega, dvd_trans hdvd ⟨B, hFAB⟩⟩
          · rcases hLBprop G hGB with ⟨hi, h1, hle, hdvd⟩
            exact ⟨hi, h1, by omega, dvd_trans hdvd ⟨A, by rw [hFAB, mul_comm]⟩⟩
        · intro p hp
          rw [hFAB, map_mul, mul_eq_zero] at hp
          rcases hp with hpA | hpB
          · rcases hLAeval p hpA with ⟨G, hG, hpG⟩
            exact ⟨G, List.mem_append_left LB hG, hpG⟩
          · rcases hLBeval p hpB with ⟨G, hG, hpG⟩
            exact ⟨G, List.mem_append_right LA hG, hpG⟩

lemma dedup_associated_list (L : List (MvPolynomial (Fin 2) ℝ)) :
    ∃ L' : List (MvPolynomial (Fin 2) ℝ),
      L'.length ≤ L.length ∧
      (∀ G ∈ L', G ∈ L) ∧
      L'.Pairwise (fun G₁ G₂ => ¬ Associated G₁ G₂) ∧
      (∀ G ∈ L, ∃ G' ∈ L', Associated G G') := by
  induction L with
  | nil =>
    exact ⟨[], le_rfl, by simp, List.Pairwise.nil, by simp⟩
  | cons G rest ih =>
    rcases ih with ⟨rest', hlen, hsub, hpw, hcov⟩
    by_cases hex : ∃ G' ∈ rest', Associated G G'
    · refine ⟨rest', by simp; omega, ?_, hpw, ?_⟩
      · intro H hH
        exact List.mem_cons_of_mem G (hsub H hH)
      · intro H hH
        rcases List.mem_cons.mp hH with rfl | hHrest
        · exact hex
        · exact hcov H hHrest
    · refine ⟨G :: rest', by simp; omega, ?_, ?_, ?_⟩
      · intro H hH
        rcases List.mem_cons.mp hH with rfl | hHrest
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem G (hsub H hHrest)
      · refine List.Pairwise.cons ?_ hpw
        intro G' hG' hAssoc
        exact hex ⟨G', hG', hAssoc⟩
      · intro H hH
        rcases List.mem_cons.mp hH with hEq | hHrest
        · rw [hEq]
          exact ⟨G, List.mem_cons_self, Associated.refl G⟩
        · rcases hcov H hHrest with ⟨G', hG', hAssoc⟩
          exact ⟨G', List.mem_cons_of_mem G hG', hAssoc⟩

lemma pairwise_not_associated {L : List (MvPolynomial (Fin 2) ℝ)}
    (hpw : L.Pairwise (fun G₁ G₂ => ¬ Associated G₁ G₂))
    {G₁ G₂ : MvPolynomial (Fin 2) ℝ} (h₁ : G₁ ∈ L) (h₂ : G₂ ∈ L) (hne : G₁ ≠ G₂) :
    ¬ Associated G₁ G₂ := by
  induction L with
  | nil => cases h₁
  | cons x xs ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hx, hxs⟩
    rcases List.mem_cons.mp h₁ with rfl | h₁'
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · exact absurd rfl hne
      · exact hx G₂ h₂'
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · intro hA
        exact hx G₁ h₁' hA.symm
      · exact ih hxs h₁' h₂'

lemma eval_eq_zero_of_associated {G₁ G₂ : MvPolynomial (Fin 2) ℝ}
    (hAssoc : Associated G₁ G₂) {p : Fin 2 → ℝ} (hp : eval p G₁ = 0) :
    eval p G₂ = 0 := by
  rcases hAssoc with ⟨u, rfl⟩
  rw [map_mul, hp, zero_mul]

lemma eval_linear_poly {G : MvPolynomial (Fin 2) ℝ} (hdeg : G.totalDegree = 1)
    (q : Fin 2 → ℝ) :
    eval q G =
      G.coeff 0 + G.coeff (Finsupp.single 0 1) * q 0 + G.coeff (Finsupp.single 1 1) * q 1 := by
  rw [MvPolynomial.eval_eq']
  have hsub : G.support ⊆ ({0, Finsupp.single 0 1, Finsupp.single 1 1} : Finset (Fin 2 →₀ ℕ)) := by
    intro m hm
    have hsum : m.sum (fun _ e => e) ≤ 1 := by
      have hle := MvPolynomial.le_totalDegree hm
      omega
    have h01 : m 0 + m 1 ≤ 1 := by
      simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using hsum
    have hcases : (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by
      omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hm0 : m = 0 := by
        ext i
        fin_cases i <;> simp [h0, h1]
      simp [hm0]
    · have hm1 : m = Finsupp.single 0 1 := by
        ext i
        fin_cases i <;> simp [h0, h1]
      simp [hm1]
    · have hm2 : m = Finsupp.single 1 1 := by
        ext i
        fin_cases i <;> simp [h0, h1]
      simp [hm2]
  rw [Finset.sum_subset hsub]
  · have hne01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
      intro h
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
      simp at this
    have hne02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
      intro h
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
      simp at this
    have hne12 : Finsupp.single (0 : Fin 2) (1 : ℕ) ≠ Finsupp.single 1 1 := by
      intro h
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
      simp at this
    rw [Finset.sum_insert (by simp [hne01, hne02]),
        Finset.sum_insert (by simp [hne12]),
        Finset.sum_singleton]
    simp [Fin.prod_univ_two]
    ring
  · intro m _ hm
    have hc : G.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
    simp [hc]

lemma not_totalDegree_one_of_no_line {F G : MvPolynomial (Fin 2) ℝ}
    (hdvd : G ∣ F) (hdeg : G.totalDegree = 1) {p : ℝ²}
    (hpG : eval (fun i => p i) G = 0)
    (hnoline : ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
      ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) F = 0) :
    False := by
  set a : ℝ := G.coeff (Finsupp.single 0 1)
  set b : ℝ := G.coeff (Finsupp.single 1 1)
  set c : ℝ := G.coeff 0
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h0
    push Not at h0
    rcases h0 with ⟨ha, hb⟩
    have hle0 : G.totalDegree ≤ 0 := by
      rw [MvPolynomial.totalDegree]
      apply Finset.sup_le
      intro m hm
      have hsum : m.sum (fun _ e => e) ≤ 1 := by
        have hle := MvPolynomial.le_totalDegree hm
        omega
      have h01 : m 0 + m 1 ≤ 1 := by
        simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using hsum
      have hcases : (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by
        omega
      rcases hcases with ⟨h0', h1'⟩ | ⟨h0', h1'⟩ | ⟨h0', h1'⟩
      · simp [Finsupp.sum_fintype, Fin.sum_univ_two, h0', h1']
      · exfalso
        have hm1 : m = Finsupp.single 0 1 := by
          ext i; fin_cases i <;> simp [h0', h1']
        rw [hm1] at hm
        exact MvPolynomial.mem_support_iff.mp hm ha
      · exfalso
        have hm2 : m = Finsupp.single 1 1 := by
          ext i; fin_cases i <;> simp [h0', h1']
        rw [hm2] at hm
        exact MvPolynomial.mem_support_iff.mp hm hb
    omega
  let v : ℝ² := WithLp.toLp 2 ![-b, a]
  have hv0 : v 0 = -b := rfl
  have hv1 : v 1 = a := rfl
  have hvne : v ≠ 0 := by
    intro hvz
    rcases hab with ha | hb
    · apply ha
      have := congrArg (fun u : ℝ² => u 1) hvz
      simpa [hv1] using this
    · apply hb
      have := congrArg (fun u : ℝ² => u 0) hvz
      simpa [hv0] using this
  apply hnoline
  refine ⟨p, p + v, ?_, left_mem_affineSpan_pair ℝ p (p + v), ?_⟩
  · intro hEq
    apply hvne
    have : p + v - p = 0 := by rw [← hEq, sub_self]
    simpa using this
  · intro q hq
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hq
    rcases hq with ⟨t, ht⟩
    have hqeq : q = p + t • v := by
      have h1 : q = t • v + p := by
        simpa [vadd_eq_add, vsub_eq_sub, AffineMap.lineMap_apply] using ht.symm
      rw [h1, add_comm]
    have hqG : eval (fun i => q i) G = 0 := by
      rw [eval_linear_poly hdeg] at *
      have hq0 : q 0 = p 0 + t * (-b) := by
        rw [hqeq]
        simp [hv0]
      have hq1 : q 1 = p 1 + t * a := by
        rw [hqeq]
        simp [hv1]
      rw [hq0, hq1]
      linarith
    rcases hdvd with ⟨H, rfl⟩
    rw [map_mul, hqG, zero_mul]

lemma line_eq_of_mem_linesWithPointsFor {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) {p₁ p₂ : ℝ²}
    (hp₁ : p₁ ∈ L) (hp₂ : p₂ ∈ L) (hne : p₁ ≠ p₂) :
    L = line[ℝ, p₁, p₂] := by
  rcases hL with ⟨⟨a, _, b, _, _, rfl⟩, _⟩
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hp₁ hp₂
  rcases hp₁ with ⟨r₁, hr₁⟩
  rcases hp₂ with ⟨r₂, hr₂⟩
  have hp₁eq : p₁ = r₁ • (b - a) + a := by
    simpa [vadd_eq_add, vsub_eq_sub, AffineMap.lineMap_apply] using hr₁.symm
  have hp₂eq : p₂ = r₂ • (b - a) + a := by
    simpa [vadd_eq_add, vsub_eq_sub, AffineMap.lineMap_apply] using hr₂.symm
  have hrne : r₂ - r₁ ≠ 0 := by
    intro h0
    apply hne
    have : r₁ = r₂ := by linarith
    rw [hp₁eq, hp₂eq, this]
  have hdiff : p₂ - p₁ = (r₂ - r₁) • (b - a) := by
    rw [hp₁eq, hp₂eq, sub_smul]
    abel
  ext q
  simp only [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨(s - r₁) / (r₂ - r₁), ?_⟩
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
    rw [hdiff, smul_smul, div_mul_cancel₀ _ hrne, hp₁eq, sub_smul]
    abel
  · rintro ⟨t, rfl⟩
    refine ⟨t * (r₂ - r₁) + r₁, ?_⟩
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
    rw [hdiff, smul_smul, hp₁eq, add_smul]
    abel

lemma four_le_totalDegree_of_four_points_on_line
    (hBez : ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
      ∀ (p₀ v : ℝ²) (t₀ : ℝ), MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
      ∀ R : Finset ℝ,
        (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d)
    {S : Finset ℝ²} {F G : MvPolynomial (Fin 2) ℝ} (hdvd : G ∣ F)
    (hnoline : ∀ p ∈ S, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
      ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) F = 0)
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hGvan : ∀ p ∈ S, p ∈ L → eval (fun i => p i) G = 0) :
    4 ≤ G.totalDegree := by
  have hcard : (S.filter (fun p => p ∈ L)).card = 4 := by
    have hset : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext p
      simp [and_comm]
    have hnc := hL.2
    rw [← hset, Set.ncard_coe_finset] at hnc
    exact hnc
  have h1 : 1 < (S.filter (fun p => p ∈ L)).card := by omega
  rcases Finset.one_lt_card.mp h1 with ⟨p₁, hp₁, p₂, hp₂, hne⟩
  rw [Finset.mem_filter] at hp₁ hp₂
  have hLeq : L = line[ℝ, p₁, p₂] :=
    line_eq_of_mem_linesWithPointsFor hL hp₁.2 hp₂.2 hne
  have hexq : ∃ q : ℝ², q ∈ line[ℝ, p₁, p₂] ∧ eval (fun i => q i) F ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnoline p₁ hp₁.1 ⟨p₁, p₂, hne, left_mem_affineSpan_pair ℝ p₁ p₂, hall⟩
  rcases hexq with ⟨q, hqL, hqF⟩
  have hqG : eval (fun i => q i) G ≠ 0 := by
    intro h0
    apply hqF
    rcases hdvd with ⟨H, rfl⟩
    rw [map_mul, h0, zero_mul]
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hqL
  rcases hqL with ⟨t₀, ht₀⟩
  have hq_param : (fun i => p₁ i + t₀ * (p₂ - p₁) i) = (fun i => q i) := by
    ext i
    have hqeq : q = t₀ • (p₂ - p₁) + p₁ := by
      simpa [vadd_eq_add, vsub_eq_sub, AffineMap.lineMap_apply] using ht₀.symm
    rw [hqeq]
    simp [add_comm]
  have hqt₀ : eval (fun i => p₁ i + t₀ * (p₂ - p₁) i) G ≠ 0 := by
    rwa [hq_param]
  have hparam : ∀ p ∈ S.filter (fun p => p ∈ L),
      ∃ t : ℝ, p = t • (p₂ - p₁) + p₁ := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hpL : p ∈ line[ℝ, p₁, p₂] := hLeq ▸ hp.2
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hpL
    rcases hpL with ⟨t, ht⟩
    exact ⟨t, by simpa [vadd_eq_add, vsub_eq_sub, AffineMap.lineMap_apply] using ht.symm⟩
  let f : ℝ² → ℝ := fun p =>
    if hp : p ∈ S.filter (fun p => p ∈ L) then Classical.choose (hparam p hp) else 0
  let R : Finset ℝ := (S.filter (fun p => p ∈ L)).image f
  have hfinj : Set.InjOn f (S.filter (fun p => p ∈ L) : Set ℝ²) := by
    intro x hx y hy hxy
    have hx' : x ∈ S.filter (fun p => p ∈ L) := hx
    have hy' : y ∈ S.filter (fun p => p ∈ L) := hy
    have hxeq := Classical.choose_spec (hparam x hx')
    have hyeq := Classical.choose_spec (hparam y hy')
    have hfeq : Classical.choose (hparam x hx') = Classical.choose (hparam y hy') := by
      have hfx : f x = Classical.choose (hparam x hx') := dif_pos hx'
      have hfy : f y = Classical.choose (hparam y hy') := dif_pos hy'
      rw [← hfx, ← hfy, hxy]
    rw [hxeq, hyeq, hfeq]
  have hRcard : R.card = 4 := by
    rw [Finset.card_image_of_injOn hfinj, hcard]
  have hRsub : R.filter (fun t : ℝ => eval (fun i => p₁ i + t * (p₂ - p₁) i) G = 0) = R := by
    rw [Finset.filter_eq_self]
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
    have hpeq := Classical.choose_spec (hparam p hp)
    have hfp_eq : f p = Classical.choose (hparam p hp) := dif_pos hp
    have hpeval : (fun i => p₁ i + f p * (p₂ - p₁) i) = (fun i => p i) := by
      ext i
      have hfp : p = f p • (p₂ - p₁) + p₁ := by rw [hfp_eq]; exact hpeq
      conv_rhs => rw [hfp]
      simp [add_comm]
    rw [hpeval]
    rw [Finset.mem_filter] at hp
    exact hGvan p hp.1 hp.2
  have hbound := hBez G.totalDegree G le_rfl p₁ (p₂ - p₁) t₀ hqt₀ R
  rw [hRsub, hRcard] at hbound
  exact hbound

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R3.H3 := by
  intro h1 h2 _hInc hBez d ε hε
  by_cases hd4 : d < 4
  · refine ⟨0, ?_⟩
    intro n _ S _ _ F _ hF4 hFd _ _ _ _
    omega
  · push Not at hd4
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hdenom_pos : (0 : ℝ) < (d : ℝ) + (d : ℝ) ^ 3 := by positivity
    set η : ℝ := ε / ((d : ℝ) + (d : ℝ) ^ 3)
    have hη : 0 < η := div_pos hε hdenom_pos
    rcases h1 d η hη with ⟨N₁, hN₁⟩
    rcases h2 d η hη with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, ?_⟩
    intro n hn S hSn hSnc F hF0 hF4 hFd hSvan hnoline A hA
    have hn1 : N₁ ≤ n := le_trans (le_max_left N₁ N₂) hn
    have hn2 : N₂ ≤ n := le_trans (le_max_right N₁ N₂) hn
    rcases exists_irred_factor_list F.totalDegree F hF0 le_rfl with
      ⟨Lraw, hLraw_len, hLraw_prop, hLraw_eval⟩
    rcases dedup_associated_list Lraw with ⟨Lded, hLded_len, hLded_sub, hLded_pw, hLded_cov⟩
    let Fs : List (MvPolynomial (Fin 2) ℝ) :=
      Lded.filter (fun G => ∃ p ∈ S, eval (fun i => p i) G = 0)
    have hFs_len : Fs.length ≤ d := by
      have h1' : Fs.length ≤ Lded.length := List.length_filter_le _ _
      omega
    have hFs_pw : Fs.Pairwise (fun G₁ G₂ => ¬ Associated G₁ G₂) :=
      hLded_pw.filter _
    have hFs_prop : ∀ G ∈ Fs, Irreducible G ∧ 2 ≤ G.totalDegree ∧ G.totalDegree ≤ d ∧ G ∣ F := by
      intro G hG
      have hG' : G ∈ Lded ∧ ∃ p ∈ S, eval (fun i => p i) G = 0 := by
        simpa [Fs] using hG
      rcases hLraw_prop G (hLded_sub G hG'.1) with ⟨hirr, hdeg1, hdegF, hdvd⟩
      rcases hG'.2 with ⟨p, hpS, hpG⟩
      have hne1 : G.totalDegree ≠ 1 := by
        intro h1'
        exact not_totalDegree_one_of_no_line hdvd h1' hpG (hnoline p hpS)
      exact ⟨hirr, by omega, by omega, hdvd⟩
    have hFs_cov : ∀ p ∈ S, ∃ G ∈ Fs, eval (fun i => p i) G = 0 := by
      intro p hpS
      rcases hLraw_eval (fun i => p i) (hSvan p hpS) with ⟨G₀, hG₀, hpG₀⟩
      rcases hLded_cov G₀ hG₀ with ⟨G, hG, hAssoc⟩
      have hpG : eval (fun i => p i) G = 0 := eval_eq_zero_of_associated hAssoc hpG₀
      refine ⟨G, ?_, hpG⟩
      simpa [Fs] using ⟨hG, p, hpS, hpG⟩
    let Fset : Finset (MvPolynomial (Fin 2) ℝ) := Fs.toFinset
    have hFset_card : Fset.card ≤ d := le_trans (List.toFinset_card_le Fs) hFs_len
    let A_mono : Finset (AffineSubspace ℝ ℝ²) :=
      A.filter (fun L => ∃ G ∈ Fset, ∀ p ∈ S, p ∈ L → eval (fun i => p i) G = 0)
    let A_poly : Finset (AffineSubspace ℝ ℝ²) :=
      A.filter (fun L => ¬ ∃ G ∈ Fset, ∀ p ∈ S, p ∈ L → eval (fun i => p i) G = 0)
    have hA_split : A.card = A_mono.card + A_poly.card := by
      simpa [A_mono, A_poly] using (Finset.card_filter_add_card_filter_not
        (s := A) (p := fun L => ∃ G ∈ Fset, ∀ p ∈ S, p ∈ L → eval (fun i => p i) G = 0)).symm
    -- Bound A_mono using H1
    have hA_mono_bound : (A_mono.card : ℝ) ≤ (d : ℝ) * (η * (n : ℝ) ^ 2) := by
      have hsub : A_mono ⊆ Fset.biUnion (fun G =>
          A.filter (fun L => ∀ p ∈ S, p ∈ L → eval (fun i => p i) G = 0)) := by
        intro L hL
        rw [Finset.mem_filter] at hL
        rcases hL.2 with ⟨G, hG, hvan⟩
        exact Finset.mem_biUnion.mpr ⟨G, hG, Finset.mem_filter.mpr ⟨hL.1, hvan⟩⟩
      have hcard_le : A_mono.card ≤ ∑ G ∈ Fset,
          (A.filter (fun L => ∀ p ∈ S, p ∈ L → eval (fun i => p i) G = 0)).card :=
        le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      have hreal_le : (A_mono.card : ℝ) ≤ ∑ G ∈ Fset,
          ((A.filter (fun L => ∀ p ∈ S, p ∈ L → eval (fun i => p i) G = 0)).card : ℝ) := by
        exact_mod_cast hcard_le
      refine le_trans hreal_le ?_
      have hterm : ∀ G ∈ Fset,
          ((A.filter (fun L => ∀ p ∈ S, p ∈ L → eval (fun i => p i) G = 0)).card : ℝ) ≤
            η * (n : ℝ) ^ 2 := by
        intro G hG
        set AG := A.filter (fun L => ∀ p ∈ S, p ∈ L → eval (fun i => p i) G = 0)
        by_cases hne : AG.Nonempty
        · rcases hne with ⟨L₀, hL₀⟩
          rw [Finset.mem_filter] at hL₀
          rcases hFs_prop G (List.mem_toFinset.mp hG) with ⟨hGirr, _, hGd, hGdvd⟩
          have hG4 : 4 ≤ G.totalDegree :=
            four_le_totalDegree_of_four_points_on_line hBez hGdvd hnoline (hA L₀ hL₀.1).1 hL₀.2
          set SG := S.filter (fun p => eval (fun i => p i) G = 0)
          have hSGcard : SG.card ≤ n := le_trans (Finset.card_filter_le _ _) hSn
          have hSGnc : NonCollinearFor 5 (SG : Set ℝ²) :=
            hSnc.subset (by intro p hp; exact (Finset.mem_filter.mp hp).1)
          have hSGvan : ∀ p ∈ SG, eval (fun i => p i) G = 0 := by
            intro p hp; exact (Finset.mem_filter.mp hp).2
          have hAG : ∀ L ∈ AG, L ∈ linesWithPointsFor 4 (SG : Set ℝ²) ∧
              ∀ p ∈ SG, ∀ q ∈ SG, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 := by
            intro L hL
            rw [Finset.mem_filter] at hL
            rcases hA L hL.1 with ⟨hL4, hLnv⟩
            constructor
            · have hEqSet : (L : Set ℝ²) ∩ (SG : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
                ext p
                simp only [Set.mem_inter_iff, Finset.mem_coe, SG, Finset.mem_filter]
                exact ⟨fun ⟨hpL, hpS, _⟩ => ⟨hpL, hpS⟩,
                       fun ⟨hpL, hpS⟩ => ⟨hpL, hpS, hL.2 p hpS hpL⟩⟩
              refine ⟨?_, ?_⟩
              · rcases hL4.1 with ⟨a, haS, b, hbS, hab, rfl⟩
                have haL : a ∈ line[ℝ, a, b] := left_mem_affineSpan_pair ℝ a b
                have hbL : b ∈ line[ℝ, a, b] := right_mem_affineSpan_pair ℝ a b
                refine ⟨a, ?_, b, ?_, hab, rfl⟩
                · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨haS, hL.2 a haS haL⟩)
                · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hbS, hL.2 b hbS hbL⟩)
              · rw [hEqSet]
                exact hL4.2
            · intro p hp q hq hpL hqL hpq
              exact hLnv p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpL hqL hpq
          exact hN₁ n hn1 SG hSGcard hSGnc G hGirr hG4 hGd hSGvan AG hAG
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          rw [hne, Finset.card_empty, Nat.cast_zero]
          positivity
      calc ∑ G ∈ Fset, ((A.filter (fun L => ∀ p ∈ S, p ∈ L → eval (fun i => p i) G = 0)).card : ℝ)
          ≤ ∑ _G ∈ Fset, (η * (n : ℝ) ^ 2) := Finset.sum_le_sum hterm
        _ = (Fset.card : ℝ) * (η * (n : ℝ) ^ 2) := by simp
        _ ≤ (d : ℝ) * (η * (n : ℝ) ^ 2) := by
          gcongr
    -- Bound A_poly using H2
    have hA_poly_bound : (A_poly.card : ℝ) ≤ (d : ℝ) ^ 3 * (η * (n : ℝ) ^ 2) := by
      let Tset := Fset ×ˢ Fset ×ˢ Fset
      let A_triple (g : MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ) :
          Finset (AffineSubspace ℝ ℝ²) :=
        A_poly.filter (fun L => ¬ Associated g.1 g.2.1 ∧
          ∃ p₁ ∈ S, ∃ p₂ ∈ S, ∃ p₃ ∈ S,
            p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
            p₁ ∈ L ∧ p₂ ∈ L ∧ p₃ ∈ L ∧
            eval (fun i => p₁ i) g.1 = 0 ∧
            eval (fun i => p₂ i) g.2.1 = 0 ∧
            eval (fun i => p₃ i) g.2.2 = 0)
      have hsub : A_poly ⊆ Tset.biUnion A_triple := by
        intro L hL
        have hLA : L ∈ A := (Finset.mem_filter.mp hL).1
        have hnotmono : ¬ ∃ G ∈ Fset, ∀ p ∈ S, p ∈ L → eval (fun i => p i) G = 0 :=
          (Finset.mem_filter.mp hL).2
        have hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := (hA L hLA).1
        have hSLcard : (S.filter (fun p => p ∈ L)).card = 4 := by
          have hset : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) =
              (L : Set ℝ²) ∩ (S : Set ℝ²) := by
            ext p; simp [and_comm]
          have hnc := hL4.2
          rw [← hset, Set.ncard_coe_finset] at hnc
          exact hnc
        have hSLne : (S.filter (fun p => p ∈ L)).Nonempty :=
          Finset.card_pos.mp (by omega)
        rcases hSLne with ⟨p₁, hp₁⟩
        rw [Finset.mem_filter] at hp₁
        rcases hFs_cov p₁ hp₁.1 with ⟨G₁, hG₁Fs, hp₁G₁⟩
        have hG₁Fset : G₁ ∈ Fset := List.mem_toFinset.mpr hG₁Fs
        have hexp₂ : ∃ p₂ ∈ S, p₂ ∈ L ∧ eval (fun i => p₂ i) G₁ ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hnotmono ⟨G₁, hG₁Fset, hall⟩
        rcases hexp₂ with ⟨p₂, hp₂S, hp₂L, hp₂nG₁⟩
        have hp₁₂ : p₁ ≠ p₂ := by
          intro hEq
          subst hEq
          exact hp₂nG₁ hp₁G₁
        rcases hFs_cov p₂ hp₂S with ⟨G₂, hG₂Fs, hp₂G₂⟩
        have hG₂Fset : G₂ ∈ Fset := List.mem_toFinset.mpr hG₂Fs
        have hG₁₂ne : G₁ ≠ G₂ := by
          intro hEq
          subst hEq
          exact hp₂nG₁ hp₂G₂
        have hnotAssoc : ¬ Associated G₁ G₂ :=
          pairwise_not_associated hFs_pw hG₁Fs hG₂Fs hG₁₂ne
        have hexp₃ : ∃ p₃ ∈ S.filter (fun p => p ∈ L), p₃ ≠ p₁ ∧ p₃ ≠ p₂ := by
          have hlt : ({p₁, p₂} : Finset ℝ²).card < (S.filter (fun p => p ∈ L)).card := by
            have hle2 : ({p₁, p₂} : Finset ℝ²).card ≤ 2 := Finset.card_le_two
            omega
          rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨p₃, hp₃, hp₃not⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp₃not
          exact ⟨p₃, hp₃, hp₃not.1, hp₃not.2⟩
        rcases hexp₃ with ⟨p₃, hp₃, hp₃₁, hp₃₂⟩
        rw [Finset.mem_filter] at hp₃
        rcases hFs_cov p₃ hp₃.1 with ⟨G₃, hG₃Fs, hp₃G₃⟩
        have hG₃Fset : G₃ ∈ Fset := List.mem_toFinset.mpr hG₃Fs
        refine Finset.mem_biUnion.mpr ⟨(G₁, G₂, G₃), ?_, ?_⟩
        · exact Finset.mem_product.mpr ⟨hG₁Fset, Finset.mem_product.mpr ⟨hG₂Fset, hG₃Fset⟩⟩
        · exact Finset.mem_filter.mpr ⟨hL, hnotAssoc,
            p₁, hp₁.1, p₂, hp₂S, p₃, hp₃.1, hp₁₂, hp₃₁.symm, hp₃₂.symm,
            hp₁.2, hp₂L, hp₃.2, hp₁G₁, hp₂G₂, hp₃G₃⟩
      have hcard_le : A_poly.card ≤ ∑ g ∈ Tset, (A_triple g).card :=
        le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      have hreal_le : (A_poly.card : ℝ) ≤ ∑ g ∈ Tset, ((A_triple g).card : ℝ) := by
        exact_mod_cast hcard_le
      refine le_trans hreal_le ?_
      have hterm : ∀ g ∈ Tset, ((A_triple g).card : ℝ) ≤ η * (n : ℝ) ^ 2 := by
        intro g hg
        by_cases hne : (A_triple g).Nonempty
        · rcases hne with ⟨L₀, hL₀⟩
          have hnotAssoc : ¬ Associated g.1 g.2.1 := (Finset.mem_filter.mp hL₀).2.1
          have hg1 : g.1 ∈ Fs := List.mem_toFinset.mp (Finset.mem_product.mp hg).1
          have hg2 : g.2.1 ∈ Fs := List.mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_product.mp hg).2).1
          have hg3 : g.2.2 ∈ Fs := List.mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_product.mp hg).2).2
          rcases hFs_prop g.1 hg1 with ⟨hirr1, h21, hd1, _⟩
          rcases hFs_prop g.2.1 hg2 with ⟨hirr2, h22, hd2, _⟩
          rcases hFs_prop g.2.2 hg3 with ⟨hirr3, h23, hd3, _⟩
          set U := S.filter (fun u => eval (fun i => u i) g.1 = 0)
          set V := S.filter (fun v => eval (fun i => v i) g.2.1 = 0)
          set W := S.filter (fun w => eval (fun i => w i) g.2.2 = 0)
          have hUcard : U.card ≤ n := le_trans (Finset.card_filter_le _ _) hSn
          have hVcard : V.card ≤ n := le_trans (Finset.card_filter_le _ _) hSn
          have hWcard : W.card ≤ n := le_trans (Finset.card_filter_le _ _) hSn
          have hUvan : ∀ u ∈ U, eval (fun i => u i) g.1 = 0 := fun u hu => (Finset.mem_filter.mp hu).2
          have hVvan : ∀ v ∈ V, eval (fun i => v i) g.2.1 = 0 := fun v hv => (Finset.mem_filter.mp hv).2
          have hWvan : ∀ w ∈ W, eval (fun i => w i) g.2.2 = 0 := fun w hw => (Finset.mem_filter.mp hw).2
          set Coll := (U ×ˢ V ×ˢ W).filter (fun t =>
            t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1])
          have hColl : (Coll.card : ℝ) ≤ η * (n : ℝ) ^ 2 :=
            hN₂ n hn2 g.1 g.2.1 g.2.2 hirr1 hirr2 hirr3 hnotAssoc
              h21 hd1 h22 hd2 h23 hd3 U V W hUcard hVcard hWcard hUvan hVvan hWvan
          have hAtriple_le_Coll : (A_triple g).card ≤ Coll.card := by
            have hex_t : ∀ L ∈ A_triple g, ∃ t ∈ Coll, L = line[ℝ, t.1, t.2.1] := by
              intro L hL
              have hL' := Finset.mem_filter.mp hL
              have hLA : L ∈ A := (Finset.mem_filter.mp hL'.1).1
              have hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := (hA L hLA).1
              rcases hL'.2.2 with ⟨p₁, hp₁S, p₂, hp₂S, p₃, hp₃S,
                h12, h13, h23, hp₁L, hp₂L, hp₃L, hG₁p, hG₂p, hG₃p⟩
              have hLeq : L = line[ℝ, p₁, p₂] :=
                line_eq_of_mem_linesWithPointsFor hL4 hp₁L hp₂L h12
              refine ⟨(p₁, p₂, p₃), ?_, hLeq⟩
              refine Finset.mem_filter.mpr ⟨?_, h12, h13, h23, hLeq ▸ hp₃L⟩
              exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp₁S, hG₁p⟩,
                Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp₂S, hG₂p⟩,
                  Finset.mem_filter.mpr ⟨hp₃S, hG₃p⟩⟩⟩
            let φ : AffineSubspace ℝ ℝ² → ℝ² × ℝ² × ℝ² := fun L =>
              if hL : L ∈ A_triple g then Classical.choose (hex_t L hL) else (0, 0, 0)
            have hφ_maps : ∀ L ∈ A_triple g, φ L ∈ Coll := by
              intro L hL
              simpa [φ, hL] using (Classical.choose_spec (hex_t L hL)).1
            have hφ_inj : Set.InjOn φ (A_triple g : Set (AffineSubspace ℝ ℝ²)) := by
              intro L₁ hL₁ L₂ hL₂ hEq
              have h1' : L₁ ∈ A_triple g := hL₁
              have h2' : L₂ ∈ A_triple g := hL₂
              have hL₁eq := (Classical.choose_spec (hex_t L₁ h1')).2
              have hL₂eq := (Classical.choose_spec (hex_t L₂ h2')).2
              have hcEq : Classical.choose (hex_t L₁ h1') = Classical.choose (hex_t L₂ h2') := by
                simpa [φ, h1', h2'] using hEq
              rw [hL₁eq, hL₂eq, hcEq]
            exact Finset.card_le_card_of_injOn φ hφ_maps hφ_inj
          exact le_trans (by exact_mod_cast hAtriple_le_Coll) hColl
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          rw [hne, Finset.card_empty, Nat.cast_zero]
          positivity
      have hTset_card : (Tset.card : ℝ) ≤ (d : ℝ) ^ 3 := by
        have hTc : Tset.card = Fset.card * (Fset.card * Fset.card) := by
          simp [Tset, Finset.card_product]
        rw [hTc]
        have hF3 : Fset.card * (Fset.card * Fset.card) ≤ d ^ 3 := by
          calc Fset.card * (Fset.card * Fset.card)
              ≤ d * (d * d) := Nat.mul_le_mul hFset_card (Nat.mul_le_mul hFset_card hFset_card)
            _ = d ^ 3 := by ring
        exact_mod_cast hF3
      calc ∑ g ∈ Tset, ((A_triple g).card : ℝ)
          ≤ ∑ _g ∈ Tset, (η * (n : ℝ) ^ 2) := Finset.sum_le_sum hterm
        _ = (Tset.card : ℝ) * (η * (n : ℝ) ^ 2) := by simp
        _ ≤ (d : ℝ) ^ 3 * (η * (n : ℝ) ^ 2) := by gcongr
    have hA_real : (A.card : ℝ) = (A_mono.card : ℝ) + (A_poly.card : ℝ) := by
      exact_mod_cast hA_split
    calc (A.card : ℝ)
        = (A_mono.card : ℝ) + (A_poly.card : ℝ) := hA_real
      _ ≤ (d : ℝ) * (η * (n : ℝ) ^ 2) + (d : ℝ) ^ 3 * (η * (n : ℝ) ^ 2) :=
          add_le_add hA_mono_bound hA_poly_bound
      _ = ((d : ℝ) + (d : ℝ) ^ 3) * (ε / ((d : ℝ) + (d : ℝ) ^ 3)) * (n : ℝ) ^ 2 := by
          simp only [η]; ring
      _ = ε * (n : ℝ) ^ 2 := by
          rw [mul_div_cancel₀ _ (ne_of_gt hdenom_pos)]

end OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R3_H3_R2
