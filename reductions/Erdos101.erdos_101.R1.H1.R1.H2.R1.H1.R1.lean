import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1
import Mathlib

/-!
# Irreducible nonlinear component decomposition for external curve secants

We reduce `Erdos101.erdos_101.R1.H1.R1.H2.R1.H1` (extracting a fixed matching of size
`m ≥ 25` realized by linearly many external centers via four-point curve secants) by
factoring `F` into irreducible components in `MvPolynomial (Fin 2) ℝ`, unconditionally
stripping all linear factors (losing at most `4 * d` points and hence at most `4 * d`
secant lines per external center under `NonCollinearFor 5`), and applying pigeonhole over
the at most `d` nonlinear irreducible components to separate:

- `H1`: intra-component secants (linearly many external centers each having linearly many
  four-point lines carrying at least two zeros of a single irreducible nonlinear curve `Q`).
- `H2`: cross-component secants (linearly many external centers each having linearly many
  four-point lines carrying a zero on `Q₁` and a distinct zero on `Q₂`, for two distinct
  irreducible nonlinear components `Q₁ ≠ Q₂` with `deg Q₁ + deg Q₂ ≤ d`).
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Intra-component matching extraction: dense four-point secants to a single irreducible
nonlinear plane curve `Q` (`2 ≤ deg Q ≤ d`) produce a fixed matching `W` of size `m ≥ 25`
realized by linearly many external centers. -/
def H1 : Prop :=
  ∀ d m : ℕ, 25 ≤ m → ∀ τ : ℝ, 0 < τ → ∃ C : ℕ, 0 < C ∧ ∃ N : ℕ,
    ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ Q : MvPolynomial (Fin 2) ℝ, Irreducible Q → 2 ≤ Q.totalDegree → Q.totalDegree ≤ d →
      (∀ p ∈ T, eval (fun i => p i) Q ≠ 0) → τ * S.card ≤ T.card →
      (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) Q = 0)).card) →
      ∃ W : Finset (ℝ² × ℝ²), ∃ U ⊆ T, S.card ≤ C * U.card ∧
        W ⊆ S ×ˢ S ∧ W.card = m ∧ Set.InjOn Prod.fst (W : Set (ℝ² × ℝ²)) ∧
        Set.InjOn Prod.snd (W : Set (ℝ² × ℝ²)) ∧
        ∀ p ∈ U, ∃ q ∈ T, p ≠ q ∧ ∀ v ∈ W,
          eval (fun i => v.1 i) Q = 0 ∧ eval (fun i => v.2 i) Q = 0 ∧
          ∃ w ∈ S, eval (fun i => w i) Q = 0 ∧ w ≠ v.1 ∧ w ≠ v.2 ∧
            w ∉ line[ℝ, p, q] ∧ w ∈ line[ℝ, p, v.1] ∧ w ∈ line[ℝ, q, v.2] ∧
            line[ℝ, p, v.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, q, v.2] ∈ linesWithPointsFor 4 (S : Set ℝ²)

/-- Cross-component matching extraction: dense four-point secants meeting two distinct
irreducible nonlinear plane curves `Q₁ ≠ Q₂` (`2 ≤ deg Q₁`, `2 ≤ deg Q₂`,
`deg Q₁ + deg Q₂ ≤ d`) at distinct points produce a fixed matching `W` of size `m ≥ 25`
on `V(Q₁ * Q₂)` realized by linearly many external centers. -/
def H2 : Prop :=
  ∀ d m : ℕ, 25 ≤ m → ∀ τ : ℝ, 0 < τ → ∃ C : ℕ, 0 < C ∧ ∃ N : ℕ,
    ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ Q₁ Q₂ : MvPolynomial (Fin 2) ℝ, Irreducible Q₁ → Irreducible Q₂ → Q₁ ≠ Q₂ →
      2 ≤ Q₁.totalDegree → 2 ≤ Q₂.totalDegree → Q₁.totalDegree + Q₂.totalDegree ≤ d →
      (∀ p ∈ T, eval (fun i => p i) Q₁ ≠ 0 ∧ eval (fun i => p i) Q₂ ≠ 0) →
      τ * S.card ≤ T.card →
      (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ∈ L ∧ y ∈ L ∧
            eval (fun i => x i) Q₁ = 0 ∧ eval (fun i => y i) Q₂ = 0) →
      ∃ W : Finset (ℝ² × ℝ²), ∃ U ⊆ T, S.card ≤ C * U.card ∧
        W ⊆ S ×ˢ S ∧ W.card = m ∧ Set.InjOn Prod.fst (W : Set (ℝ² × ℝ²)) ∧
        Set.InjOn Prod.snd (W : Set (ℝ² × ℝ²)) ∧
        ∀ p ∈ U, ∃ q ∈ T, p ≠ q ∧ ∀ v ∈ W,
          (eval (fun i => v.1 i) Q₁ = 0 ∨ eval (fun i => v.1 i) Q₂ = 0) ∧
          (eval (fun i => v.2 i) Q₁ = 0 ∨ eval (fun i => v.2 i) Q₂ = 0) ∧
          ∃ w ∈ S, (eval (fun i => w i) Q₁ = 0 ∨ eval (fun i => w i) Q₂ = 0) ∧
            w ≠ v.1 ∧ w ≠ v.2 ∧ w ∉ line[ℝ, p, q] ∧
            w ∈ line[ℝ, p, v.1] ∧ w ∈ line[ℝ, q, v.2] ∧
            line[ℝ, p, v.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, q, v.2] ∈ linesWithPointsFor 4 (S : Set ℝ²)

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma irreducible_degree_pos {Q : MvPolynomial (Fin 2) ℝ} (hQ : Irreducible Q) :
    1 ≤ Q.totalDegree := by
  by_contra hlt
  have h0 : Q.totalDegree = 0 := by omega
  have hC := totalDegree_eq_zero_iff_eq_C.mp h0
  have hc0 : Q.coeff 0 ≠ 0 := by
    intro h
    rw [h, map_zero] at hC
    exact hQ.ne_zero hC
  exact hQ.not_isUnit (hC ▸ (isUnit_iff_ne_zero.mpr hc0).map C)

lemma irreducible_decomp :
    ∀ k : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ k →
      ∃ P : Finset (MvPolynomial (Fin 2) ℝ),
        (∀ Q ∈ P, Irreducible Q ∧ Q ∣ F ∧ 1 ≤ Q.totalDegree) ∧
        (∑ Q ∈ P, Q.totalDegree) ≤ F.totalDegree ∧
        (∀ x : ℝ², eval (fun i => x i) F = 0 ↔ ∃ Q ∈ P, eval (fun i => x i) Q = 0) := by
  intro k
  induction k with
  | zero =>
    intro F hF0 hdeg
    have h0 : F.totalDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    have hC := totalDegree_eq_zero_iff_eq_C.mp h0
    have hc0 : F.coeff 0 ≠ 0 := by
      intro h; rw [h, map_zero] at hC; exact hF0 hC
    refine ⟨∅, by simp, by simp, fun x => ?_⟩
    rw [hC, eval_C]
    simp [hc0]
  | succ k ih =>
    intro F hF0 hdeg
    by_cases hu : IsUnit F
    · refine ⟨∅, by simp, by simp, fun x => ?_⟩
      have hne : eval (fun i => x i) F ≠ 0 := (hu.map (eval (fun i => x i))).ne_zero
      simp [hne]
    · obtain ⟨Q, hQirr, hQdvd⟩ := WfDvdMonoid.exists_irreducible_factor hu hF0
      obtain ⟨R, hFR⟩ := hQdvd
      have hQ0 : Q ≠ 0 := hQirr.ne_zero
      have hR0 : R ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hFR; exact hF0 hFR
      have hQdeg : 1 ≤ Q.totalDegree := irreducible_degree_pos hQirr
      have hdeg_eq : F.totalDegree = Q.totalDegree + R.totalDegree := by
        rw [hFR]
        exact totalDegree_mul_of_isDomain hQ0 hR0
      have hRdeg : R.totalDegree ≤ k := by omega
      obtain ⟨P', hP'prop, hP'sum, hP'zero⟩ := ih R hR0 hRdeg
      refine ⟨insert Q P', ?_, ?_, ?_⟩
      · intro G hG
        rcases Finset.mem_insert.mp hG with rfl | hGP'
        · exact ⟨hQirr, ⟨R, hFR⟩, hQdeg⟩
        · obtain ⟨hGirr, hGdvd, hGdeg⟩ := hP'prop G hGP'
          exact ⟨hGirr, dvd_trans hGdvd ⟨Q, by rw [hFR, mul_comm]⟩, hGdeg⟩
      · by_cases hQP' : Q ∈ P'
        · rw [Finset.insert_eq_of_mem hQP']
          omega
        · rw [Finset.sum_insert hQP']
          omega
      · intro x
        rw [hFR, map_mul, mul_eq_zero, hP'zero x]
        simp only [Finset.mem_insert, exists_eq_or_imp]

lemma affine_form_of_deg_le_one {Q : MvPolynomial (Fin 2) ℝ} (hd : Q.totalDegree ≤ 1) :
    ∃ a b c : ℝ, Q = C c + C a * X 0 + C b * X 1 := by
  let u : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let v : Fin 2 →₀ ℕ := Finsupp.single 1 1
  refine ⟨Q.coeff u, Q.coeff v, Q.coeff 0, ?_⟩
  apply MvPolynomial.ext
  intro w
  rw [C_mul_X_eq_monomial, C_mul_X_eq_monomial]
  simp only [coeff_add, coeff_C, coeff_monomial]
  have hsum : w 0 + w 1 = w.sum (fun _ n => n) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  by_cases hw0 : w = 0
  · subst hw0
    have h1 : Finsupp.single (0 : Fin 2) 1 ≠ 0 := by
      intro h; have := DFunLike.congr_fun h 0; simp at this
    have h2 : Finsupp.single (1 : Fin 2) 1 ≠ 0 := by
      intro h; have := DFunLike.congr_fun h 1; simp at this
    simp [h1, h2]
  · by_cases hwu : w = u
    · subst hwu
      have h0 : (0 : Fin 2 →₀ ℕ) ≠ u := by intro h; have := DFunLike.congr_fun h 0; simp [u] at this
      have hvu : Finsupp.single (1 : Fin 2) 1 ≠ u := by intro h; have := DFunLike.congr_fun h 0; simp [u] at this
      have huu : Finsupp.single (0 : Fin 2) 1 = u := rfl
      simp [h0, hvu, huu]
    · by_cases hwv : w = v
      · subst hwv
        have h0 : (0 : Fin 2 →₀ ℕ) ≠ v := by intro h; have := DFunLike.congr_fun h 1; simp [v] at this
        have huv : Finsupp.single (0 : Fin 2) 1 ≠ v := by intro h; have := DFunLike.congr_fun h 0; simp [v] at this
        have hvv : Finsupp.single (1 : Fin 2) 1 = v := rfl
        simp [h0, huv, hvv]
      · have hgt : 1 < w.sum (fun _ n => n) := by
          by_contra hle
          have h01 : w 0 + w 1 ≤ 1 := by omega
          have hcase : (w 0 = 0 ∧ w 1 = 0) ∨ (w 0 = 1 ∧ w 1 = 0) ∨ (w 0 = 0 ∧ w 1 = 1) := by omega
          rcases hcase with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
          · apply hw0; ext i; fin_cases i <;> simp [h0, h1]
          · apply hwu; ext i; fin_cases i <;> simp [u, h0, h1]
          · apply hwv; ext i; fin_cases i <;> simp [v, h0, h1]
        have hcoeff0 : Q.coeff w = 0 := by
          by_contra hne
          have := le_totalDegree (mem_support_iff.mpr hne)
          omega
        have huw : Finsupp.single (0 : Fin 2) 1 ≠ w := Ne.symm hwu
        have hvw : Finsupp.single (1 : Fin 2) 1 ≠ w := Ne.symm hwv
        simp [Ne.symm hw0, huw, hvw, hcoeff0]

lemma linear_zeros_le_four {S : Finset ℝ²} (hnc : NonCollinearFor 5 (S : Set ℝ²))
    {Q : MvPolynomial (Fin 2) ℝ} (hQ1 : 1 ≤ Q.totalDegree) (hQle : Q.totalDegree ≤ 1) :
    (S.filter (fun x => eval (fun i => x i) Q = 0)).card ≤ 4 := by
  obtain ⟨a, b, c, hQeq⟩ := affine_form_of_deg_le_one hQle
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    obtain ⟨ha, hb⟩ := not_or.mp h
    have ha0 : a = 0 := not_not.mp ha
    have hb0 : b = 0 := not_not.mp hb
    rw [ha0, hb0, map_zero, zero_mul, zero_mul, add_zero, add_zero] at hQeq
    rw [hQeq, totalDegree_C] at hQ1
    omega
  by_contra hgt
  have h5 : 5 ≤ (S.filter (fun x => eval (fun i => x i) Q = 0)).card := by omega
  obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq h5
  have hWS : (W : Set ℝ²) ⊆ (S : Set ℝ²) := fun x hx => (Finset.mem_filter.mp (hWsub hx)).1
  have hWQ : ∀ x ∈ W, c + a * x 0 + b * x 1 = 0 := by
    intro x hx
    have h0 := (Finset.mem_filter.mp (hWsub hx)).2
    rw [hQeq] at h0
    simpa [eval_C, eval_X, map_add, map_mul] using h0
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  have hp₀Q := hWQ p₀ hp₀
  have hWcol : Collinear ℝ (W : Set ℝ²) := by
    rw [collinear_iff_of_mem (show p₀ ∈ (W : Set ℝ²) from hp₀)]
    let v : ℝ² := EuclideanSpace.single 0 (-b) + EuclideanSpace.single 1 a
    refine ⟨v, fun x hx => ?_⟩
    have hxQ := hWQ x hx
    rcases hab with ha | hb
    · refine ⟨(x 1 - p₀ 1) / a, ?_⟩
      ext i
      fin_cases i
      · change x 0 = ((x 1 - p₀ 1) / a) * (v 0) + p₀ 0
        have hv0 : v 0 = -b := by simp [v]
        rw [hv0]
        field_simp [ha]
        linarith
      · change x 1 = ((x 1 - p₀ 1) / a) * (v 1) + p₀ 1
        have hv1 : v 1 = a := by simp [v]
        rw [hv1]
        field_simp [ha]
        ring
    · refine ⟨(x 0 - p₀ 0) / (-b), ?_⟩
      have hnb : -b ≠ 0 := neg_ne_zero.mpr hb
      ext i
      fin_cases i
      · change x 0 = ((x 0 - p₀ 0) / (-b)) * (v 0) + p₀ 0
        have hv0 : v 0 = -b := by simp [v]
        rw [hv0]
        field_simp [hnb]
        ring
      · change x 1 = ((x 0 - p₀ 0) / (-b)) * (v 1) + p₀ 1
        have hv1 : v 1 = a := by simp [v]
        rw [hv1]
        field_simp [hnb]
        linarith
  exact hnc (W : Set ℝ²) hWS W.finite_toSet (by rw [Set.ncard_coe_finset]; exact hWcard) hWcol

lemma cover_pigeonhole {α β : Type*} [DecidableEq α] [DecidableEq β]
    {I : Finset α} {X : Finset β} {f : α → Finset β}
    (hcov : X ⊆ I.biUnion f) (hX : X.Nonempty) :
    ∃ i ∈ I, X.card ≤ I.card * (f i).card := by
  have hI_ne : I.Nonempty := by
    obtain ⟨x, hx⟩ := hX
    obtain ⟨i, hi, _⟩ := Finset.mem_biUnion.mp (hcov hx)
    exact ⟨i, hi⟩
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image I (fun i => (f i).card) hI_ne
  refine ⟨i₀, hi₀, ?_⟩
  calc
    X.card ≤ (I.biUnion f).card := Finset.card_le_card hcov
    _ ≤ ∑ i ∈ I, (f i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ I, (f i₀).card := Finset.sum_le_sum fun i hi => hmax i hi
    _ = I.card * (f i₀).card := by simp

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 d m hm τ hτ
  let D : ℕ := max d 1
  have hD1 : 1 ≤ D := le_max_right d 1
  have hdD : d ≤ D := le_max_left d 1
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  let τ₁ : ℝ := τ / (4 * (D : ℝ))
  let τ₂ : ℝ := τ / (4 * (D : ℝ) ^ 2)
  have hτ₁ : 0 < τ₁ := by positivity
  have hτ₂ : 0 < τ₂ := by positivity
  obtain ⟨C₁, hC₁, N₁, h1'⟩ := h1 d m hm τ₁ hτ₁
  obtain ⟨C₂, hC₂, N₂, h2'⟩ := h2 d m hm τ₂ hτ₂
  let N₀ : ℕ := Nat.ceil (8 * (D : ℝ) / τ) + 1
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), max (max N₁ N₂) N₀, ?_⟩
  intro S T hNS hTS hnc F hFdeg hFne hTcard hsec
  have hN1 : N₁ ≤ S.card := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hNS
  have hN2 : N₂ ≤ S.card := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hNS
  have hN0 : N₀ ≤ S.card := (le_max_right _ _).trans hNS
  have hSpos : 0 < S.card := by
    have : 1 ≤ N₀ := Nat.succ_le_succ (Nat.zero_le _)
    omega
  have h8D : 8 * (D : ℝ) ≤ τ * (S.card : ℝ) := by
    have h1 : 8 * (D : ℝ) / τ ≤ (S.card : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (8 * (D : ℝ) / τ) ≤ S.card by omega))
    exact ((div_le_iff₀ hτ).mp h1).trans_eq (mul_comm _ _)
  have hT_ne : T.Nonempty := by
    have hpos : (0 : ℝ) < (T.card : ℝ) := lt_of_lt_of_le (by positivity) hTcard
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  have hF0 : F ≠ 0 := by
    obtain ⟨p₀, hp₀⟩ := hT_ne
    intro h0
    apply hFne p₀ hp₀
    simp [h0]
  obtain ⟨P, hPprop, hPsum, hPzero⟩ := irreducible_decomp d F hF0 hFdeg
  have hPcard : P.card ≤ D := by
    have h1 : P.card ≤ ∑ Q ∈ P, Q.totalDegree := by
      calc
        P.card = ∑ _Q ∈ P, 1 := by simp
        _ ≤ ∑ Q ∈ P, Q.totalDegree := Finset.sum_le_sum fun Q hQ => (hPprop Q hQ).2.2
    omega
  let P_lin : Finset (MvPolynomial (Fin 2) ℝ) := P.filter (fun Q => Q.totalDegree ≤ 1)
  let P_nl : Finset (MvPolynomial (Fin 2) ℝ) := P.filter (fun Q => 2 ≤ Q.totalDegree)
  let Z_lin : Finset ℝ² := S.filter (fun x => ∃ Q ∈ P_lin, eval (fun i => x i) Q = 0)
  have hZlin_card : Z_lin.card ≤ 4 * D := by
    have hsub : Z_lin ⊆ P_lin.biUnion (fun Q => S.filter (fun x => eval (fun i => x i) Q = 0)) := by
      intro x hx
      obtain ⟨hxS, Q, hQP, hQx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_biUnion.mpr ⟨Q, hQP, Finset.mem_filter.mpr ⟨hxS, hQx⟩⟩
    calc
      Z_lin.card ≤ (P_lin.biUnion (fun Q => S.filter (fun x => eval (fun i => x i) Q = 0))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ Q ∈ P_lin, (S.filter (fun x => eval (fun i => x i) Q = 0)).card := Finset.card_biUnion_le
      _ ≤ ∑ _Q ∈ P_lin, 4 := Finset.sum_le_sum fun Q hQ => by
            obtain ⟨hQP, hQle⟩ := Finset.mem_filter.mp hQ
            exact linear_zeros_le_four hnc (hPprop Q hQP).2.2 hQle
      _ = P_lin.card * 4 := by simp
      _ ≤ P.card * 4 := Nat.mul_le_mul_right 4 (Finset.card_le_card (Finset.filter_subset _ _))
      _ ≤ 4 * D := by omega
  -- For every p in T, after removing lines meeting Z_lin, we still have >= (τ/2)|S| lines
  have hclean : ∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²),
      (τ / 2) * (S.card : ℝ) ≤ (A.card : ℝ) ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        ((∃ Q ∈ P_nl, 2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) Q = 0)).card) ∨
         (∃ Q₁ ∈ P_nl, ∃ Q₂ ∈ P_nl, Q₁ ≠ Q₂ ∧ ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ∈ L ∧ y ∈ L ∧
            eval (fun i => x i) Q₁ = 0 ∧ eval (fun i => y i) Q₂ = 0)) := by
    intro p hpT
    obtain ⟨A, hAcard, hA⟩ := hsec p hpT
    let Abad := A.filter (fun L => ∃ x ∈ Z_lin, x ∈ L)
    let Agood := A.filter (fun L => ¬ ∃ x ∈ Z_lin, x ∈ L)
    have hAbad_le : Abad.card ≤ Z_lin.card := by
      let pick : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
        if h : ∃ x ∈ Z_lin, x ∈ L then Classical.choose h else p
      have hpick_mem : ∀ L ∈ Abad, pick L ∈ Z_lin ∧ pick L ∈ L := by
        intro L hL
        have hex : ∃ x ∈ Z_lin, x ∈ L := (Finset.mem_filter.mp hL).2
        simp only [pick, dif_pos hex]
        exact Classical.choose_spec hex
      have hpick_inj : Set.InjOn pick (Abad : Set (AffineSubspace ℝ ℝ²)) := by
        intro L₁ hL₁ L₂ hL₂ hEq
        have h1 := hpick_mem L₁ hL₁
        have h2 := hpick_mem L₂ hL₂
        have hne : pick L₁ ≠ p := by
          intro hxp
          have hmemZ := h1.1
          obtain ⟨_, Q, hQP, hQx⟩ := Finset.mem_filter.mp hmemZ
          have hQmem : Q ∈ P := (Finset.mem_filter.mp hQP).1
          have hFzero : eval (fun i => (pick L₁) i) F = 0 := (hPzero (pick L₁)).mpr ⟨Q, hQmem, hQx⟩
          exact hFne p hpT (hxp ▸ hFzero)
        have hA1 := hA L₁ (Finset.mem_filter.mp hL₁).1
        have hA2 := hA L₂ (Finset.mem_filter.mp hL₂).1
        exact (line_through hA1.2.1 hA1.1 h1.2 hne.symm).symm.trans
          (line_through hA2.2.1 hA2.1 (hEq ▸ h2.2) hne.symm)
      calc
        Abad.card = (Abad.image pick).card := (Finset.card_image_of_injOn hpick_inj).symm
        _ ≤ Z_lin.card := Finset.card_le_card fun x hx => by
              obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hx
              exact (hpick_mem L hL).1
    have hsplit := Finset.card_filter_add_card_filter_not (s := A) (p := fun L => ∃ x ∈ Z_lin, x ∈ L)
    have hAgood_card : (τ / 2) * (S.card : ℝ) ≤ (Agood.card : ℝ) := by
      have hsplitR : (Abad.card : ℝ) + (Agood.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hsplit
      have hbadR : (Abad.card : ℝ) ≤ 4 * (D : ℝ) := by exact_mod_cast hAbad_le.trans hZlin_card
      linarith
    refine ⟨Agood, hAgood_card, fun L hL => ?_⟩
    obtain ⟨hLA, hLnot⟩ := Finset.mem_filter.mp hL
    obtain ⟨hpL, hL4, h2z⟩ := hA L hLA
    refine ⟨hpL, hL4, ?_⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < (S.filter (fun z => z ∈ L ∧ eval (fun i => z i) F = 0)).card by omega)
    obtain ⟨hxS, hxL, hxF⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyS, hyL, hyF⟩ := Finset.mem_filter.mp hy
    obtain ⟨Qx, hQxP, hQxx⟩ := (hPzero x).mp hxF
    obtain ⟨Qy, hQyP, hQyy⟩ := (hPzero y).mp hyF
    have hQx_nl : Qx ∈ P_nl := by
      refine Finset.mem_filter.mpr ⟨hQxP, ?_⟩
      by_contra hlt
      have hQx_lin : Qx ∈ P_lin := Finset.mem_filter.mpr ⟨hQxP, by omega⟩
      exact hLnot ⟨x, Finset.mem_filter.mpr ⟨hxS, Qx, hQx_lin, hQxx⟩, hxL⟩
    have hQy_nl : Qy ∈ P_nl := by
      refine Finset.mem_filter.mpr ⟨hQyP, ?_⟩
      by_contra hlt
      have hQy_lin : Qy ∈ P_lin := Finset.mem_filter.mpr ⟨hQyP, by omega⟩
      exact hLnot ⟨y, Finset.mem_filter.mpr ⟨hyS, Qy, hQy_lin, hQyy⟩, hyL⟩
    by_cases hQeq : Qx = Qy
    · refine Or.inl ⟨Qx, hQx_nl, ?_⟩
      have hsub2 : ({x, y} : Finset ℝ²) ⊆ S.filter (fun z => z ∈ L ∧ eval (fun i => z i) Qx = 0) := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzy
        · exact Finset.mem_filter.mpr ⟨hxS, hxL, hQxx⟩
        · rw [Finset.mem_singleton.mp hzy]
          exact Finset.mem_filter.mpr ⟨hyS, hyL, hQeq ▸ hQyy⟩
      calc
        2 = ({x, y} : Finset ℝ²).card := (Finset.card_pair hxy).symm
        _ ≤ _ := Finset.card_le_card hsub2
    · exact Or.inr ⟨Qx, hQx_nl, Qy, hQy_nl, hQeq, x, hxS, y, hyS, hxy, hxL, hyL, hQxx, hQyy⟩
  -- Split T into intra-component T1 and cross-component T2
  let isIntra : AffineSubspace ℝ ℝ² → Prop :=
    fun L => ∃ Q ∈ P_nl, 2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) Q = 0)).card
  let isCross : AffineSubspace ℝ ℝ² → Prop :=
    fun L => ∃ Q₁ ∈ P_nl, ∃ Q₂ ∈ P_nl, Q₁ ≠ Q₂ ∧ ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ∈ L ∧ y ∈ L ∧
      eval (fun i => x i) Q₁ = 0 ∧ eval (fun i => y i) Q₂ = 0
  let T₁ := T.filter fun p => ∃ A : Finset (AffineSubspace ℝ ℝ²), (τ / 4) * (S.card : ℝ) ≤ (A.card : ℝ) ∧
    ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ isIntra L
  let T₂ := T.filter fun p => ∃ A : Finset (AffineSubspace ℝ ℝ²), (τ / 4) * (S.card : ℝ) ≤ (A.card : ℝ) ∧
    ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ isCross L
  have hTcov : T ⊆ T₁ ∪ T₂ := by
    intro p hpT
    obtain ⟨A, hAcard, hA⟩ := hclean p hpT
    let A₁ := A.filter isIntra
    let A₂ := A.filter isCross
    have hAcov : A ⊆ A₁ ∪ A₂ := fun L hL => by
      rcases (hA L hL).2.2 with hi | hc
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hi⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hc⟩)
    have hcard_le : (A.card : ℝ) ≤ (A₁.card : ℝ) + (A₂.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hAcov).trans (Finset.card_union_le A₁ A₂)
    by_cases h1ge : (τ / 4) * (S.card : ℝ) ≤ (A₁.card : ℝ)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpT, A₁, h1ge, fun L hL => by
        obtain ⟨hLA, hi⟩ := Finset.mem_filter.mp hL
        exact ⟨(hA L hLA).1, (hA L hLA).2.1, hi⟩⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpT, A₂, by linarith, fun L hL => ?_⟩)
      obtain ⟨hLA, hc⟩ := Finset.mem_filter.mp hL
      exact ⟨(hA L hLA).1, (hA L hLA).2.1, hc⟩
  have hTsplit : (τ / 2) * (S.card : ℝ) ≤ (T₁.card : ℝ) ∨ (τ / 2) * (S.card : ℝ) ≤ (T₂.card : ℝ) := by
    have hcard_le : (T.card : ℝ) ≤ (T₁.card : ℝ) + (T₂.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hTcov).trans (Finset.card_union_le T₁ T₂)
    by_cases h : (τ / 2) * (S.card : ℝ) ≤ (T₁.card : ℝ)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hPnl_le : P_nl.card ≤ D := (Finset.card_le_card (Finset.filter_subset _ _)).trans hPcard
  rcases hTsplit with hT₁_ge | hT₂_ge
  · -- Case 1: intra-component pigeonhole over P_nl
    have hT₁_ne : T₁.Nonempty := Finset.card_pos.mp (by
      have hpos : (0 : ℝ) < (T₁.card : ℝ) := lt_of_lt_of_le (by positivity) hT₁_ge
      exact_mod_cast hpos)
    let T1of : MvPolynomial (Fin 2) ℝ → Finset ℝ² := fun Q =>
      T₁.filter fun p => ∃ A : Finset (AffineSubspace ℝ ℝ²), τ₁ * (S.card : ℝ) ≤ (A.card : ℝ) ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) Q = 0)).card
    have hT1cov : T₁ ⊆ P_nl.biUnion T1of := by
      intro p hp
      obtain ⟨_, A, hAcard, hA⟩ := Finset.mem_filter.mp hp
      have hA_ne : A.Nonempty := Finset.card_pos.mp (by
        have hpos : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le (by positivity) hAcard
        exact_mod_cast hpos)
      have hAcov : A ⊆ P_nl.biUnion (fun Q => A.filter (fun L =>
          2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) Q = 0)).card)) := by
        intro L hL
        obtain ⟨Q, hQP, h2Q⟩ := (hA L hL).2.2
        exact Finset.mem_biUnion.mpr ⟨Q, hQP, Finset.mem_filter.mpr ⟨hL, h2Q⟩⟩
      obtain ⟨Q, hQP, hQcard⟩ := cover_pigeonhole hAcov hA_ne
      refine Finset.mem_biUnion.mpr ⟨Q, hQP, Finset.mem_filter.mpr ⟨hp,
        A.filter (fun L => 2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) Q = 0)).card), ?_, ?_⟩⟩
      · have hQcardR : (A.card : ℝ) ≤ (D : ℝ) *
            ((A.filter (fun L => 2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) Q = 0)).card)).card : ℝ) := by
          have h1 : A.card ≤ D * (A.filter (fun L => 2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) Q = 0)).card)).card :=
            hQcard.trans (Nat.mul_le_mul_right _ hPnl_le)
          exact_mod_cast h1
        dsimp [τ₁]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith
      · intro L hL
        obtain ⟨hLA, h2Q⟩ := Finset.mem_filter.mp hL
        exact ⟨(hA L hLA).1, (hA L hLA).2.1, h2Q⟩
    obtain ⟨Q₀, hQ₀nl, hT1card⟩ := cover_pigeonhole hT1cov hT₁_ne
    obtain ⟨hQ₀P, hQ₀deg2⟩ := Finset.mem_filter.mp hQ₀nl
    obtain ⟨hQ₀irr, hQ₀dvd, _⟩ := hPprop Q₀ hQ₀P
    have hQ₀degd : Q₀.totalDegree ≤ d :=
      (totalDegree_le_of_dvd_of_isDomain hQ₀dvd hF0).trans hFdeg
    let T' := T1of Q₀
    have hT'sub : T' ⊆ T := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hT'card : τ₁ * (S.card : ℝ) ≤ (T'.card : ℝ) := by
      have h1 : T₁.card ≤ D * T'.card := hT1card.trans (Nat.mul_le_mul_right _ hPnl_le)
      have h1R : (T₁.card : ℝ) ≤ (D : ℝ) * (T'.card : ℝ) := by exact_mod_cast h1
      dsimp [τ₁]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    have hQ₀_zero_F : ∀ x : ℝ², eval (fun i => x i) Q₀ = 0 → eval (fun i => x i) F = 0 :=
      fun x hx => (hPzero x).mpr ⟨Q₀, hQ₀P, hx⟩
    have hQ₀_ne_T' : ∀ p ∈ T', eval (fun i => p i) Q₀ ≠ 0 :=
      fun p hp h0 => hFne p (hT'sub hp) (hQ₀_zero_F p h0)
    obtain ⟨W, U, hUT', hUcard, hWsub, hWcard, hWfst, hWsnd, hUprop⟩ :=
      h1' S T' hN1 (hT'sub.trans hTS) hnc Q₀ hQ₀irr hQ₀deg2 hQ₀degd hQ₀_ne_T' hT'card
        (fun p hp => (Finset.mem_filter.mp hp).2)
    refine ⟨W, U, hUT'.trans hT'sub, hUcard.trans (Nat.mul_le_mul_right _ (le_max_left _ _)),
      hWsub, hWcard, hWfst, hWsnd, fun p hpU => ?_⟩
    obtain ⟨q, hqT', hpq, hqW⟩ := hUprop p hpU
    refine ⟨q, hT'sub hqT', hpq, fun v hv => ?_⟩
    obtain ⟨hv1, hv2, w, hwS, hwQ, hw1, hw2, hwnot, hwl1, hwl2, hL1, hL2⟩ := hqW v hv
    exact ⟨hQ₀_zero_F v.1 hv1, hQ₀_zero_F v.2 hv2,
      w, hwS, hQ₀_zero_F w hwQ, hw1, hw2, hwnot, hwl1, hwl2, hL1, hL2⟩
  · -- Case 2: cross-component pigeonhole over P_nl.offDiag
    have hT₂_ne : T₂.Nonempty := Finset.card_pos.mp (by
      have hpos : (0 : ℝ) < (T₂.card : ℝ) := lt_of_lt_of_le (by positivity) hT₂_ge
      exact_mod_cast hpos)
    have hoff_le : P_nl.offDiag.card ≤ D ^ 2 := by
      have h1 : P_nl.offDiag.card ≤ P_nl.card * P_nl.card := by
        calc
          P_nl.offDiag.card ≤ (P_nl ×ˢ P_nl).card := Finset.card_le_card fun x hx =>
            Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp hx).1, (Finset.mem_offDiag.mp hx).2.1⟩
          _ = P_nl.card * P_nl.card := Finset.card_product P_nl P_nl
      have h2 : P_nl.card * P_nl.card ≤ D * D := Nat.mul_le_mul hPnl_le hPnl_le
      simpa [sq] using h1.trans h2
    let T2of : (MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ) → Finset ℝ² := fun Qp =>
      T₂.filter fun p => ∃ A : Finset (AffineSubspace ℝ ℝ²), τ₂ * (S.card : ℝ) ≤ (A.card : ℝ) ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ∈ L ∧ y ∈ L ∧
            eval (fun i => x i) Qp.1 = 0 ∧ eval (fun i => y i) Qp.2 = 0
    have hT2cov : T₂ ⊆ P_nl.offDiag.biUnion T2of := by
      intro p hp
      obtain ⟨_, A, hAcard, hA⟩ := Finset.mem_filter.mp hp
      have hA_ne : A.Nonempty := Finset.card_pos.mp (by
        have hpos : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le (by positivity) hAcard
        exact_mod_cast hpos)
      have hAcov : A ⊆ P_nl.offDiag.biUnion (fun Qp => A.filter (fun L =>
          ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ∈ L ∧ y ∈ L ∧
            eval (fun i => x i) Qp.1 = 0 ∧ eval (fun i => y i) Qp.2 = 0)) := by
        intro L hL
        obtain ⟨Q₁, hQ₁, Q₂, hQ₂, hne, x, hxS, y, hyS, hxy, hxL, hyL, hx1, hy2⟩ := (hA L hL).2.2
        exact Finset.mem_biUnion.mpr ⟨(Q₁, Q₂), Finset.mem_offDiag.mpr ⟨hQ₁, hQ₂, hne⟩,
          Finset.mem_filter.mpr ⟨hL, x, hxS, y, hyS, hxy, hxL, hyL, hx1, hy2⟩⟩
      obtain ⟨Qp, hQp, hQpcard⟩ := cover_pigeonhole hAcov hA_ne
      refine Finset.mem_biUnion.mpr ⟨Qp, hQp, Finset.mem_filter.mpr ⟨hp,
        A.filter (fun L => ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ∈ L ∧ y ∈ L ∧
          eval (fun i => x i) Qp.1 = 0 ∧ eval (fun i => y i) Qp.2 = 0), ?_, ?_⟩⟩
      · have hQpcardR : (A.card : ℝ) ≤ (D : ℝ) ^ 2 *
            ((A.filter (fun L => ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ∈ L ∧ y ∈ L ∧
              eval (fun i => x i) Qp.1 = 0 ∧ eval (fun i => y i) Qp.2 = 0)).card : ℝ) := by
          have h1 : A.card ≤ D ^ 2 * _ := hQpcard.trans (Nat.mul_le_mul_right _ hoff_le)
          exact_mod_cast h1
        dsimp [τ₂]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith
      · intro L hL
        obtain ⟨hLA, hxy⟩ := Finset.mem_filter.mp hL
        exact ⟨(hA L hLA).1, (hA L hLA).2.1, hxy⟩
    obtain ⟨⟨Q₁, Q₂⟩, hQ12, hT2card⟩ := cover_pigeonhole hT2cov hT₂_ne
    obtain ⟨hQ₁nl, hQ₂nl, hQ12ne⟩ := Finset.mem_offDiag.mp hQ12
    obtain ⟨hQ₁P, hQ₁deg2⟩ := Finset.mem_filter.mp hQ₁nl
    obtain ⟨hQ₂P, hQ₂deg2⟩ := Finset.mem_filter.mp hQ₂nl
    obtain ⟨hQ₁irr, _, _⟩ := hPprop Q₁ hQ₁P
    obtain ⟨hQ₂irr, _, _⟩ := hPprop Q₂ hQ₂P
    have hdeg_sum : Q₁.totalDegree + Q₂.totalDegree ≤ d := by
      have hpair_sub : ({Q₁, Q₂} : Finset (MvPolynomial (Fin 2) ℝ)) ⊆ P := by
        intro Q hQ
        rcases Finset.mem_insert.mp hQ with rfl | h2
        · exact hQ₁P
        · rw [Finset.mem_singleton.mp h2]; exact hQ₂P
      have h1 : Q₁.totalDegree + Q₂.totalDegree = ∑ Q ∈ ({Q₁, Q₂} : Finset (MvPolynomial (Fin 2) ℝ)), Q.totalDegree := by
        rw [Finset.sum_pair hQ12ne]
      have h2 : ∑ Q ∈ ({Q₁, Q₂} : Finset (MvPolynomial (Fin 2) ℝ)), Q.totalDegree ≤ ∑ Q ∈ P, Q.totalDegree :=
        Finset.sum_le_sum_of_subset hpair_sub
      omega
    let T' := T2of (Q₁, Q₂)
    have hT'sub : T' ⊆ T := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hT'card : τ₂ * (S.card : ℝ) ≤ (T'.card : ℝ) := by
      have h1 : T₂.card ≤ D ^ 2 * T'.card := hT2card.trans (Nat.mul_le_mul_right _ hoff_le)
      have h1R : (T₂.card : ℝ) ≤ (D : ℝ) ^ 2 * (T'.card : ℝ) := by exact_mod_cast h1
      dsimp [τ₂]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    have hQ12_zero_F : ∀ x : ℝ²,
        (eval (fun i => x i) Q₁ = 0 ∨ eval (fun i => x i) Q₂ = 0) → eval (fun i => x i) F = 0 := by
      intro x hx
      rcases hx with h1 | h2
      · exact (hPzero x).mpr ⟨Q₁, hQ₁P, h1⟩
      · exact (hPzero x).mpr ⟨Q₂, hQ₂P, h2⟩
    have hQ12_ne_T' : ∀ p ∈ T', eval (fun i => p i) Q₁ ≠ 0 ∧ eval (fun i => p i) Q₂ ≠ 0 :=
      fun p hp => ⟨fun h1 => hFne p (hT'sub hp) (hQ12_zero_F p (Or.inl h1)),
                   fun h2 => hFne p (hT'sub hp) (hQ12_zero_F p (Or.inr h2))⟩
    obtain ⟨W, U, hUT', hUcard, hWsub, hWcard, hWfst, hWsnd, hUprop⟩ :=
      h2' S T' hN2 (hT'sub.trans hTS) hnc Q₁ Q₂ hQ₁irr hQ₂irr hQ12ne hQ₁deg2 hQ₂deg2 hdeg_sum
        hQ12_ne_T' hT'card (fun p hp => (Finset.mem_filter.mp hp).2)
    refine ⟨W, U, hUT'.trans hT'sub, hUcard.trans (Nat.mul_le_mul_right _ (le_max_right _ _)),
      hWsub, hWcard, hWfst, hWsnd, fun p hpU => ?_⟩
    obtain ⟨q, hqT', hpq, hqW⟩ := hUprop p hpU
    refine ⟨q, hT'sub hqT', hpq, fun v hv => ?_⟩
    obtain ⟨hv1, hv2, w, hwS, hwQ, hw1, hw2, hwnot, hwl1, hwl2, hL1, hL2⟩ := hqW v hv
    exact ⟨hQ12_zero_F v.1 hv1, hQ12_zero_F v.2 hv2,
      w, hwS, hQ12_zero_F w hwQ, hw1, hw2, hwnot, hwl1, hwl2, hL1, hL2⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1
