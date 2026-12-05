import OMAReductions.R_Erdos101_erdos_101_R1

/-!
# Inversive quadratic curve pullback for bounded-degree algebraic capture

Reduces `Erdos101.erdos_101.R1.H1` (bounded-degree algebraic curve capture for dense
four-point-line configurations) via unit-circle inversion `ι(x, y) = (x / (x^2 + y^2),
y / (x^2 + y^2))` about an off-arrangement center `o ∈ ℝ²`.

Unconditionally proved below:
1. Exact unit-circle inversion pullback (`inversion_pullback_poly`): clearing denominators
   by `(X_0^2 + X_1^2)^d` pulls back any nonzero bivariate polynomial `G : MvPolynomial (Fin 2) ℝ`
   of total degree at most `d` to an explicit nonzero polynomial `F` of total degree at most
   `2 * d` satisfying `eval p F = (p 0 ^ 2 + p 1 ^ 2) ^ d * eval (ι p) G` for every `p ≠ 0`.
   Non-vanishing `F ≠ 0` is proved algebraically by exhibiting the unique lexicographically
   maximal monomial of `F` arising from the minimal-degree maximal-`x`-exponent term of `G`.
2. Translation pullback (`translate_pullback_poly`): translating by `-o` pulls back any
   nonzero polynomial of total degree `≤ D` to a nonzero polynomial of total degree `≤ D`.
3. Composition (`inversive_translated_pullback`): any degree-`≤ d` algebraic curve capturing
   a positive proportion of the inverted configuration `(S - o).image ι` pulls back to a
   nonzero curve of degree `≤ 2 * d` capturing the exact same proportion of `T`.

This splits `OMA.R_Erdos101_erdos_101_R1.H1` into:
- `H1`: off-arrangement inversion center extraction, converting `(S, T)` into a five-circle-free
  origin-avoiding configuration `(S_inv, T_inv)` where every `u ∈ T_inv` lies on linearly many
  four-point origin circles of `S_inv`;
- `H2`: bounded-degree algebraic curve capture for dense four-point origin-circle configurations.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R7

open EuclideanGeometry MvPolynomial
open scoped Classical Finset

/-- Off-arrangement unit-circle inversion extraction: given five-free `(S, T)` with `T ⊆ S`,
`|T| ≥ τ |S|`, and every `p ∈ T` on `≥ τ |S|` four-point lines of `S`, there exists a center
`o ∈ ℝ²` avoiding `S` such that the inverted configuration `S_inv = S.image (ι ∘ (· - o))`
and `T_inv = T.image (ι ∘ (· - o))` has no 5 points on any origin circle
`a * (u 0^2 + u 1^2) + b * u 0 + c * u 1 = 0` (`(b, c) ≠ (0, 0)`) and every `u ∈ T_inv` lies
on `≥ τ |S|` distinct four-point origin circles of `S_inv`. -/
def H1 : Prop :=
  ∀ τ : ℝ, 0 < τ →
    ∀ S T : Finset ℝ², T ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * (S.card : ℝ) ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∃ o : ℝ², (∀ p ∈ S, p ≠ o) ∧
        let ιo : ℝ² → ℝ² := fun p =>
          let r2 : ℝ := (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2
          ((p 0 - o 0) / r2) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
          ((p 1 - o 1) / r2) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
        let Sinv : Finset ℝ² := S.image ιo
        let Tinv : Finset ℝ² := T.image ιo
        Sinv.card = S.card ∧ Tinv.card = T.card ∧
        (∀ u ∈ Sinv, u 0 ^ 2 + u 1 ^ 2 ≠ 0) ∧
        (∀ a b c : ℝ, (b ≠ 0 ∨ c ≠ 0) →
          (Sinv.filter (fun u => a * (u 0 ^ 2 + u 1 ^ 2) + b * u 0 + c * u 1 = 0)).card ≤ 4) ∧
        (∀ u ∈ Tinv, ∃ C : Finset (ℝ × ℝ × ℝ), τ * (Sinv.card : ℝ) ≤ C.card ∧
          ∀ abc ∈ C, (abc.2.1 ≠ 0 ∨ abc.2.2 ≠ 0) ∧
            abc.1 * (u 0 ^ 2 + u 1 ^ 2) + abc.2.1 * u 0 + abc.2.2 * u 1 = 0 ∧
            (Sinv.filter (fun v => abc.1 * (v 0 ^ 2 + v 1 ^ 2) + abc.2.1 * v 0 + abc.2.2 * v 1 = 0)).card = 4)

/-- Bounded-degree algebraic curve capture for dense four-point origin-circle configurations:
any sufficiently large origin-avoiding set `Sinv` with no 5 points on any origin circle and
a subset `Tinv ⊆ Sinv` of density `≥ τ` whose points each lie on `≥ τ |Sinv|` four-point
origin circles places a positive proportion of `Tinv` on a nonzero bounded-degree curve. -/
def H2 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ Sinv Tinv : Finset ℝ², N ≤ Sinv.card → Tinv ⊆ Sinv →
      τ * (Sinv.card : ℝ) ≤ Tinv.card →
      (∀ u ∈ Sinv, u 0 ^ 2 + u 1 ^ 2 ≠ 0) →
      (∀ a b c0 : ℝ, (b ≠ 0 ∨ c0 ≠ 0) →
        (Sinv.filter (fun u => a * (u 0 ^ 2 + u 1 ^ 2) + b * u 0 + c0 * u 1 = 0)).card ≤ 4) →
      (∀ u ∈ Tinv, ∃ C : Finset (ℝ × ℝ × ℝ), τ * (Sinv.card : ℝ) ≤ C.card ∧
        ∀ abc ∈ C, (abc.2.1 ≠ 0 ∨ abc.2.2 ≠ 0) ∧
          abc.1 * (u 0 ^ 2 + u 1 ^ 2) + abc.2.1 * u 0 + abc.2.2 * u 1 = 0 ∧
          (Sinv.filter (fun v => abc.1 * (v 0 ^ 2 + v 1 ^ 2) + abc.2.1 * v 0 + abc.2.2 * v 1 = 0)).card = 4) →
      ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ d ∧
        c * (Sinv.card : ℝ) ≤ (Tinv.filter (fun u => eval (fun i => u i) G = 0)).card

lemma finsupp_fin2_sum (v : Fin 2 →₀ ℕ) :
    v.sum (fun _ k => k) = v 0 + v 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp [Fin.sum_univ_two]

lemma support_sum_le_totalDegree {G : MvPolynomial (Fin 2) ℝ} {v : Fin 2 →₀ ℕ}
    (hv : v ∈ G.support) : v 0 + v 1 ≤ G.totalDegree := by
  have hle : v.sum (fun _ k => k) ≤ G.totalDegree := le_totalDegree hv
  rwa [finsupp_fin2_sum] at hle

lemma eval_monomial_fin2 (v : Fin 2 →₀ ℕ) (c : ℝ) (x : Fin 2 → ℝ) :
    eval x (monomial v c) = c * (x 0) ^ (v 0) * (x 1) ^ (v 1) := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [Fin.prod_univ_two, mul_assoc]

lemma monomial_fin2_mul_sum_pow (v : Fin 2 →₀ ℕ) (c : ℝ) (k : ℕ) :
    monomial v c * ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        monomial (v + Finsupp.single (0 : Fin 2) (2 * j) + Finsupp.single (1 : Fin 2) (2 * (k - j)))
          (c * (k.choose j : ℝ)) := by
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hx0 : ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2) ^ j =
      monomial (Finsupp.single (0 : Fin 2) (2 * j)) (1 : ℝ) := by
    rw [← pow_mul, X_pow_eq_monomial]
  have hx1 : ((X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2) ^ (k - j) =
      monomial (Finsupp.single (1 : Fin 2) (2 * (k - j))) (1 : ℝ) := by
    rw [← pow_mul, X_pow_eq_monomial]
  have hcast : ((k.choose j : ℕ) : MvPolynomial (Fin 2) ℝ) = C (k.choose j : ℝ) := by simp
  rw [hx0, hx1, hcast, ← mul_assoc, monomial_mul, monomial_mul, mul_one, mul_one,
    mul_comm _ (C _), ← smul_eq_C_mul, smul_monomial, smul_eq_mul, add_assoc, mul_comm c]

/-- Clearing denominators under unit-circle inversion `ι(x, y) = (x / (x^2 + y^2), y / (x^2 + y^2))`
pulls back any nonzero bivariate polynomial `G` of total degree `≤ d` to a nonzero polynomial `F`
of total degree `≤ 2 * d` satisfying `eval p F = (p 0 ^ 2 + p 1 ^ 2) ^ d * eval (ι p) G`. -/
theorem inversion_pullback_poly (G : MvPolynomial (Fin 2) ℝ) (d : ℕ)
    (hG : G ≠ 0) (hdeg : G.totalDegree ≤ d) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 2 * d ∧
      ∀ p : ℝ², p 0 ^ 2 + p 1 ^ 2 ≠ 0 →
        let r2 : ℝ := p 0 ^ 2 + p 1 ^ 2
        let q : ℝ² := (p 0 / r2) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
          (p 1 / r2) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
        eval (fun i => p i) F = r2 ^ d * eval (fun i => q i) G := by
  let Q : MvPolynomial (Fin 2) ℝ := X (0 : Fin 2) ^ 2 + X 1 ^ 2
  let F : MvPolynomial (Fin 2) ℝ :=
    ∑ v ∈ G.support, monomial v (coeff v G) * Q ^ (d - (v 0 + v 1))
  have hQdeg : Q.totalDegree ≤ 2 := by
    dsimp only [Q]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_pow _ 2).trans (by simp [totalDegree_X])
    · exact (totalDegree_pow _ 2).trans (by simp [totalDegree_X])
  have hFdeg : F.totalDegree ≤ 2 * d := by
    dsimp only [F]
    refine (totalDegree_finsetSum G.support _).trans (Finset.sup_le ?_)
    intro v hv
    have hvle : v 0 + v 1 ≤ d := (support_sum_le_totalDegree hv).trans hdeg
    refine (totalDegree_mul _ _).trans ?_
    have h1 : (monomial v (coeff v G)).totalDegree ≤ v 0 + v 1 := by
      refine (totalDegree_monomial_le v (coeff v G)).trans ?_
      change v.sum (fun _ k => k) ≤ v 0 + v 1
      rw [finsupp_fin2_sum]
    have h2 : (Q ^ (d - (v 0 + v 1))).totalDegree ≤ 2 * (d - (v 0 + v 1)) := by
      refine (totalDegree_pow Q _).trans ?_
      have := Nat.mul_le_mul_left (d - (v 0 + v 1)) hQdeg
      omega
    omega
  have hFne : F ≠ 0 := by
    have hne : G.support.Nonempty := support_nonempty.mpr hG
    obtain ⟨vmin, hvmin, hmin_prop⟩ := Finset.exists_min_image G.support (fun v => v 0 + v 1) hne
    let m : ℕ := vmin 0 + vmin 1
    let Sm : Finset (Fin 2 →₀ ℕ) := G.support.filter (fun v => v 0 + v 1 = m)
    have hSm_ne : Sm.Nonempty := ⟨vmin, Finset.mem_filter.mpr ⟨hvmin, rfl⟩⟩
    obtain ⟨v0, hv0Sm, hv0_max⟩ := Finset.exists_max_image Sm (fun v => v 0) hSm_ne
    obtain ⟨hv0G, hv0m⟩ := Finset.mem_filter.mp hv0Sm
    have hv0le : m ≤ d := hv0m ▸ (support_sum_le_totalDegree hv0G).trans hdeg
    let e0 : Fin 2 →₀ ℕ := v0 + Finsupp.single (0 : Fin 2) (2 * (d - m)) + Finsupp.single (1 : Fin 2) 0
    have he0_0 : e0 0 = v0 0 + 2 * (d - m) := by simp [e0]
    have he0_1 : e0 1 = v0 1 := by simp [e0]
    have hcoeff : coeff e0 F = coeff v0 G := by
      dsimp only [F, Q]
      rw [coeff_sum, Finset.sum_eq_single v0]
      · rw [monomial_fin2_mul_sum_pow, coeff_sum, Finset.sum_eq_single (d - m)]
        · have hsub : d - (v0 0 + v0 1) = d - m := by omega
          rw [hsub, Nat.sub_self, mul_zero, Nat.choose_self, Nat.cast_one, mul_one,
            coeff_monomial, if_pos rfl]
        · intro j hj hne_j
          rw [coeff_monomial, if_neg]
          intro heq
          have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
          simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, Fin.reduceEq, add_zero,
            he0_0] at h0
          omega
        · intro hnot
          have hsub : d - (v0 0 + v0 1) = d - m := by omega
          exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · intro v hv hvv0
        rw [monomial_fin2_mul_sum_pow, coeff_sum]
        refine Finset.sum_eq_zero (fun j hj => ?_)
        rw [coeff_monomial, if_neg]
        intro heq
        have hv_ge : m ≤ v 0 + v 1 := hmin_prop v hv
        have hv_le : v 0 + v 1 ≤ d := (support_sum_le_totalDegree hv).trans hdeg
        have hj_le : j ≤ d - (v 0 + v 1) := by
          have := Finset.mem_range.mp hj; omega
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
        simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, Fin.reduceEq, add_zero,
          he0_0, he0_1] at h0 h1
        have hvm : v 0 + v 1 = m := by omega
        have hvSm : v ∈ Sm := Finset.mem_filter.mpr ⟨hv, hvm⟩
        have hv_le_v0 : v 0 ≤ v0 0 := hv0_max v hvSm
        have heq0 : v 0 = v0 0 := by omega
        have heq1 : v 1 = v0 1 := by omega
        apply hvv0
        ext i; fin_cases i
        · exact heq0
        · exact heq1
      · intro hnot; exact absurd hv0G hnot
    intro hF0
    rw [hF0, coeff_zero] at hcoeff
    exact (mem_support_iff.mp hv0G) hcoeff.symm
  refine ⟨F, hFne, hFdeg, ?_⟩
  intro p hr2 r2 q
  have hGsum : eval (fun i => q i) G =
      ∑ v ∈ G.support, eval (fun i => q i) (monomial v (coeff v G)) := by
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
  dsimp only [F]
  rw [map_sum, hGsum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  have hvle : v 0 + v 1 ≤ d := (support_sum_le_totalDegree hv).trans hdeg
  rw [map_mul, map_pow, eval_monomial_fin2, eval_monomial_fin2]
  have hQeval : eval (fun i => p i) Q = r2 := by
    simp [Q, r2]
  have hq0 : q 0 = p 0 / r2 := by simp [q]
  have hq1 : q 1 = p 1 / r2 := by simp [q]
  rw [hQeval, hq0, hq1, div_pow, div_pow]
  have hpow : r2 ^ d = r2 ^ (d - (v 0 + v 1)) * (r2 ^ v 0 * r2 ^ v 1) := by
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel hvle]
  rw [hpow]
  have hr20 : r2 ^ v 0 ≠ 0 := pow_ne_zero _ hr2
  have hr21 : r2 ^ v 1 ≠ 0 := pow_ne_zero _ hr2
  field_simp [hr20, hr21]

/-- Translating a nonzero bivariate polynomial `F` by `-o` preserves non-vanishing and total degree. -/
theorem translate_pullback_poly (F : MvPolynomial (Fin 2) ℝ) (o : ℝ²) (D : ℕ)
    (hF : F ≠ 0) (hdeg : F.totalDegree ≤ D) :
    ∃ H : MvPolynomial (Fin 2) ℝ, H ≠ 0 ∧ H.totalDegree ≤ D ∧
      ∀ p : ℝ², eval (fun i => p i) H = eval (fun i => (p - o) i) F := by
  let φ : Fin 2 → MvPolynomial (Fin 2) ℝ := fun i => X i - C (o i)
  let ψ : Fin 2 → MvPolynomial (Fin 2) ℝ := fun i => X i + C (o i)
  let H : MvPolynomial (Fin 2) ℝ := eval₂ C φ F
  have hback : ∀ P : MvPolynomial (Fin 2) ℝ, eval₂ C ψ (eval₂ C φ P) = P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [eval₂_C]
    | add p q hp hq => simp [eval₂_add, hp, hq]
    | mul_X p i hp => simp [eval₂_mul, eval₂_X, φ, ψ, eval₂_sub, eval₂_C, hp]
  have hHne : H ≠ 0 := by
    intro h0
    have hb := hback F
    change eval₂ C ψ H = F at hb
    rw [h0, eval₂_zero] at hb
    exact hF hb.symm
  have hHdeg : H.totalDegree ≤ D := by
    have hsub : H.totalDegree ≤ F.totalDegree := by
      dsimp only [H]
      rw [eval₂_eq']
      refine (totalDegree_finsetSum F.support _).trans (Finset.sup_le ?_)
      intro v hv
      have hterm : (C (coeff v F) * ∏ i : Fin 2, (φ i) ^ v i).totalDegree ≤ v 0 + v 1 := by
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add, Fin.prod_univ_two]
        refine (totalDegree_mul _ _).trans ?_
        have h0 : (φ 0 ^ v 0).totalDegree ≤ v 0 := by
          refine (totalDegree_pow _ _).trans ?_
          have hφ0 : (φ 0).totalDegree ≤ 1 :=
            (totalDegree_sub _ _).trans (max_le (by simp [totalDegree_X]) (by simp [totalDegree_C]))
          have := Nat.mul_le_mul_left (v 0) hφ0; omega
        have h1 : (φ 1 ^ v 1).totalDegree ≤ v 1 := by
          refine (totalDegree_pow _ _).trans ?_
          have hφ1 : (φ 1).totalDegree ≤ 1 :=
            (totalDegree_sub _ _).trans (max_le (by simp [totalDegree_X]) (by simp [totalDegree_C]))
          have := Nat.mul_le_mul_left (v 1) hφ1; omega
        omega
      exact hterm.trans (support_sum_le_totalDegree hv)
    exact hsub.trans hdeg
  have heval_ind : ∀ (P : MvPolynomial (Fin 2) ℝ) (p : ℝ²),
      eval (fun i => p i) (eval₂ C φ P) = eval (fun i => (p - o) i) P := by
    intro P p
    induction P using MvPolynomial.induction_on with
    | C a => simp [eval₂_C]
    | add f g hf hg => simp [eval₂_add, map_add, hf, hg]
    | mul_X f i hf => simp [eval₂_mul, eval₂_X, map_mul, φ, PiLp.sub_apply, hf]
  exact ⟨H, hHne, hHdeg, fun p => heval_ind F p⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1.H1 := by
  intro h1 h2 τ hτ
  obtain ⟨d, c, hc, N, hcap⟩ := h2 τ hτ
  refine ⟨2 * d, c, hc, N, ?_⟩
  intro S T hSN hTS hSnc hTcard hTdeg
  obtain ⟨o, ho_ne, hSinv_card, hTinv_card, hSinv_nz, hSinv_5, hTinv_deg⟩ := h1 τ hτ S T hTS hSnc hTdeg
  let ιo : ℝ² → ℝ² := fun p =>
    let r2 : ℝ := (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2
    ((p 0 - o 0) / r2) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
    ((p 1 - o 1) / r2) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
  let Sinv : Finset ℝ² := S.image ιo
  let Tinv : Finset ℝ² := T.image ιo
  have hTinv_sub : Tinv ⊆ Sinv := Finset.image_subset_image hTS
  have hTinv_ge : τ * (Sinv.card : ℝ) ≤ (Tinv.card : ℝ) := by
    rw [hSinv_card, hTinv_card]; exact hTcard
  obtain ⟨G, hGne, hGdeg, hGcap⟩ :=
    hcap Sinv Tinv (hSinv_card.symm ▸ hSN) hTinv_sub hTinv_ge hSinv_nz hSinv_5 hTinv_deg
  obtain ⟨F, hFne, hFdeg, hFeval⟩ := inversion_pullback_poly G d hGne hGdeg
  obtain ⟨H, hHne, hHdeg, hHeval⟩ := translate_pullback_poly F o (2 * d) hFne hFdeg
  refine ⟨H, hHne, hHdeg, ?_⟩
  have hsub : Tinv.filter (fun u => eval (fun i => u i) G = 0) ⊆
      (T.filter (fun p => eval (fun i => p i) H = 0)).image ιo := by
    intro u hu
    obtain ⟨huTinv, huG⟩ := Finset.mem_filter.mp hu
    obtain ⟨p, hpT, rfl⟩ := Finset.mem_image.mp huTinv
    refine Finset.mem_image_of_mem ιo (Finset.mem_filter.mpr ⟨hpT, ?_⟩)
    have hpo : p ≠ o := ho_ne p (hTS hpT)
    have hr2 : (p - o) 0 ^ 2 + (p - o) 1 ^ 2 ≠ 0 := by
      intro h0
      apply hpo
      have hx : p 0 - o 0 = 0 := by
        have : (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2 = 0 := by simpa [PiLp.sub_apply] using h0
        nlinarith
      have hy : p 1 - o 1 = 0 := by
        have : (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2 = 0 := by simpa [PiLp.sub_apply] using h0
        nlinarith
      ext i; fin_cases i
      · exact sub_eq_zero.mp hx
      · exact sub_eq_zero.mp hy
    rw [hHeval p, hFeval (p - o) hr2]
    have hqeq : (((p - o) 0 / ((p - o) 0 ^ 2 + (p - o) 1 ^ 2)) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
        ((p - o) 1 / ((p - o) 0 ^ 2 + (p - o) 1 ^ 2)) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)) = ιo p := by
      simp [ιo, PiLp.sub_apply]
    rw [hqeq, huG, mul_zero]
  have hcard_le : (Tinv.filter (fun u => eval (fun i => u i) G = 0)).card ≤
      (T.filter (fun p => eval (fun i => p i) H = 0)).card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hcard_leR : ((Tinv.filter (fun u => eval (fun i => u i) G = 0)).card : ℝ) ≤
      ((T.filter (fun p => eval (fun i => p i) H = 0)).card : ℝ) := by exact_mod_cast hcard_le
  rw [hSinv_card] at hGcap
  linarith

end OMA.R_Erdos101_erdos_101_R1_H1_R7
