import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H2_R1
import Mathlib

/-! # Passage for a fixed set of weights

Adapted from OpenAI, openai/math (Apache-2.0), revision
3344da59991ed94f9ba711217b29c1d760badfa6. Paths below are relative to
lean/OAI/Combinatorics/Progressions.

* H1 is slotAffine_of_weightedSupport, Polynomial/MixedWeightedPolynomialRename.lean:568.
  A monomial of weight at most h that contains a variable of weight h consists
  of that variable alone. Thus the coefficients of the linear part in those
  variables are real constants, even though the spatial origin is polynomial.
* H2 solves for polynomial origins without increasing the degree. It is the
  row form of polynomial_affine_origin, Polynomial/LowestPolynomialLayer.lean:75.
  The strictly lower triangular matrix is the earlier-slot matrix at lines 18–38.
* H3 asks for passage at one prescribed set W of exactly t+1 weights and a
  prescribed least weight h. Its exponential cost may depend on both. The
  rows of weight h are affine about a prescribed vector of polynomial origins. The remaining rows are triangular polynomials.
  The seed box dimension n is arbitrary. In K the value h=0 selects the
  ordinary triangular presentation for child and output patches.

For H3, expanding a displayed affine row gives a spatial polynomial plus
a real linear combination of earlier variables.
Monotonicity of the weights gives its weighted degree bound. In the library,
Estimates/RelativePatchPositivePowerInduction.lean:312 prepares it,
and Estimates/PreparedRelativePositivePassage.lean:217 supplies the passage.
The finite-coordinate conversion is Geometry/RelativePatchFiniteCoordinateReduction.lean:117.
Specializing the resulting positive rule in
Estimates/RelativePatchPositivePowerInduction.lean:772 gives the stated
fixed-set estimate.

The proof of main uses the child rule directly when at most t weights occur.
In the new case it applies H1 to each lowest row and H2 to center them simultaneously. It obtains a
single exponent before seeing the input box by taking the maximum over the
possible sets W. The side, complexity and
score inequalities all survive this increase in cost.
-/

open Finset Real MvPolynomial
open scoped BigOperators NNReal Classical

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H2_R1_H2_R1

/-- Rows at the lowest positive weight are affine in all earlier slots. -/
def H1 : Prop :=
  ∀ (m r h : ℕ), 0 < h → ∀ P : MvPolynomial (Fin m ⊕ Fin r) ℝ,
    P ∈ restrictSupport ℝ {b | b.weight (Sum.elim 1 fun _ => h) ≤ h} →
    ∃ (Q : MvPolynomial (Fin m) ℝ) (a : Fin r → ℝ),
      Q ∈ restrictSupport ℝ {b | b.weight 1 ≤ h} ∧
      ∀ (x : Fin m → ℝ) (y : Fin r → ℝ),
        aeval (Sum.elim x y) P = aeval x Q + ∑ j, a j * y j

/-- Solve the strictly lower triangular system for a polynomial affine origin. -/
def H2 : Prop :=
  ∀ (m d h : ℕ) (C : Fin d → MvPolynomial (Fin m) ℝ) (a : (i : Fin d) → Fin i → ℝ),
    (∀ i, C i ∈ restrictSupport ℝ {b | b.weight 1 ≤ h}) →
    ∃ O : Fin d → MvPolynomial (Fin m) ℝ,
      (∀ i, O i ∈ restrictSupport ℝ {b | b.weight 1 ≤ h}) ∧
      ∀ (x : Fin m → ℝ) i, aeval x (C i) =
        aeval x (O i) - ∑ j : Fin i, a i j * aeval x (O (j.castLE i.2.le))

/-- Extraction with ordinary spatial polynomials and real linear rows in the bottom layer. -/
def H3 : Prop :=
  ∀ k n : ℕ, 3 ≤ k →
  let X := fun n => Fin n → ℤ
  let A := fun n => Fin n → ℕ
  let B := fun {m} (N : A m) => Fintype.piFinset fun i => Ico (0:ℤ) (N i)
  let K := fun m d (w : A d) (c:ℝ) (v : X m → ℝ) (h:ℕ) =>
    ∃ (P : (i:Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L:ℝ≥0)
      (Q : Fin d → MvPolynomial (Fin m) ℝ) (a : (i:Fin d) → Fin i → ℝ),
    (∀ i, w i ∈ Set.Icc 1 (k-2))∧ Monotone w ∧ (∀ i, if w i = h then
      (Q i).weightedTotalDegree 1 ≤ h else
      (P i).weightedTotalDegree (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i) ∧
    (∀ x, φ x ∈ Set.Icc 0 1) ∧ (∀ x, φ x≠0 → ∀ i, |x i| ≤ 1/4) ∧ LipschitzWith L φ ∧
    d+log (1+L) ≤ c ∧ ∀ x, let u := fun j => (x j:ℝ)
      v x = ∑' b : X d, φ fun i => let y := fun j : Fin i => (b (j.castLE i.2.le):ℝ)
        b i - (if w i = h then aeval u (Q i) + ∑ j, a i j*(y j-aeval u (Q (j.castLE i.2.le))) else aeval (Sum.elim u y) (P i))
  let F := fun {m} (N : A m) (f : X m → ℝ) => (∀ x ∈ B N, f x ∈ Set.Icc 0 1) ∧
    ∀ u v, v ≠ 0 → ∃ j < k, u+(j:ℤ)•v ∉ B N ∨ f (u+(j:ℤ)•v) = 0
  let S := fun {m} (N : A m) (f : X m → ℝ) a D c =>
    ∃ q > 0, ∃ (u l : A m), ∃ d w v, (∀ i j, j < l i → u i+q*j < N i) ∧
    (∀ i, exp (-c)*N i ≤ l i) ∧ d ≤ D ∧ K m d w c v 0 ∧
    exp (-c) ≤ 𝔼 x ∈ B l, (f (fun i => (u i:ℤ)+q*x i)-a)*v x
  ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
  let R := fun (t E : ℕ) (W : Finset ℕ) h => ∀ (p a b : ℝ) (D:ℕ), 2 ≤ p → exp (-p) ≤ a → a ≤ b → b ≤ 1 →
    (∀ N : A n, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2^(n+1)*N j) →
     (∀ i, exp p ≤ N i) → ∀ f, F N f → a ≤ 𝔼 x ∈ B N, f x → S N f b D p) →
    ∀ m : ℕ, 0 < m → (m:ℝ) ≤ p → ∀ N : A m, let c := (p+2)^E
    (∀ i, exp c ≤ N i) → ∀ f, F N f → ∀ d w v,
    (if h=0 then (univ.image w).card ≤ t else univ.image w = W) → K m d w p v h →
    exp (-p) ≤ 𝔼 x ∈ B N, (f x-a)*v x → S N f ((1-τ)^(t+1+(if h=0 then 0 else 1))*b) (D+(k-2)*d) c
  ∀ t E : ℕ, 2 ≤ E →
  R t E ∅ 0 → ∀ W ∈ (Icc 1 (k-2)).powersetCard (t+1), ∀ H : W.Nonempty,
    ∃ s ≥ 2, R t s W (W.min' H)

theorem box_expect {m : ℕ} (l : Fin m → ℕ) (g : (Fin m → ℤ) → ℝ) :
    (𝔼 x ∈ Fintype.piFinset (fun i => Ico (0:ℤ) (l i)), g x) =
    𝔼 x : (i : Fin m) → Fin (l i), g (fun i => (x i : ℕ)) := by
  symm
  apply Finset.expect_bij (fun x _ i => ((x i : ℕ) : ℤ))
  · intro x _
    simp only [Fintype.mem_piFinset, mem_Ico]
    exact fun i => ⟨Int.natCast_nonneg _, by exact_mod_cast (x i).isLt⟩
  · intros; rfl
  · intro x _ y _ he
    funext i
    apply Fin.ext
    exact_mod_cast congrFun he i
  · intro y hy
    simp only [Fintype.mem_piFinset, mem_Ico] at hy
    refine ⟨fun i => ⟨(y i).toNat, by have := hy i; omega⟩, mem_univ _, ?_⟩
    funext i
    exact Int.toNat_of_nonneg (hy i).1

theorem degree_iff {ι : Type*} (w : ι → ℕ) (p : MvPolynomial ι ℝ) (h : ℕ) :
    p.weightedTotalDegree w ≤ h ↔ p ∈ restrictSupport ℝ {a | a.weight w ≤ h} := by
  change _ ↔ ∀ a ∈ p.support, Finsupp.weight w a ≤ h
  simp only [weightedTotalDegree, Finset.sup_le_iff]

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H2_R1.H2 := by
  intro rows origins passage k hk n τ hτ hτ' B T V G F S R t ht E hE ih
  let X := fun n => Fin n → ℤ
  let A := fun n => Fin n → ℕ
  let box := fun {m} (N : A m) => B m N
  let K := fun m d (w : A d) (c:ℝ) (v : X m → ℝ) (h:ℕ) =>
    ∃ (P : (i:Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ) (L:ℝ≥0)
      (Q : Fin d → MvPolynomial (Fin m) ℝ) (a : (i:Fin d) → Fin i → ℝ),
    (∀ i, w i ∈ Set.Icc 1 (k-2))∧ Monotone w ∧ (∀ i, if w i = h then
      (Q i).weightedTotalDegree 1 ≤ h else
      (P i).weightedTotalDegree (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i) ∧
    (∀ x, φ x ∈ Set.Icc 0 1) ∧ (∀ x, φ x≠0 → ∀ i, |x i| ≤ 1/4) ∧ LipschitzWith L φ ∧
    d+log (1+L) ≤ c ∧ ∀ x, let u := fun j => (x j:ℝ)
      v x = ∑' b : X d, φ fun i => let y := fun j : Fin i => (b (j.castLE i.2.le):ℝ)
        b i - (if w i = h then aeval u (Q i) + ∑ j, a i j*(y j-aeval u (Q (j.castLE i.2.le))) else aeval (Sum.elim u y) (P i))
  let free := fun {m} (N : A m) (f : X m → ℝ) => (∀ x ∈ box N, f x ∈ Set.Icc 0 1) ∧
    ∀ u v, v ≠ 0 → ∃ j < k, u+(j:ℤ)•v ∉ box N ∨ f (u+(j:ℤ)•v) = 0
  let slice := fun {m} (N : A m) (f : X m → ℝ) a D c =>
    ∃ q > 0, ∃ (u l : A m), ∃ d w v, (∀ i j, j < l i → u i+q*j < N i) ∧
    (∀ i, exp (-c)*N i ≤ l i) ∧ d ≤ D ∧ K m d w c v 0 ∧
    exp (-c) ≤ 𝔼 x ∈ box l, (f (fun i => (u i:ℤ)+q*x i)-a)*v x
  have free_iff {m} (N : A m) (f : X m → ℝ) : free N f ↔ F m N f := by
    dsimp only [free, F, box, B, X, A]
    simp only [Fintype.mem_piFinset, mem_Ico, not_forall, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
  have pack {m d} {w : A d} {P : T m d} {φ L} (hg : G m d w P φ L) {p : ℝ}
      (hc : d+log (1+L) ≤ p) :
      K m d w p (fun x => V m d P φ (fun i => (x i : ℝ))) 0 := by
    obtain ⟨hw, hm, hP, hφ, hs, hL⟩ := hg
    have hn (i) : w i ≠ 0 := by have := hw i; omega
    refine ⟨P, φ, L, 0, 0, hw, hm, fun i => ?_, hφ, hs, hL, hc, fun x => ?_⟩
    · simpa only [if_neg (hn i), degree_iff] using hP i
    · simp only [if_neg (hn _), V, X]
  have unpack {m d} {w : A d} {p : ℝ} {v : X m → ℝ} (hv : K m d w p v 0) :
      ∃ (P : T m d), ∃ φ L, G m d w P φ L ∧ d+log (1+L) ≤ p ∧
        ∀ x, v x = V m d P φ (fun i => (x i : ℝ)) := by
    obtain ⟨P, φ, L, Q, a, hw, hm, hP, hφ, hs, hL, hc, he⟩ := hv
    have hn (i) : w i ≠ 0 := by have := (hw i).1; omega
    refine ⟨P, φ, L, ⟨hw, hm, fun i => ?_, hφ, hs, hL⟩, hc, fun x => ?_⟩
    · simpa only [if_neg (hn i), degree_iff] using hP i
    · simpa only [if_neg (hn _), V, X] using he x
  have slice_iff {m} (N : A m) (f : X m → ℝ) a D c : slice N f a D c ↔ S m N f a D c := by
    constructor
    · rintro ⟨q, hq, u, l, d, w, v, hi, hl, hd, hv, gain⟩
      obtain ⟨P, φ, L, hg, hc, he⟩ := unpack hv
      refine ⟨q, hq, u, l, d, w, P, φ, L, hi, hl, hg, hd, hc, ?_⟩
      dsimp only [box, B] at gain
      rw [box_expect] at gain
      simpa only [he, Int.cast_natCast, Nat.cast_add, Nat.cast_mul] using gain
    · rintro ⟨q, hq, u, l, d, w, P, φ, L, hi, hl, hg, hd, hc, gain⟩
      refine ⟨q, hq, u, l, d, w, _, hi, hl, hd, pack hg hc, ?_⟩
      dsimp only [box, B]
      rw [box_expect]
      simpa only [Nat.cast_add, Nat.cast_mul, Int.cast_natCast] using gain
  have next := passage k n (by omega) τ hτ (by linarith) t E hE
  have byWeight := next (by
    intro p a b D hp ha hab hb ab m hm hmp N c hN f hf d w v hw hK score
    obtain ⟨P, φ, L, hg, hc, he⟩ := unpack hK
    apply (slice_iff ..).2
    refine ih p a b D hp ha hab hb ?_ m hm hmp N hN f ((free_iff ..).1 hf)
      d w P φ L (fun h => h.elim) hg hc hw ?_
    · intro N hpr hinj hcmp hcut f hF hav
      exact (slice_iff ..).1 (ab N hpr hinj hcmp hcut f ((free_iff ..).2 hF) hav)
    · simpa only [he] using score)
  classical
  let spectra := (Icc 1 (k-2)).powersetCard (t+1)
  have nonempty (W : spectra) : W.val.Nonempty := Finset.card_pos.mp (by
    rw [(mem_powersetCard.mp W.property).2]
    omega)
  let low (W : spectra) := W.val.min' (nonempty W)
  have localPass (W : spectra) := byWeight W.val W.property (nonempty W)
  choose s hs step using localPass
  let power := max E (univ.sup s)
  refine ⟨power, hE.trans (le_max_left _ _), ?_⟩
  intro p a b D hp ha hab hb ab m hm hmp N hN f hf d w P φ L hd hg hc hw score
  have widen {c c' a₀ a₁ : ℝ} {r : ℕ} (h : S m N f a₀ r c) (haa : a₁ ≤ a₀)
      (hcc : c ≤ c') : S m N f a₁ r c' := by
    obtain ⟨q,hq,u,l,d,w,P,φ,L,hi,hl,hg,hd,hc,hs⟩ := h
    have he := exp_le_exp.mpr (neg_le_neg hcc)
    refine ⟨q,hq,u,l,d,w,P,φ,L,hi,fun i =>
      (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans (hl i),
      hg,hd,hc.trans hcc,he.trans (hs.trans ?_)⟩
    exact Finset.expect_le_expect fun x _ => mul_le_mul_of_nonneg_right (by linarith)
      (tsum_nonneg fun z => (hg.2.2.2.1 _).1)
  by_cases old : (univ.image w).card ≤ t
  · have hcost : (p+2)^E ≤ (p+2)^power := pow_le_pow_right₀ (by linarith) (le_max_left ..)
    have got := ih p a b D hp ha hab hb ab m hm hmp N
      (fun i => (exp_le_exp.mpr hcost).trans (hN i)) f hf d w P φ L (fun h => h.elim) hg hc old score
    apply widen got _ hcost
    apply mul_le_mul_of_nonneg_right _ ((exp_pos _).le.trans (ha.trans hab))
    exact pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
  have hpos := hd trivial
  let i₀ : Fin d := ⟨0,hpos⟩
  let h := w i₀
  obtain ⟨hwt, hmono, hP, hφ, hsup, hL⟩ := hg
  have hmin (i : Fin d) : h ≤ w i := hmono (show i₀ ≤ i from Nat.zero_le _)
  have mem : h ∈ univ.image w := mem_image_of_mem w (mem_univ i₀)
  have affine (i : Fin d) (hi : w i = h) := rows m i h (hwt i₀).1 (P i) (by
    have eqw (j : Fin i) : w (j.castLE i.2.le) = h := le_antisymm
      ((hmono (show j.castLE i.2.le ≤ i from j.isLt.le)).trans_eq hi) (hmin _)
    simpa only [eqw, hi] using hP i)
  choose! Q α hQ he using affine
  let C := fun i => if w i = h then Q i else 0
  have hC (i) : C i ∈ restrictSupport ℝ {b | b.weight 1 ≤ h} := by
    dsimp only [C]
    split <;> rename_i hi
    · exact hQ i hi
    · exact Submodule.zero_mem _
  obtain ⟨O, hO, solve⟩ := origins m d h C α hC
  have spec : univ.image w ∈ spectra := mem_powersetCard.mpr
    ⟨image_subset_iff.mpr fun i _ => mem_Icc.mpr (hwt i), by omega⟩
  let j : spectra := ⟨univ.image w, spec⟩
  have hlow : low j = h := by
    apply le_antisymm (Finset.min'_le _ _ mem)
    obtain ⟨i, _, hi⟩ := mem_image.mp (Finset.min'_mem j.val (nonempty j))
    exact (hmin i).trans_eq hi
  have hle : s j ≤ power := (Finset.le_sup (f := s) (mem_univ j)).trans (le_max_right _ _)
  have hcost : (p+2)^(s j) ≤ (p+2)^power := pow_le_pow_right₀ (by linarith) hle
  have localSlice : S m N f ((1-τ)^(t+2)*b) (D+(k-2)*d) ((p+2)^(s j)) := by
    apply (slice_iff ..).1
    have hn : h ≠ 0 := by have := (hwt i₀).1; exact Nat.ne_of_gt this
    have ev := step j
    change j.val.min' (nonempty j) = h at hlow
    simp only [hlow, if_neg hn] at ev
    refine ev p a b D hp ha hab hb ?_ m hm hmp N (fun i => (exp_le_exp.mpr hcost).trans (hN i)) f ((free_iff ..).2 hf) d w
      (fun x => V m d P φ (fun i => (x i : ℝ))) rfl ?_ score
    · intro N hpr hinj hcmp hcut f hF hav
      exact (slice_iff ..).2 (ab N hpr hinj hcmp hcut f ((free_iff ..).1 hF) hav)
    · refine ⟨P, φ, L, O, α, hwt, hmono, ?_, hφ, hsup, hL, hc, ?_⟩
      · intro i
        split <;> rename_i hi
        · exact (degree_iff ..).2 (hO i)
        · exact (degree_iff ..).2 (hP i)
      · intro x
        dsimp only [V]
        apply tsum_congr
        intro b
        apply congrArg φ
        funext i
        split <;> rename_i hi
        · rw [he i hi]
          have ho := solve (fun j => (x j : ℝ)) i
          rw [show C i = Q i from if_pos hi] at ho
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib]
          linarith
        · rfl
  exact widen localSlice le_rfl hcost

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H2_R1_H2_R1
