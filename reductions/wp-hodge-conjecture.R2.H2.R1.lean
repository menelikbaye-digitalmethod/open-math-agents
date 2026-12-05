import OMAReductions.R_wp_hodge_conjecture_R2
import Mathlib

/-!
Rational Hodge Conjecture — Lefschetz Hyperplane Support Reduction (`OMA.R_wp_hodge_conjecture_R2.H2`):
projective subspace section theorem, finite-vertex chains, and `k = 1` vs `2 ≤ k` degree split.

-- Credit: @Hennyrick, @Baseball6438, @AnilAlapati, @matthewalbert-tech

Proves `OMA.R_wp_hodge_conjecture_R2.H2` unconditionally for:
1. all `2k`-cycles homologous in `X` to a cycle carried by `X ∩ ℙ(W)` for any complex linear subspace
   `W ≤ (Fin (n + 1) → ℂ)` with `Module.finrank ℂ W ≤ 2 * k + 1` (proving `projPt_eq_mem_submodule`,
   `projAlg_inter_subspace`, and `smallSupport_inter_subspace`, which in particular resolves all ambient
   dimensions `n ≤ 2 * k` via `W = ⊤`, all cycles inside a `≤ 2k`-plane via `a = c, b = 0`, and all
   null-homologous cycles via `W = ⊥, a = 0`), and
2. all finite-vertex-supported chains across all `n, d, k`,
and splits remaining `2 * k < d`, `2 * k < n` cycles into the surface-section Lefschetz hyperplane
theorem (`H1`, `k = 1`, `3 ≤ d`) and the higher-degree iterated Lefschetz hyperplane theorem (`H2`, `2 ≤ k`).
-/

namespace OMA.R_wp_hodge_conjecture_R2_H2_R1

open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators

private lemma projPt_eq_mem_submodule {n : ℕ} (W : Submodule ℂ (Fin (n + 1) → ℂ))
    {w z : Fin (n + 1) → ℂ} (hwW : w ∈ W) (hw0 : w ≠ 0)
    (heq : projPt z = projPt w) : z ∈ W := by
  obtain ⟨j₀, hwj⟩ : ∃ j : Fin (n + 1), w j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw0 (funext hall)
  have hDw : (∑ j : Fin (n + 1), w j * star (w j)) ≠ 0 :=
    OMA.R_wp_hodge_conjecture_R2.normSum_ne_zero' hw0
  have hc_ne : star (w j₀) / (∑ j : Fin (n + 1), w j * star (w j)) ≠ 0 :=
    div_ne_zero (star_ne_zero.mpr hwj) hDw
  have hrel : ∀ i : Fin (n + 1), z i = (z j₀ / w j₀) * w i := by
    intro i
    have hij : projPt z (i, j₀) = projPt w (i, j₀) := congrFun heq (i, j₀)
    have hdiag : projPt z (j₀, j₀) = projPt w (j₀, j₀) := congrFun heq (j₀, j₀)
    have hcross : z i * projPt w (j₀, j₀) = z j₀ * projPt w (i, j₀) := by
      rw [← hdiag, ← hij]
      dsimp only [projPt]
      ring
    have hmul :
        (z i * w j₀ - z j₀ * w i) *
          (star (w j₀) / (∑ j : Fin (n + 1), w j * star (w j))) = 0 := by
      calc (z i * w j₀ - z j₀ * w i) *
            (star (w j₀) / (∑ j : Fin (n + 1), w j * star (w j)))
          = z i * projPt w (j₀, j₀) - z j₀ * projPt w (i, j₀) := by
              dsimp only [projPt]
              ring
        _ = 0 := sub_eq_zero.mpr hcross
    have hdiff : z i * w j₀ - z j₀ * w i = 0 :=
      (mul_eq_zero.mp hmul).resolve_right hc_ne
    rw [div_mul_eq_mul_div, eq_div_iff hwj]
    linear_combination hdiff
  have hz_smul : z = (z j₀ / w j₀) • w :=
    funext fun i => by rw [Pi.smul_apply, smul_eq_mul, ← hrel i]
  rw [hz_smul]
  exact W.smul_mem (z j₀ / w j₀) hwW

private lemma isHomogeneous_linear_form {n : ℕ} (v : Fin (n + 1) → ℂ) :
    (∑ i : Fin (n + 1), MvPolynomial.C (v i) * MvPolynomial.X i).IsHomogeneous 1 := by
  classical
  have haux : ∀ s : Finset (Fin (n + 1)),
      (∑ i ∈ s, MvPolynomial.C (v i) * MvPolynomial.X i).IsHomogeneous 1 := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · exact fun _ hd => False.elim (hd (MvPolynomial.coeff_zero _))
    · intro a t hat ih
      rw [Finset.sum_insert hat]
      exact (MvPolynomial.isHomogeneous_C_mul_X (v a) a).add ih
  exact haux Finset.univ

private lemma pi_eq_sum_single {n : ℕ} (y : Fin (n + 1) → ℂ) :
    y = ∑ i : Fin (n + 1), y i • Pi.single i (1 : ℂ) := by
  funext j
  simp [Pi.single_apply]

private lemma projAlg_inter_subspace {n : ℕ} {X : Set (HSpace n)} (hX : ProjAlg n X)
    (W : Submodule ℂ (Fin (n + 1) → ℂ)) :
    ProjAlg n (X ∩ {x : HSpace n | ∃ w ∈ W, w ≠ 0 ∧ projPt w = x}) := by
  obtain ⟨E_X, hE_Xh, hE_X⟩ := hX
  let E_W : Set (MvPolynomial (Fin (n + 1)) ℂ) :=
    {f | ∃ v : Fin (n + 1) → ℂ, (∀ w ∈ W, ∑ i : Fin (n + 1), v i * w i = 0) ∧
      f = ∑ i : Fin (n + 1), MvPolynomial.C (v i) * MvPolynomial.X i}
  refine ⟨E_X ∪ E_W, ?_, ?_⟩
  · intro f hf
    rcases hf with hfX | ⟨v, _, rfl⟩
    · exact hE_Xh f hfX
    · exact ⟨1, isHomogeneous_linear_form v⟩
  · intro x
    constructor
    · rintro ⟨hxX, w, hwW, hw0, hwx⟩
      obtain ⟨z, hz0, hzx, hz_EX⟩ := (hE_X x).mp hxX
      have hzW : z ∈ W :=
        projPt_eq_mem_submodule W hwW hw0 (hzx.trans hwx.symm)
      refine ⟨z, hz0, hzx, ?_⟩
      intro f hf
      rcases hf with hfX | ⟨v, hvW, rfl⟩
      · exact hz_EX f hfX
      · rw [map_sum]
        have hcongr :
            (∑ i : Fin (n + 1),
              (MvPolynomial.eval z) (MvPolynomial.C (v i) * MvPolynomial.X i)) =
            ∑ i : Fin (n + 1), v i * z i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        rw [hcongr]
        exact hvW z hzW
    · rintro ⟨z, hz0, rfl, hall⟩
      have hzX : projPt z ∈ X :=
        (hE_X (projPt z)).mpr ⟨z, hz0, rfl, fun f hf => hall f (Or.inl hf)⟩
      refine ⟨hzX, z, ?_, hz0, rfl⟩
      by_contra hz_notW
      obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
      let Q : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) :=
        W'.projection W hcompl.symm
      have hQz_ne : Q z ≠ 0 :=
        fun h0 => hz_notW ((W'.projection_apply_eq_zero_iff hcompl.symm).mp h0)
      obtain ⟨r, hQr⟩ : ∃ r : Fin (n + 1), Q z r ≠ 0 := by
        by_contra hzero
        push Not at hzero
        exact hQz_ne (funext hzero)
      let Lr : (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ := (LinearMap.proj r).comp Q
      let v : Fin (n + 1) → ℂ := fun i => Lr (Pi.single i 1)
      have hLr_sum : ∀ y : Fin (n + 1) → ℂ, ∑ i : Fin (n + 1), v i * y i = Lr y := by
        intro y
        conv_rhs => rw [pi_eq_sum_single y]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      have hvW : ∀ w ∈ W, ∑ i : Fin (n + 1), v i * w i = 0 := by
        intro w hwW
        rw [hLr_sum w]
        have hQw : Q w = 0 := (W'.projection_apply_eq_zero_iff hcompl.symm).mpr hwW
        change Q w r = 0
        rw [hQw, Pi.zero_apply]
      have hf_mem :
          (∑ i : Fin (n + 1), MvPolynomial.C (v i) * MvPolynomial.X i) ∈ E_X ∪ E_W :=
        Or.inr ⟨v, hvW, rfl⟩
      have heval0 := hall _ hf_mem
      rw [map_sum] at heval0
      have hcongr :
          (∑ i : Fin (n + 1),
            (MvPolynomial.eval z) (MvPolynomial.C (v i) * MvPolynomial.X i)) =
          ∑ i : Fin (n + 1), v i * z i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rw [hcongr, hLr_sum z] at heval0
      exact hQr heval0

private lemma smallSupport_inter_subspace {n : ℕ} {X : Set (HSpace n)} (hX : ProjAlg n X)
    (m : ℕ) (W : Submodule ℂ (Fin (n + 1) → ℂ)) (hdim : Module.finrank ℂ W ≤ m + 1) :
    SmallSupport n m (X ∩ {x : HSpace n | ∃ w ∈ W, w ≠ 0 ∧ projPt w = x}) := by
  refine ⟨projAlg_inter_subspace hX W, ?_⟩
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  let P : (Fin (n + 1) → ℂ) →ₗ[ℂ] W := W.projectionOnto W' hcompl
  let bW : Module.Basis (Fin (Module.finrank ℂ W)) ℂ W := Module.finBasis ℂ W
  let Φ : Fin (m + 1) → ((Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ) := fun j =>
    if hj : j.val < Module.finrank ℂ W then
      (LinearMap.proj ⟨j.val, hj⟩).comp (bW.equivFun.toLinearMap.comp P)
    else 0
  let L : Fin (m + 1) → Fin (n + 1) → ℂ := fun j i => Φ j (Pi.single i 1)
  refine ⟨L, ?_⟩
  intro z hz0 hz_mem
  rcases hz_mem.2 with ⟨w, hwW, hw0, hwx⟩
  have hzW : z ∈ W := projPt_eq_mem_submodule W hwW hw0 hwx.symm
  have hz_sub_ne : (⟨z, hzW⟩ : W) ≠ 0 := fun h0 => hz0 (congrArg Subtype.val h0)
  have hcoord_ne : bW.equivFun ⟨z, hzW⟩ ≠ 0 :=
    fun h0 => hz_sub_ne (bW.equivFun.map_eq_zero_iff.mp h0)
  obtain ⟨idx, hidx⟩ : ∃ idx : Fin (Module.finrank ℂ W), bW.equivFun ⟨z, hzW⟩ idx ≠ 0 := by
    by_contra hzero
    push Not at hzero
    exact hcoord_ne (funext hzero)
  let j : Fin (m + 1) := ⟨idx.val, lt_of_lt_of_le idx.isLt hdim⟩
  refine ⟨j, ?_⟩
  have hsum_eq : ∑ i : Fin (n + 1), L j i * z i = Φ j z := by
    conv_rhs => rw [pi_eq_sum_single z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [hsum_eq]
  have hj_lt : j.val < Module.finrank ℂ W := idx.isLt
  have hΦj : Φ j z = bW.equivFun (P z) idx := by
    dsimp only [Φ]
    rw [dif_pos hj_lt]
    rfl
  rw [hΦj, W.projectionOnto_apply_of_mem_left hcompl hzW]
  exact hidx

private lemma subspace_homologous_case {n d k : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    {c : Chain (2 * k) (HSpace n)}
    (hsub : ∃ W : Submodule ℂ (Fin (n + 1) → ℂ), Module.finrank ℂ W ≤ 2 * k + 1 ∧
      ∃ a : Chain (2 * k) (HSpace n),
        ChainIn (X ∩ {x : HSpace n | ∃ w ∈ W, w ≠ 0 ∧ projPt w = x}) a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (2 * k) Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a := by
  rcases hsub with ⟨W, hdim, a, haY, haC, b, hbX, hbd⟩
  exact ⟨X ∩ {x : HSpace n | ∃ w ∈ W, w ≠ 0 ∧ projPt w = x},
    Set.inter_subset_left, smallSupport_inter_subspace hX.1 (2 * k) W hdim,
    a, haY, haC, b, hbX, hbd⟩

private lemma ambient_le_two_k_case {n d k : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    (hn : n ≤ 2 * k) (c : Chain (2 * k) (HSpace n)) (hcX : ChainIn X c) (hcC : IsCycle c) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (2 * k) Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a := by
  refine subspace_homologous_case hX ⟨⊤, ?_, c, ?_, hcC, 0,
    OMA.R_wp_hodge_conjecture_R2.chainIn_zero' X, by rw [map_zero, sub_self]⟩
  · have htop : Module.finrank ℂ (⊤ : Submodule ℂ (Fin (n + 1) → ℂ)) = n + 1 :=
      (Submodule.topEquiv :
        (⊤ : Submodule ℂ (Fin (n + 1) → ℂ)) ≃ₗ[ℂ] (Fin (n + 1) → ℂ)).finrank_eq.trans
        (Module.finrank_fin_fun ℂ)
    omega
  · intro s hs t
    have hxt : s t ∈ X := hcX s hs t
    obtain ⟨_, _, hAlg⟩ := hX.1
    obtain ⟨z, hz0, hzx, _⟩ := (hAlg (s t)).mp hxt
    exact ⟨hxt, z, Submodule.mem_top, hz0, hzx⟩

private lemma finite_support_case {n d k : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    (c : Chain (2 * k) (HSpace n)) (hcC : IsCycle c)
    (hfin : ∃ S : Finset (HSpace n), (S : Set (HSpace n)) ⊆ X ∧ ChainIn (S : Set (HSpace n)) c) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (2 * k) Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a := by
  classical
  rcases hfin with ⟨S, hSX, hcS⟩
  have hrep : ∀ y ∈ S, ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = y := by
    intro y hy
    obtain ⟨_, _, hAlg⟩ := hX.1
    obtain ⟨w, hw, hpw, _⟩ := (hAlg y).mp (hSX (Finset.mem_coe.mpr hy))
    exact ⟨w, hw, hpw⟩
  have hSalg : ProjAlg n (S : Set (HSpace n)) :=
    OMA.R_wp_hodge_conjecture_R2.projAlg_finset S hrep
  choose! r hr0 hrp using hrep
  obtain ⟨v, hv⟩ := OMA.R_wp_hodge_conjecture_R2.exists_dot_ne_zero (S.image r) (by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    exact hr0 y hy)
  refine ⟨(S : Set (HSpace n)), hSX, ⟨hSalg, fun _ => v, ?_⟩, c, hcS, hcC,
    0, OMA.R_wp_hodge_conjecture_R2.chainIn_zero' X, by rw [map_zero, sub_self]⟩
  intro z _ hzS
  refine ⟨0, fun h0 => ?_⟩
  have hy : projPt z ∈ S := Finset.mem_coe.mp hzS
  have hw := hv (r (projPt z)) (Finset.mem_image_of_mem r hy)
  exact hw (OMA.R_wp_hodge_conjecture_R2.dot_eq_zero_of_projPt_eq
    (hr0 _ hy) (hrp _ hy).symm v h0)

/-- Lefschetz hyperplane theorem for `2`-cycles (`k = 1`, `3 ≤ d`) on smooth projective varieties not homologous to a cycle in a projective plane section or supported on finitely many vertices. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  3 ≤ d → 3 ≤ n →
  ∀ c : Chain 2 (HSpace n), ChainIn X c → IsCycle c →
  (¬ ∃ S : Finset (HSpace n), (S : Set (HSpace n)) ⊆ X ∧ ChainIn (S : Set (HSpace n)) c) →
  (¬ ∃ W : Submodule ℂ (Fin (n + 1) → ℂ), Module.finrank ℂ W ≤ 3 ∧
    ∃ a : Chain 2 (HSpace n),
      ChainIn (X ∩ {x : HSpace n | ∃ w ∈ W, w ≠ 0 ∧ projPt w = x}) a ∧ IsCycle a ∧
      ∃ b : Chain 3 (HSpace n), ChainIn X b ∧ boundary 2 b = c - a) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n 2 Y ∧
    ∃ a : Chain 2 (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain 3 (HSpace n), ChainIn X b ∧ boundary 2 b = c - a

/-- Iterated Lefschetz hyperplane theorem for higher-degree `2k`-cycles (`2 ≤ k`, `2 * k < d`) on smooth projective varieties not homologous to a cycle in a `≤ 2k`-plane section or finitely supported. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 2 ≤ k → 2 * k < d → 2 * k < n →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsCycle c →
  (¬ ∃ S : Finset (HSpace n), (S : Set (HSpace n)) ⊆ X ∧ ChainIn (S : Set (HSpace n)) c) →
  (¬ ∃ W : Submodule ℂ (Fin (n + 1) → ℂ), Module.finrank ℂ W ≤ 2 * k + 1 ∧
    ∃ a : Chain (2 * k) (HSpace n),
      ChainIn (X ∩ {x : HSpace n | ∃ w ∈ W, w ≠ 0 ∧ projPt w = x}) a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (2 * k) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2.H2 := by
  intro h1 h2 n d X hX k hk1 hkd c hcX hcC
  by_cases hn : n ≤ 2 * k
  · exact ambient_le_two_k_case hX hn c hcX hcC
  · by_cases hfin :
        ∃ S : Finset (HSpace n), (S : Set (HSpace n)) ⊆ X ∧ ChainIn (S : Set (HSpace n)) c
    · exact finite_support_case hX c hcC hfin
    · by_cases hsub :
          ∃ W : Submodule ℂ (Fin (n + 1) → ℂ), Module.finrank ℂ W ≤ 2 * k + 1 ∧
            ∃ a : Chain (2 * k) (HSpace n),
              ChainIn (X ∩ {x : HSpace n | ∃ w ∈ W, w ≠ 0 ∧ projPt w = x}) a ∧ IsCycle a ∧
              ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a
      · exact subspace_homologous_case hX hsub
      · by_cases hk_eq1 : k = 1
        · subst hk_eq1
          exact h1 n d X hX (by omega) (by omega) c hcX hcC hfin hsub
        · exact h2 n d X hX k (by omega) hkd (by omega) c hcX hcC hfin hsub

end OMA.R_wp_hodge_conjecture_R2_H2_R1
