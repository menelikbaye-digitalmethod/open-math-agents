import OMAReductions.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1

/-!
# Integer similitude filter for nonzero torsion points (Davies Lemma 6.1)

We prove `OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1.H1`: for every `d ≥ 5`,
`q > 0`, and `δ > 0`, there exist `L, m > 0`, integer similitudes `B : Fin m → Matrix (Fin d) (Fin d) ℤ`
of scale `L`, and `γ > 0` such that for every `θ : Fin d → ℝ`, at most `δ * m` indices `i`
place `B iᵀ θ` within distance `γ` of a nonzero `q`-torsion point.

The proof proceeds in four self-contained stages:
1. Choosing `γ = 1 / (3 * q * L)` forces every bad index `i` for a given `θ` to share a single
   nonzero integer vector `w = B i *ᵥ vᵢ`, reducing the analytic condition to an algebraic
   divisibility filter `L^2 ∣ B iᵀ w` and `q * L^2 ∤ B iᵀ w`.
2. Combining coprime algebraic filters via matrix products and strong induction on `q` reduces
   the problem to a single prime power `q = p ^ a`.
3. For a single prime `p` and `d ≥ 5`, signed coordinate permutations of a single primitive
   vector `u₀` of squared norm `p ^ 2` (for odd `p`, via Lagrange's four-square theorem) or `32`
   (for `p = 2`, explicitly `(5, 2, 1, 1, 1, 0, ...)`) yield Householder similitudes of scale `p ^ s`
   whose `p`-adic valuation step has strictly negative drift `≤ -1 / d` on every nonzero vector.
4. Averaging random walks of length `t < T` padded to common scale `p ^ (s * T)` and applying an
   exponential supermartingale bound gives a uniform constant `C₀` on expected window hits
   independent of `T` and `w`, so taking `T > C₀ / δ` completes the proof.
-/

open Finset Matrix
open scoped Classical

namespace Erdos704Filter

-- ============================================================================
-- Section 1: Orthogonal integer similitudes and reduction from θ to w
-- ============================================================================

private def DvdVec {d : ℕ} (k : ℤ) (w : Fin d → ℤ) : Prop :=
  ∀ i, k ∣ w i

private def IsOrthoSim {d : ℕ} (L : ℕ) (A : Matrix (Fin d) (Fin d) ℤ) : Prop :=
  Aᵀ * A = ((L : ℤ) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℤ) ∧
  A * Aᵀ = ((L : ℤ) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℤ)

private lemma isOrthoSim_one {d : ℕ} : IsOrthoSim 1 (1 : Matrix (Fin d) (Fin d) ℤ) := by
  constructor <;> simp

private lemma IsOrthoSim.mul {d L₁ L₂ : ℕ} {A B : Matrix (Fin d) (Fin d) ℤ}
    (hA : IsOrthoSim L₁ A) (hB : IsOrthoSim L₂ B) :
    IsOrthoSim (L₁ * L₂) (A * B) := by
  constructor
  · calc
      (A * B)ᵀ * (A * B) = Bᵀ * Aᵀ * (A * B) := by rw [Matrix.transpose_mul]
      _ = Bᵀ * (Aᵀ * A) * B := by simp only [Matrix.mul_assoc]
      _ = Bᵀ * (((L₁ : ℤ) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℤ)) * B := by rw [hA.1]
      _ = ((L₁ : ℤ) ^ 2) • (Bᵀ * B) := by
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = ((L₁ : ℤ) ^ 2) • (((L₂ : ℤ) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℤ)) := by rw [hB.1]
      _ = (((L₁ * L₂ : ℕ) : ℤ) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℤ) := by
        rw [smul_smul]; congr 1; push_cast; ring
  · calc
      (A * B) * (A * B)ᵀ = A * B * (Bᵀ * Aᵀ) := by rw [Matrix.transpose_mul]
      _ = A * (B * Bᵀ) * Aᵀ := by simp only [Matrix.mul_assoc]
      _ = A * (((L₂ : ℤ) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℤ)) * Aᵀ := by rw [hB.2]
      _ = ((L₂ : ℤ) ^ 2) • (A * Aᵀ) := by
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = ((L₂ : ℤ) ^ 2) • (((L₁ : ℤ) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℤ)) := by rw [hA.2]
      _ = (((L₁ * L₂ : ℕ) : ℤ) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℤ) := by
        rw [smul_smul]; congr 1; push_cast; ring

private lemma IsOrthoSim.smul {d L : ℕ} (c : ℕ) {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : IsOrthoSim L A) : IsOrthoSim (c * L) ((c : ℤ) • A) := by
  constructor
  · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hA.1, smul_smul, smul_smul]
    congr 1; push_cast; ring
  · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hA.2, smul_smul, smul_smul]
    congr 1; push_cast; ring

private lemma IsOrthoSim.mulVec_dot {d L : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : IsOrthoSim L A) (w : Fin d → ℤ) :
    (A *ᵥ w) ⬝ᵥ (A *ᵥ w) = (L : ℤ) ^ 2 * (w ⬝ᵥ w) := by
  calc
    (A *ᵥ w) ⬝ᵥ (A *ᵥ w) = (A *ᵥ w) ᵥ* A ⬝ᵥ w := by rw [Matrix.dotProduct_mulVec]
    _ = (Aᵀ *ᵥ (A *ᵥ w)) ⬝ᵥ w := by rw [← Matrix.mulVec_transpose]
    _ = ((Aᵀ * A) *ᵥ w) ⬝ᵥ w := by rw [Matrix.mulVec_mulVec]
    _ = (((L : ℤ) ^ 2) • w) ⬝ᵥ w := by rw [hA.1, Matrix.smul_mulVec, Matrix.one_mulVec]
    _ = (L : ℤ) ^ 2 * (w ⬝ᵥ w) := by rw [smul_dotProduct, smul_eq_mul]

private lemma IsOrthoSim.sim {d L : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : IsOrthoSim L A) (w : Fin d → ℤ) :
    ∑ i, ((A *ᵥ w) i : ℝ) ^ 2 = (L : ℝ) ^ 2 * ∑ i, (w i : ℝ) ^ 2 := by
  have h := hA.mulVec_dot w
  simp only [dotProduct, ← pow_two] at h
  exact_mod_cast h

private lemma IsOrthoSim.transpose_mulVec_ne_zero {d L : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hL : 0 < L) (hA : IsOrthoSim L A) {w : Fin d → ℤ} (hw : w ≠ 0) :
    Aᵀ *ᵥ w ≠ 0 := by
  intro hz
  have h1 : A *ᵥ (Aᵀ *ᵥ w) = 0 := by rw [hz, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, hA.2, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  apply hw
  funext i
  have hi := congrFun h1 i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  have hLne : ((L : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (Int.natCast_ne_zero.mpr (by omega))
  exact (mul_eq_zero.mp hi).resolve_left hLne

private lemma IsOrthoSim.mulVec_ne_zero {d L : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hL : 0 < L) (hA : IsOrthoSim L A) {w : Fin d → ℤ} (hw : w ≠ 0) :
    A *ᵥ w ≠ 0 := by
  intro hz
  have h1 : Aᵀ *ᵥ (A *ᵥ w) = 0 := by rw [hz, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, hA.1, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  apply hw
  funext i
  have hi := congrFun h1 i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  have hLne : ((L : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (Int.natCast_ne_zero.mpr (by omega))
  exact (mul_eq_zero.mp hi).resolve_left hLne

private lemma IsOrthoSim.real_map {d L : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : IsOrthoSim L A) :
    let AR : Matrix (Fin d) (Fin d) ℝ := A.map (Int.cast : ℤ → ℝ)
    ARᵀ * AR = ((L : ℝ) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
    AR * ARᵀ = ((L : ℝ) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  intro AR
  constructor
  · ext i j
    have hij := congrFun (congrFun hA.1 i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, AR, Matrix.map_apply] at hij ⊢
    exact_mod_cast hij
  · ext i j
    have hij := congrFun (congrFun hA.2 i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, AR, Matrix.map_apply] at hij ⊢
    exact_mod_cast hij

private lemma IsOrthoSim.real_mulVec_sq {d L : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : IsOrthoSim L A) (r : Fin d → ℝ) :
    let AR : Matrix (Fin d) (Fin d) ℝ := A.map (Int.cast : ℤ → ℝ)
    ∑ i, ((AR *ᵥ r) i) ^ 2 = (L : ℝ) ^ 2 * ∑ i, (r i) ^ 2 := by
  intro AR
  have hR := (hA.real_map).1
  have hdot : (AR *ᵥ r) ⬝ᵥ (AR *ᵥ r) = (L : ℝ) ^ 2 * (r ⬝ᵥ r) := by
    calc
      (AR *ᵥ r) ⬝ᵥ (AR *ᵥ r) = (AR *ᵥ r) ᵥ* AR ⬝ᵥ r := by rw [Matrix.dotProduct_mulVec]
      _ = (ARᵀ *ᵥ (AR *ᵥ r)) ⬝ᵥ r := by rw [← Matrix.mulVec_transpose]
      _ = ((ARᵀ * AR) *ᵥ r) ⬝ᵥ r := by rw [Matrix.mulVec_mulVec]
      _ = (((L : ℝ) ^ 2) • r) ⬝ᵥ r := by rw [hR, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (L : ℝ) ^ 2 * (r ⬝ᵥ r) := by rw [smul_dotProduct, smul_eq_mul]
  simpa only [dotProduct, ← pow_two] using hdot

private def AlgFilter {d : ℕ} (q L m : ℕ) (B : Fin m → Matrix (Fin d) (Fin d) ℤ) (δ : ℝ) : Prop :=
  0 < L ∧ 0 < m ∧
  (∀ r : ℕ, r.Prime → r ∣ L → r ∣ q) ∧
  (∀ i, IsOrthoSim L (B i)) ∧
  ∀ w : Fin d → ℤ, w ≠ 0 →
    ((univ.filter fun i : Fin m =>
      DvdVec ((L : ℤ) ^ 2) ((B i)ᵀ *ᵥ w) ∧
      ¬ DvdVec ((q : ℤ) * (L : ℤ) ^ 2) ((B i)ᵀ *ᵥ w)).card : ℝ) ≤ δ * (m : ℝ)

private lemma filter_of_alg {d q L m : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℤ} {δ : ℝ}
    (hq : 0 < q) (hδ : 0 < δ) (hF : AlgFilter q L m B δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ θ : Fin d → ℝ, ∃ bad : Finset (Fin m),
      (bad.card : ℝ) ≤ δ * (m : ℝ) ∧
      ∀ i ∉ bad, ∀ v : Fin d → ℤ, (∃ k, ¬ (q : ℤ) ∣ v k) →
        γ ^ 2 ≤ ∑ k, ((∑ j, (B i j k : ℝ) * θ j) - (v k : ℝ) / (q : ℝ)) ^ 2 := by
  obtain ⟨hL, hm, -, hsim, halg⟩ := hF
  let γ : ℝ := 1 / (3 * (q : ℝ) * (L : ℝ))
  have hγ : 0 < γ := by dsimp [γ]; positivity
  refine ⟨γ, hγ, fun θ => ?_⟩
  let pull (A : Matrix (Fin d) (Fin d) ℤ) (k : Fin d) : ℝ := ∑ j, (A j k : ℝ) * θ j
  let Good (i : Fin m) : Prop :=
    ∀ v : Fin d → ℤ, (∃ k, ¬ (q : ℤ) ∣ v k) →
      γ ^ 2 ≤ ∑ k, (pull (B i) k - (v k : ℝ) / (q : ℝ)) ^ 2
  let bad : Finset (Fin m) := univ.filter fun i => ¬ Good i
  refine ⟨bad, ?_, fun i hi => by
    have : ¬ ¬ Good i := fun hc => hi (mem_filter.mpr ⟨mem_univ i, hc⟩)
    exact not_not.mp this⟩
  by_cases hempty : bad = ∅
  · rw [hempty, card_empty, Nat.cast_zero]
    positivity
  · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have extract : ∀ i ∈ bad, ∃ v : Fin d → ℤ, (∃ k, ¬ (q : ℤ) ∣ v k) ∧
        ∀ k, |(q : ℝ) * (L : ℝ) ^ 2 * θ k - ((B i *ᵥ v) k : ℝ)| < 1 / 3 := by
      intro i hi
      have hng : ¬ Good i := (mem_filter.mp hi).2
      dsimp only [Good] at hng
      push Not at hng
      obtain ⟨v, hndvd, hlt⟩ := hng
      refine ⟨v, hndvd, fun k => ?_⟩
      let r : Fin d → ℝ := fun j => (q : ℝ) * pull (B i) j - (v j : ℝ)
      have hr_sq : ∑ j, (r j) ^ 2 < ((q : ℝ) * γ) ^ 2 := by
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
        have hqne : (q : ℝ) ≠ 0 := hqpos.ne'
        have heq : ∑ j, (r j) ^ 2 = (q : ℝ) ^ 2 * ∑ j, (pull (B i) j - (v j : ℝ) / (q : ℝ)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [r]
          field_simp
        rw [heq, mul_pow]
        exact mul_lt_mul_of_pos_left hlt (by positivity)
      let AR : Matrix (Fin d) (Fin d) ℝ := (B i).map (Int.cast : ℤ → ℝ)
      have hAR_r : ∀ j, (AR *ᵥ r) j = (q : ℝ) * (L : ℝ) ^ 2 * θ j - ((B i *ᵥ v) j : ℝ) := by
        intro j
        have hpull_vec : pull (B i) = ARᵀ *ᵥ θ := by
          funext a
          simp [pull, AR, Matrix.mulVec, dotProduct]
        have hr_eq : r = (q : ℝ) • (ARᵀ *ᵥ θ) - (fun a => (v a : ℝ)) := by
          funext a
          simp [r, hpull_vec]
        have hmul : AR *ᵥ r = (q : ℝ) • ((AR * ARᵀ) *ᵥ θ) - AR *ᵥ (fun a => (v a : ℝ)) := by
          rw [hr_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
        rw [hmul, ((hsim i).real_map).2, Matrix.smul_mulVec, Matrix.one_mulVec]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hvcast : (AR *ᵥ fun a => (v a : ℝ)) j = ((B i *ᵥ v) j : ℝ) := by
          simp [AR, Matrix.mulVec, dotProduct]
        rw [hvcast]
        ring
      have hnorm : ∑ j, ((AR *ᵥ r) j) ^ 2 < (1 / 3 : ℝ) ^ 2 := by
        rw [(hsim i).real_mulVec_sq r]
        have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
        calc
          (L : ℝ) ^ 2 * ∑ j, (r j) ^ 2 < (L : ℝ) ^ 2 * ((q : ℝ) * γ) ^ 2 :=
            mul_lt_mul_of_pos_left hr_sq (by positivity)
          _ = (1 / 3 : ℝ) ^ 2 := by
            dsimp only [γ]
            field_simp
      have hterm : ((AR *ᵥ r) k) ^ 2 ≤ ∑ j, ((AR *ᵥ r) j) ^ 2 :=
        Finset.single_le_sum (f := fun j => ((AR *ᵥ r) j) ^ 2) (fun j _ => sq_nonneg _) (mem_univ k)
      have hsq : ((q : ℝ) * (L : ℝ) ^ 2 * θ k - ((B i *ᵥ v) k : ℝ)) ^ 2 < (1 / 3 : ℝ) ^ 2 := by
        rw [← hAR_r k]
        exact lt_of_le_of_lt hterm hnorm
      rw [abs_lt]
      constructor <;> nlinarith
    obtain ⟨v₀, hv₀_ndvd, hv₀_close⟩ := extract i₀ hi₀
    let w : Fin d → ℤ := B i₀ *ᵥ v₀
    have hv₀_ne : v₀ ≠ 0 := by
      intro hz
      obtain ⟨k, hk⟩ := hv₀_ndvd
      rw [hz] at hk
      exact hk (dvd_zero _)
    have hw_ne : w ≠ 0 := (hsim i₀).mulVec_ne_zero hL hv₀_ne
    have hsub : bad ⊆ univ.filter fun i : Fin m =>
        DvdVec ((L : ℤ) ^ 2) ((B i)ᵀ *ᵥ w) ∧
        ¬ DvdVec ((q : ℤ) * (L : ℤ) ^ 2) ((B i)ᵀ *ᵥ w) := by
      intro i hi
      obtain ⟨v, hv_ndvd, hv_close⟩ := extract i hi
      have heq_w : B i *ᵥ v = w := by
        funext k
        have h1 := hv_close k
        have h2 := hv₀_close k
        have hdiff : |(((B i *ᵥ v) k - w k : ℤ) : ℝ)| < 1 := by
          push_cast
          rw [abs_lt] at h1 h2 ⊢
          constructor <;> linarith
        have hlt1 : |(B i *ᵥ v) k - w k| < (1 : ℤ) := by exact_mod_cast hdiff
        rw [abs_lt] at hlt1
        omega
      have hpull_w : (B i)ᵀ *ᵥ w = ((L : ℤ) ^ 2) • v := by
        rw [← heq_w, Matrix.mulVec_mulVec, (hsim i).1, Matrix.smul_mulVec, Matrix.one_mulVec]
      refine mem_filter.mpr ⟨mem_univ i, ?_, ?_⟩
      · intro k
        rw [hpull_w]
        exact ⟨v k, rfl⟩
      · intro hdvd
        obtain ⟨k, hk⟩ := hv_ndvd
        have hdk := hdvd k
        rw [hpull_w] at hdk
        simp only [Pi.smul_apply, smul_eq_mul] at hdk
        obtain ⟨c, hc⟩ := hdk
        apply hk
        refine ⟨c, ?_⟩
        have hLne : ((L : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (Int.natCast_ne_zero.mpr (by omega))
        have hc' : (L : ℤ) ^ 2 * v k = (L : ℤ) ^ 2 * ((q : ℤ) * c) := by linarith
        exact mul_left_cancel₀ hLne hc'
    have hcard : (bad.card : ℝ) ≤ ((univ.filter fun i : Fin m =>
        DvdVec ((L : ℤ) ^ 2) ((B i)ᵀ *ᵥ w) ∧
        ¬ DvdVec ((q : ℤ) * (L : ℤ) ^ 2) ((B i)ᵀ *ᵥ w)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hcard.trans (halg w hw_ne)

-- ============================================================================
-- Section 2: Product of coprime filters and reduction to prime powers
-- ============================================================================

private lemma coprime_of_prime_supp {q₁ q₂ a b : ℕ} (hcop : Nat.Coprime q₁ q₂)
    (ha : ∀ r : ℕ, r.Prime → r ∣ a → r ∣ q₁)
    (hb : ∀ r : ℕ, r.Prime → r ∣ b → r ∣ q₂) : Nat.Coprime a b := by
  by_contra hnc
  have hgt : 1 < Nat.gcd a b := by
    have hne : Nat.gcd a b ≠ 1 := hnc
    by_cases hz : Nat.gcd a b = 0
    · exfalso
      have ha0 : a = 0 := (Nat.gcd_eq_zero_iff.mp hz).1
      have hb0 : b = 0 := (Nat.gcd_eq_zero_iff.mp hz).2
      have h21 : 2 ∣ q₁ := ha 2 Nat.prime_two (ha0 ▸ dvd_zero 2)
      have h22 : 2 ∣ q₂ := hb 2 Nat.prime_two (hb0 ▸ dvd_zero 2)
      have h2g : 2 ∣ Nat.gcd q₁ q₂ := Nat.dvd_gcd h21 h22
      rw [hcop.gcd_eq_one] at h2g
      omega
    · omega
  let r := (Nat.gcd a b).minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrd : r ∣ Nat.gcd a b := Nat.minFac_dvd _
  have hr1 : r ∣ q₁ := ha r hr (hrd.trans (Nat.gcd_dvd_left a b))
  have hr2 : r ∣ q₂ := hb r hr (hrd.trans (Nat.gcd_dvd_right a b))
  have hrg : r ∣ Nat.gcd q₁ q₂ := Nat.dvd_gcd hr1 hr2
  rw [hcop.gcd_eq_one] at hrg
  exact hr.not_dvd_one hrg

private lemma dvdVec_mulVec {d : ℕ} {k : ℤ} (M : Matrix (Fin d) (Fin d) ℤ)
    {w : Fin d → ℤ} (h : DvdVec k w) : DvdVec k (M *ᵥ w) := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (h j) (M i j)

private lemma dvdVec_of_coprime_smul {d : ℕ} {a b : ℕ} (hcop : Nat.Coprime a b)
    {w : Fin d → ℤ} (h : DvdVec (a : ℤ) ((b : ℤ) • w)) : DvdVec (a : ℤ) w := by
  intro i
  have hi := h i
  simp only [Pi.smul_apply, smul_eq_mul] at hi
  have hcopZ : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  exact hcopZ.dvd_of_dvd_mul_left hi

private lemma algFilter_mul {d q₁ q₂ L₁ L₂ m₁ m₂ : ℕ}
    {B₁ : Fin m₁ → Matrix (Fin d) (Fin d) ℤ}
    {B₂ : Fin m₂ → Matrix (Fin d) (Fin d) ℤ}
    {δ₁ δ₂ : ℝ} (_hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hcop : Nat.Coprime q₁ q₂)
    (hF₁ : AlgFilter q₁ L₁ m₁ B₁ δ₁) (hF₂ : AlgFilter q₂ L₂ m₂ B₂ δ₂) :
    ∃ B : Fin (m₁ * m₂) → Matrix (Fin d) (Fin d) ℤ,
      AlgFilter (q₁ * q₂) (L₁ * L₂) (m₁ * m₂) B (δ₁ + δ₂) := by
  obtain ⟨hL₁, hm₁, hsupp₁, hsim₁, halg₁⟩ := hF₁
  obtain ⟨hL₂, hm₂, hsupp₂, hsim₂, halg₂⟩ := hF₂
  let e : (Fin m₁ × Fin m₂) ≃ Fin (m₁ * m₂) :=
    (Fintype.equivFin (Fin m₁ × Fin m₂)).trans
      (finCongr (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]))
  let B : Fin (m₁ * m₂) → Matrix (Fin d) (Fin d) ℤ := fun t =>
    B₁ (e.symm t).1 * B₂ (e.symm t).2
  have hcop_L : Nat.Coprime (L₁ ^ 2) (L₂ ^ 2) :=
    coprime_of_prime_supp hcop
      (fun r hr hd => hsupp₁ r hr (hr.dvd_of_dvd_pow hd))
      (fun r hr hd => hsupp₂ r hr (hr.dvd_of_dvd_pow hd))
  have hcop_qL : Nat.Coprime (q₁ * L₁ ^ 2) (q₂ * L₂ ^ 2) :=
    coprime_of_prime_supp hcop
      (fun r hr hd => by
        rcases hr.dvd_mul.mp hd with h1 | h2
        · exact h1
        · exact hsupp₁ r hr (hr.dvd_of_dvd_pow h2))
      (fun r hr hd => by
        rcases hr.dvd_mul.mp hd with h1 | h2
        · exact h1
        · exact hsupp₂ r hr (hr.dvd_of_dvd_pow h2))
  refine ⟨B, Nat.mul_pos hL₁ hL₂, Nat.mul_pos hm₁ hm₂, ?_, ?_, ?_⟩
  · intro r hr hd
    rcases hr.dvd_mul.mp hd with h1 | h2
    · exact dvd_mul_of_dvd_left (hsupp₁ r hr h1) q₂
    · exact dvd_mul_of_dvd_right (hsupp₂ r hr h2) q₁
  · intro t
    exact (hsim₁ _).mul (hsim₂ _)
  · intro w hw
    let P (t : Fin (m₁ * m₂)) : Prop :=
      DvdVec (((L₁ * L₂ : ℕ) : ℤ) ^ 2) ((B t)ᵀ *ᵥ w) ∧
      ¬ DvdVec (((q₁ * q₂ : ℕ) : ℤ) * ((L₁ * L₂ : ℕ) : ℤ) ^ 2) ((B t)ᵀ *ᵥ w)
    let Q (pr : Fin m₁ × Fin m₂) : Prop :=
      DvdVec (((L₁ * L₂ : ℕ) : ℤ) ^ 2) ((B₁ pr.1 * B₂ pr.2)ᵀ *ᵥ w) ∧
      ¬ DvdVec (((q₁ * q₂ : ℕ) : ℤ) * ((L₁ * L₂ : ℕ) : ℤ) ^ 2) ((B₁ pr.1 * B₂ pr.2)ᵀ *ᵥ w)
    have hcard_eq : ((univ.filter P).card : ℝ) =
        ∑ i : Fin m₁, ∑ j : Fin m₂, if Q (i, j) then (1 : ℝ) else 0 := by
      have hsumP : ((univ.filter P).card : ℝ) = ∑ t : Fin (m₁ * m₂), if P t then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole]
      have hprod := Fintype.sum_prod_type (f := fun pr : Fin m₁ × Fin m₂ => if Q pr then (1 : ℝ) else 0)
      rw [hsumP, ← hprod]
      symm
      refine Fintype.sum_equiv e (fun pr => if Q pr then (1 : ℝ) else 0)
        (fun t => if P t then (1 : ℝ) else 0) fun pr => ?_
      simp only [P, Q, B, Equiv.symm_apply_apply]
    rw [hcard_eq]
    let Hit₁ (i : Fin m₁) : Prop :=
      DvdVec ((L₁ : ℤ) ^ 2) ((B₁ i)ᵀ *ᵥ w) ∧
      ¬ DvdVec ((q₁ : ℤ) * (L₁ : ℤ) ^ 2) ((B₁ i)ᵀ *ᵥ w)
    have hrow : ∀ i : Fin m₁,
        (∑ j : Fin m₂, if Q (i, j) then (1 : ℝ) else 0) ≤
          (if Hit₁ i then (m₂ : ℝ) else 0) + δ₂ * (m₂ : ℝ) := by
      intro i
      by_cases hi : Hit₁ i
      · rw [if_pos hi]
        have hle : (∑ j : Fin m₂, if Q (i, j) then (1 : ℝ) else 0) ≤ ∑ _j : Fin m₂, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => by split_ifs <;> norm_num
        simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hle
        have hnonneg : 0 ≤ δ₂ * (m₂ : ℝ) := by positivity
        linarith
      · rw [if_neg hi, zero_add]
        let u : Fin d → ℤ := (B₁ i)ᵀ *ᵥ w
        have hu_ne : u ≠ 0 := (hsim₁ i).transpose_mulVec_ne_zero hL₁ hw
        have hsub_j : ∀ j : Fin m₂, Q (i, j) →
            DvdVec ((L₂ : ℤ) ^ 2) ((B₂ j)ᵀ *ᵥ u) ∧
            ¬ DvdVec ((q₂ : ℤ) * (L₂ : ℤ) ^ 2) ((B₂ j)ᵀ *ᵥ u) := by
          intro j ⟨hd1, hnd2⟩
          have heq_v : (B₁ i * B₂ j)ᵀ *ᵥ w = (B₂ j)ᵀ *ᵥ u := by
            rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
          rw [heq_v] at hd1 hnd2
          have hdL₁ : DvdVec ((L₁ : ℤ) ^ 2) ((B₂ j)ᵀ *ᵥ u) := fun k =>
            dvd_trans ⟨(L₂ : ℤ) ^ 2, by push_cast; ring⟩ (hd1 k)
          have hdL₂ : DvdVec ((L₂ : ℤ) ^ 2) ((B₂ j)ᵀ *ᵥ u) := fun k =>
            dvd_trans ⟨(L₁ : ℤ) ^ 2, by push_cast; ring⟩ (hd1 k)
          have hdL₁_u : DvdVec ((L₁ : ℤ) ^ 2) u := by
            have hmul := dvdVec_mulVec (B₂ j) hdL₁
            rw [Matrix.mulVec_mulVec, (hsim₂ j).2, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
            exact_mod_cast dvdVec_of_coprime_smul hcop_L (by exact_mod_cast hmul)
          have hdq₁_u : DvdVec ((q₁ : ℤ) * (L₁ : ℤ) ^ 2) u := by
            by_contra hc
            exact hi ⟨hdL₁_u, hc⟩
          have hdq₁_v : DvdVec ((q₁ : ℤ) * (L₁ : ℤ) ^ 2) ((B₂ j)ᵀ *ᵥ u) :=
            dvdVec_mulVec (B₂ j)ᵀ hdq₁_u
          refine ⟨hdL₂, fun hdq₂_v => hnd2 fun k => ?_⟩
          have hcopZ : IsCoprime ((q₁ * L₁ ^ 2 : ℕ) : ℤ) ((q₂ * L₂ ^ 2 : ℕ) : ℤ) :=
            Nat.isCoprime_iff_coprime.mpr hcop_qL
          have h1k : ((q₁ * L₁ ^ 2 : ℕ) : ℤ) ∣ ((B₂ j)ᵀ *ᵥ u) k := by exact_mod_cast hdq₁_v k
          have h2k : ((q₂ * L₂ ^ 2 : ℕ) : ℤ) ∣ ((B₂ j)ᵀ *ᵥ u) k := by exact_mod_cast hdq₂_v k
          have hprod := hcopZ.mul_dvd h1k h2k
          have hmul_eq :
              ((q₁ * L₁ ^ 2 : ℕ) : ℤ) * ((q₂ * L₂ ^ 2 : ℕ) : ℤ) =
                ((q₁ * q₂ : ℕ) : ℤ) * ((L₁ * L₂ : ℕ) : ℤ) ^ 2 := by
            push_cast; ring
          rwa [hmul_eq] at hprod
        have hle_j : (∑ j : Fin m₂, if Q (i, j) then (1 : ℝ) else 0) ≤
            ((univ.filter fun j : Fin m₂ =>
              DvdVec ((L₂ : ℤ) ^ 2) ((B₂ j)ᵀ *ᵥ u) ∧
              ¬ DvdVec ((q₂ : ℤ) * (L₂ : ℤ) ^ 2) ((B₂ j)ᵀ *ᵥ u)).card : ℝ) := by
          rw [← Finset.sum_boole]
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hqij : Q (i, j)
          · rw [if_pos hqij, if_pos (hsub_j j hqij)]
          · rw [if_neg hqij]; split_ifs <;> norm_num
        exact hle_j.trans (halg₂ u hu_ne)
    calc
      (∑ i : Fin m₁, ∑ j : Fin m₂, if Q (i, j) then (1 : ℝ) else 0)
          ≤ ∑ i : Fin m₁, ((if Hit₁ i then (m₂ : ℝ) else 0) + δ₂ * (m₂ : ℝ)) :=
        Finset.sum_le_sum fun i _ => hrow i
      _ = ((univ.filter Hit₁).card : ℝ) * (m₂ : ℝ) + (m₁ : ℝ) * (δ₂ * (m₂ : ℝ)) := by
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_boole, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> ring
        · simp
      _ ≤ (δ₁ * (m₁ : ℝ)) * (m₂ : ℝ) + (m₁ : ℝ) * (δ₂ * (m₂ : ℝ)) := by
        have h1 := halg₁ w hw
        have hm₂_nn : (0 : ℝ) ≤ (m₂ : ℝ) := Nat.cast_nonneg m₂
        nlinarith
      _ = (δ₁ + δ₂) * ((m₁ * m₂ : ℕ) : ℝ) := by push_cast; ring

private lemma algFilter_of_primePower {d : ℕ}
    (hpp : ∀ p a : ℕ, p.Prime → 1 ≤ a → ∀ δ : ℝ, 0 < δ →
      ∃ (L m : ℕ) (B : Fin m → Matrix (Fin d) (Fin d) ℤ), AlgFilter (p ^ a) L m B δ) :
    ∀ q : ℕ, 0 < q → ∀ δ : ℝ, 0 < δ →
      ∃ (L m : ℕ) (B : Fin m → Matrix (Fin d) (Fin d) ℤ), AlgFilter q L m B δ := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq δ hδ
    by_cases hq1 : q = 1
    · subst hq1
      refine ⟨1, 1, fun _ => (1 : Matrix (Fin d) (Fin d) ℤ), by omega, by omega,
        fun r hr hd => by exact absurd hd hr.not_dvd_one, fun _ => isOrthoSim_one, fun w _ => ?_⟩
      dsimp only
      have hempty : (univ.filter fun _ : Fin 1 =>
          DvdVec (((1 : ℕ) : ℤ) ^ 2) ((1 : Matrix (Fin d) (Fin d) ℤ)ᵀ *ᵥ w) ∧
          ¬ DvdVec (((1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ) ^ 2) ((1 : Matrix (Fin d) (Fin d) ℤ)ᵀ *ᵥ w)) = ∅ := by
        ext i
        simp [DvdVec]
      rw [hempty, card_empty, Nat.cast_zero]
      positivity
    · let p := q.minFac
      have hp : p.Prime := Nat.minFac_prime hq1
      have hpd : p ∣ q := Nat.minFac_dvd q
      let a := q.factorization p
      have ha : 1 ≤ a := by
        have hpos : 0 < q.factorization p := hp.factorization_pos_of_dvd (by omega) hpd
        omega
      let q₁ := p ^ a
      let q₂ := q / q₁
      have hq₁_dvd : q₁ ∣ q := Nat.ordProj_dvd q p
      have hq_eq : q₁ * q₂ = q := Nat.mul_div_cancel' hq₁_dvd
      have hq₁_ge : 2 ≤ q₁ := by
        have h1 : p ≤ p ^ a := Nat.le_self_pow (by omega) p
        have h2 : 2 ≤ p := hp.two_le
        omega
      have hq₂_pos : 0 < q₂ := by
        rcases Nat.eq_zero_or_pos q₂ with h0 | hpos
        · rw [h0, mul_zero] at hq_eq; omega
        · exact hpos
      by_cases hq₂1 : q₂ = 1
      · have heq : q = p ^ a := by rw [← hq_eq, hq₂1, mul_one]
        rw [heq]
        exact hpp p a hp ha δ hδ
      · have hq₂_lt : q₂ < q := by nlinarith
        have hcop : Nat.Coprime q₁ q₂ :=
          (Nat.coprime_ordCompl hp (show q ≠ 0 by omega)).pow_left a
        obtain ⟨L₁, m₁, B₁, hF₁⟩ := hpp p a hp ha (δ / 2) (by linarith)
        obtain ⟨L₂, m₂, B₂, hF₂⟩ := ih q₂ hq₂_lt hq₂_pos (δ / 2) (by linarith)
        obtain ⟨B, hF⟩ := algFilter_mul (by linarith) (by linarith) hcop hF₁ hF₂
        rw [hq_eq, add_halves] at hF
        exact ⟨L₁ * L₂, m₁ * m₂, B, hF⟩

-- ============================================================================
-- Section 3: Vector p-adic valuation
-- ============================================================================

private noncomputable def vecVal {d : ℕ} (p : ℕ) (w : Fin d → ℤ) : ℕ :=
  if h : (univ.filter fun i : Fin d => w i ≠ 0).Nonempty then
    ((univ.filter fun i : Fin d => w i ≠ 0).image (fun i => padicValNat p (w i).natAbs)).min'
      (Finset.Nonempty.image h _)
  else 0

private lemma int_pow_dvd_iff_le_padicValNat {p k : ℕ} (hp : p.Prime) {x : ℤ} (hx : x ≠ 0) :
    ((p : ℤ) ^ k ∣ x) ↔ k ≤ padicValNat p x.natAbs := by
  have h1 : ((p : ℤ) ^ k ∣ x) ↔ (p ^ k ∣ x.natAbs) := by
    rw [← Int.natCast_pow, Int.natCast_dvd]
  rw [h1]
  exact padicValNat_dvd_iff_le_of_ne_one hp.ne_one (Int.natAbs_ne_zero.mpr hx)

private lemma dvdVec_pow_iff {d p k : ℕ} (hp : p.Prime) {w : Fin d → ℤ} (hw : w ≠ 0) :
    DvdVec ((p : ℤ) ^ k) w ↔ k ≤ vecVal p w := by
  have hne : (univ.filter fun i : Fin d => w i ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hw
    funext i
    by_contra hi
    have : i ∈ univ.filter fun j : Fin d => w j ≠ 0 := mem_filter.mpr ⟨mem_univ i, hi⟩
    rw [h] at this
    exact notMem_empty i this
  unfold vecVal
  rw [dif_pos hne, Finset.le_min'_iff]
  constructor
  · intro hd m hm
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
    have hwi : w i ≠ 0 := (mem_filter.mp hi).2
    exact (int_pow_dvd_iff_le_padicValNat hp hwi).mp (hd i)
  · intro hle i
    by_cases hwi : w i = 0
    · rw [hwi]; exact dvd_zero _
    · rw [int_pow_dvd_iff_le_padicValNat hp hwi]
      exact hle _ (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hwi⟩, rfl⟩)

private lemma vecVal_smul_pow {d p c : ℕ} (hp : p.Prime) {w : Fin d → ℤ} (hw : w ≠ 0) :
    vecVal p (((p : ℤ) ^ c) • w) = c + vecVal p w := by
  have hpne : ((p : ℤ) ^ c) ≠ 0 := pow_ne_zero c (Int.natCast_ne_zero.mpr hp.ne_zero)
  have hpw_ne : ((p : ℤ) ^ c) • w ≠ 0 := by
    intro hz
    apply hw
    funext i
    have hi := congrFun hz i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hpne
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hd : DvdVec ((p : ℤ) ^ (c + vecVal p w + 1)) (((p : ℤ) ^ c) • w) :=
      (dvdVec_pow_iff hp hpw_ne).mpr (by omega)
    have hd' : DvdVec ((p : ℤ) ^ (vecVal p w + 1)) w := by
      intro i
      obtain ⟨t, ht⟩ := hd i
      simp only [Pi.smul_apply, smul_eq_mul] at ht
      refine ⟨t, ?_⟩
      have ht' : (p : ℤ) ^ c * w i = (p : ℤ) ^ c * ((p : ℤ) ^ (vecVal p w + 1) * t) := by
        rw [ht, ← mul_assoc, ← pow_add, add_assoc]
      exact mul_left_cancel₀ hpne ht'
    have := (dvdVec_pow_iff hp hw).mp hd'
    omega
  · rw [← dvdVec_pow_iff hp hpw_ne]
    have hd : DvdVec ((p : ℤ) ^ vecVal p w) w := (dvdVec_pow_iff hp hw).mpr le_rfl
    intro i
    obtain ⟨t, ht⟩ := hd i
    refine ⟨t, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [ht, pow_add, mul_assoc]

private lemma vecVal_primitive {d p : ℕ} (hp : p.Prime) {w : Fin d → ℤ} (hw : w ≠ 0) :
    ∃ w₀ : Fin d → ℤ, w = ((p : ℤ) ^ vecVal p w) • w₀ ∧ ¬ DvdVec (p : ℤ) w₀ ∧ w₀ ≠ 0 := by
  have hd : DvdVec ((p : ℤ) ^ vecVal p w) w := (dvdVec_pow_iff hp hw).mpr le_rfl
  let w₀ : Fin d → ℤ := fun i => w i / (p : ℤ) ^ vecVal p w
  have heq : w = ((p : ℤ) ^ vecVal p w) • w₀ := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, w₀]
    exact (Int.mul_ediv_cancel' (hd i)).symm
  have hnd : ¬ DvdVec (p : ℤ) w₀ := by
    intro h
    have hd1 : DvdVec ((p : ℤ) ^ (vecVal p w + 1)) w := by
      intro i
      have hi : w i = (p : ℤ) ^ vecVal p w * w₀ i := by
        simpa [Pi.smul_apply, smul_eq_mul] using congrFun heq i
      rw [hi, pow_succ]
      obtain ⟨t, ht⟩ := h i
      exact ⟨t, by rw [ht]; ring⟩
    have := (dvdVec_pow_iff hp hw).mp hd1
    omega
  have hne : w₀ ≠ 0 := by
    intro hz
    rw [hz, smul_zero] at heq
    exact hw heq
  exact ⟨w₀, heq, hnd, hne⟩

private lemma vecVal_ortho_le {d p s : ℕ} (hp : p.Prime) {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : IsOrthoSim (p ^ s) A) {w₀ : Fin d → ℤ} (hnd : ¬ DvdVec (p : ℤ) w₀) :
    vecVal p (Aᵀ *ᵥ w₀) ≤ 2 * s := by
  have hw₀ : w₀ ≠ 0 := fun hz => hnd (hz ▸ fun _ => dvd_zero _)
  have hne : Aᵀ *ᵥ w₀ ≠ 0 := hA.transpose_mulVec_ne_zero (pow_pos hp.pos s) hw₀
  by_contra hgt
  push Not at hgt
  have hd : DvdVec ((p : ℤ) ^ (2 * s + 1)) (Aᵀ *ᵥ w₀) := (dvdVec_pow_iff hp hne).mpr (by omega)
  have hmul := dvdVec_mulVec A hd
  rw [Matrix.mulVec_mulVec, hA.2, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
  apply hnd
  intro i
  obtain ⟨t, ht⟩ := hmul i
  simp only [Pi.smul_apply, smul_eq_mul] at ht
  refine ⟨t, ?_⟩
  have hne_p : ((p : ℤ) ^ (2 * s)) ≠ 0 := pow_ne_zero (2 * s) (Int.natCast_ne_zero.mpr hp.ne_zero)
  have ht' : (p : ℤ) ^ (2 * s) * w₀ i = (p : ℤ) ^ (2 * s) * ((p : ℤ) * t) := by
    calc
      (p : ℤ) ^ (2 * s) * w₀ i = ((p ^ s : ℕ) : ℤ) ^ 2 * w₀ i := by
        push_cast; rw [← pow_mul, mul_comm s 2]
      _ = (p : ℤ) ^ (2 * s + 1) * t := ht
      _ = (p : ℤ) ^ (2 * s) * ((p : ℤ) * t) := by rw [pow_succ]; ring
  exact mul_left_cancel₀ hne_p ht'

-- ============================================================================
-- Section 4: Counting lemmas and one-step negative-drift Householder families
-- ============================================================================

private lemma perm_hit_card {d : ℕ} (S : Finset (Fin d)) (i₀ : Fin d) :
    ((univ : Finset (Equiv.Perm (Fin d))).filter fun σ => σ i₀ ∈ S).card * d =
      S.card * Fintype.card (Equiv.Perm (Fin d)) := by
  have hfiber : ∀ j₁ j₂ : Fin d,
      ((univ : Finset (Equiv.Perm (Fin d))).filter fun σ => σ i₀ = j₁).card =
      ((univ : Finset (Equiv.Perm (Fin d))).filter fun σ => σ i₀ = j₂).card := by
    intro j₁ j₂
    refine Finset.card_bij (fun σ _ => Equiv.swap j₁ j₂ * σ) ?_ ?_ ?_
    · intro σ hσ
      have h1 : σ i₀ = j₁ := (mem_filter.mp hσ).2
      exact mem_filter.mpr ⟨mem_univ _, by simp [Equiv.Perm.mul_apply, h1]⟩
    · intro σ₁ _ σ₂ _ heq
      exact mul_left_cancel heq
    · intro τ hτ
      have h2 : τ i₀ = j₂ := (mem_filter.mp hτ).2
      refine ⟨Equiv.swap j₁ j₂ * τ, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · simp [Equiv.Perm.mul_apply, h2]
      · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  let c := ((univ : Finset (Equiv.Perm (Fin d))).filter fun σ => σ i₀ = i₀).card
  have hsum_all : Fintype.card (Equiv.Perm (Fin d)) = d * c := by
    have hpart : (univ : Finset (Equiv.Perm (Fin d))).card =
        ∑ j : Fin d, ((univ : Finset (Equiv.Perm (Fin d))).filter fun σ => σ i₀ = j).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext σ; simp
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro σ h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [← Finset.card_univ, hpart]
    have hconst : ∀ j : Fin d,
        ((univ : Finset (Equiv.Perm (Fin d))).filter fun σ => σ i₀ = j).card = c :=
      fun j => hfiber j i₀
    simp [hconst]
  have hsum_S : ((univ : Finset (Equiv.Perm (Fin d))).filter fun σ => σ i₀ ∈ S).card =
      S.card * c := by
    have hpart : ((univ : Finset (Equiv.Perm (Fin d))).filter fun σ => σ i₀ ∈ S) =
        S.biUnion (fun j => (univ : Finset (Equiv.Perm (Fin d))).filter fun σ => σ i₀ = j) := by
      ext σ; simp
    rw [hpart, Finset.card_biUnion]
    · have hconst : ∀ j ∈ S,
          ((univ : Finset (Equiv.Perm (Fin d))).filter fun σ => σ i₀ = j).card = c :=
        fun j _ => hfiber j i₀
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro σ h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  rw [hsum_all, hsum_S]
  ring

private lemma exists_perm_map_finset {d : ℕ} {A B : Finset (Fin d)} (hcard : A.card = B.card) :
    ∃ τ : Equiv.Perm (Fin d), ∀ i, τ i ∈ B ↔ i ∈ A := by
  have hc_compl : (Aᶜ : Finset (Fin d)).card = (Bᶜ : Finset (Fin d)).card := by
    rw [Finset.card_compl, Finset.card_compl, hcard]
  let e₁ : {x // x ∈ A} ≃ {y // y ∈ B} := Finset.equivOfCardEq hcard
  let e₂ : {x // x ∈ Aᶜ} ≃ {y // y ∈ Bᶜ} := Finset.equivOfCardEq hc_compl
  let f : Fin d → Fin d := fun i =>
    if hi : i ∈ A then (e₁ ⟨i, hi⟩).1 else (e₂ ⟨i, mem_compl.mpr hi⟩).1
  let g : Fin d → Fin d := fun j =>
    if hj : j ∈ B then (e₁.symm ⟨j, hj⟩).1 else (e₂.symm ⟨j, mem_compl.mpr hj⟩).1
  have hfg : ∀ i, g (f i) = i := by
    intro i
    by_cases hi : i ∈ A
    · have hfi : f i ∈ B := by dsimp [f]; rw [dif_pos hi]; exact (e₁ ⟨i, hi⟩).2
      dsimp [g]; rw [dif_pos hfi]
      have : (⟨f i, hfi⟩ : {y // y ∈ B}) = e₁ ⟨i, hi⟩ := by
        apply Subtype.ext; dsimp [f]; rw [dif_pos hi]
      rw [this, Equiv.symm_apply_apply]
    · have hfi : f i ∉ B := by
        dsimp [f]; rw [dif_neg hi]; exact mem_compl.mp (e₂ ⟨i, mem_compl.mpr hi⟩).2
      dsimp [g]; rw [dif_neg hfi]
      have : (⟨f i, mem_compl.mpr hfi⟩ : {y // y ∈ Bᶜ}) = e₂ ⟨i, mem_compl.mpr hi⟩ := by
        apply Subtype.ext; dsimp [f]; rw [dif_neg hi]
      rw [this, Equiv.symm_apply_apply]
  have hgf : ∀ j, f (g j) = j := by
    intro j
    by_cases hj : j ∈ B
    · have hgj : g j ∈ A := by dsimp [g]; rw [dif_pos hj]; exact (e₁.symm ⟨j, hj⟩).2
      dsimp [f]; rw [dif_pos hgj]
      have : (⟨g j, hgj⟩ : {x // x ∈ A}) = e₁.symm ⟨j, hj⟩ := by
        apply Subtype.ext; dsimp [g]; rw [dif_pos hj]
      rw [this, Equiv.apply_symm_apply]
    · have hgj : g j ∉ A := by
        dsimp [g]; rw [dif_neg hj]; exact mem_compl.mp (e₂.symm ⟨j, mem_compl.mpr hj⟩).2
      dsimp [f]; rw [dif_neg hgj]
      have : (⟨g j, mem_compl.mpr hgj⟩ : {x // x ∈ Aᶜ}) = e₂.symm ⟨j, mem_compl.mpr hj⟩ := by
        apply Subtype.ext; dsimp [g]; rw [dif_neg hj]
      rw [this, Equiv.apply_symm_apply]
  refine ⟨⟨f, g, hfg, hgf⟩, fun i => ?_⟩
  change f i ∈ B ↔ i ∈ A
  by_cases hi : i ∈ A
  · simp [f, hi, (e₁ ⟨i, hi⟩).2]
  · have : (e₂ ⟨i, mem_compl.mpr hi⟩).1 ∉ B := mem_compl.mp (e₂ ⟨i, mem_compl.mpr hi⟩).2
    simp [f, hi, this]

private lemma perm_support_match_card {d : ℕ} (S₀ S : Finset (Fin d))
    (hcard : S.card = S₀.card) :
    ((univ : Finset (Equiv.Perm (Fin d))).filter fun σ => ∀ i, σ i ∈ S₀ ↔ i ∈ S).card *
      d.choose S₀.card = Fintype.card (Equiv.Perm (Fin d)) := by
  let r := S₀.card
  let Psets : Finset (Finset (Fin d)) := (univ : Finset (Fin d)).powersetCard r
  have hPsets_card : Psets.card = d.choose r := by
    simp [Psets, Finset.card_powersetCard]
  have hfiber : ∀ T₁ ∈ Psets, ∀ T₂ ∈ Psets,
      ((univ : Finset (Equiv.Perm (Fin d))).filter fun σ => ∀ i, σ i ∈ S₀ ↔ i ∈ T₁).card =
      ((univ : Finset (Equiv.Perm (Fin d))).filter fun σ => ∀ i, σ i ∈ S₀ ↔ i ∈ T₂).card := by
    intro T₁ hT₁ T₂ hT₂
    have hc1 : T₁.card = r := (mem_powersetCard.mp hT₁).2
    have hc2 : T₂.card = r := (mem_powersetCard.mp hT₂).2
    obtain ⟨τ, hτ⟩ := exists_perm_map_finset (A := T₂) (B := T₁) (by omega)
    refine Finset.card_bij (fun σ _ => σ * τ) ?_ ?_ ?_
    · intro σ hσ
      have h1 := (mem_filter.mp hσ).2
      refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
      simp only [Equiv.Perm.mul_apply]
      rw [h1 (τ i), hτ i]
    · intro σ₁ _ σ₂ _ heq
      exact mul_right_cancel heq
    · intro ρ hρ
      have h2 := (mem_filter.mp hρ).2
      refine ⟨ρ * τ⁻¹, mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩, by simp⟩
      simp only [Equiv.Perm.mul_apply]
      rw [h2 (τ⁻¹ i), ← hτ (τ⁻¹ i)]
      simp
  have hS_in : S ∈ Psets := mem_powersetCard.mpr ⟨subset_univ S, hcard⟩
  let c := ((univ : Finset (Equiv.Perm (Fin d))).filter fun σ => ∀ i, σ i ∈ S₀ ↔ i ∈ S).card
  have hpart : (univ : Finset (Equiv.Perm (Fin d))) =
      Psets.biUnion (fun T => (univ : Finset (Equiv.Perm (Fin d))).filter fun σ => ∀ i, σ i ∈ S₀ ↔ i ∈ T) := by
    ext σ
    simp only [mem_univ, mem_biUnion, mem_filter, true_and, true_iff]
    let T := univ.filter fun i => σ i ∈ S₀
    have hT_card : T.card = r := by
      have : T = S₀.map σ.symm.toEmbedding := by
        ext i; simp [T]
      rw [this, Finset.card_map]
    exact ⟨T, mem_powersetCard.mpr ⟨subset_univ T, hT_card⟩, fun i => by simp [T]⟩
  have htot : Fintype.card (Equiv.Perm (Fin d)) = Psets.card * c := by
    rw [← Finset.card_univ, hpart, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun T hT => hfiber T hT S hS_in), Finset.sum_const, smul_eq_mul]
    · intro T₁ _ T₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro σ h1 h2
      apply hne
      ext i
      rw [← (mem_filter.mp h1).2 i, (mem_filter.mp h2).2 i]
  rw [htot, hPsets_card]
  ring

private lemma sign_flip_lower {d : ℕ} (P : (Fin d → Bool) → Prop) [DecidablePred P] (i₀ : Fin d)
    (hcover : ∀ ε : Fin d → Bool, P ε ∨ P (Function.update ε i₀ (!ε i₀))) :
    Fintype.card (Fin d → Bool) ≤ 2 * ((univ : Finset (Fin d → Bool)).filter P).card := by
  let flip : (Fin d → Bool) → (Fin d → Bool) := fun ε => Function.update ε i₀ (!ε i₀)
  have hflip_inv : Function.Involutive flip := by
    intro ε; funext j
    by_cases hj : j = i₀
    · subst hj; simp [flip]
    · simp [flip, hj]
  have hcard_flip :
      ((univ : Finset (Fin d → Bool)).filter fun ε => P (flip ε)).card =
      ((univ : Finset (Fin d → Bool)).filter P).card := by
    refine Finset.card_bij (fun ε _ => flip ε) ?_ ?_ ?_
    · intro ε hε; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hε).2⟩
    · intro ε₁ _ ε₂ _ heq; exact hflip_inv.injective heq
    · intro ε hε
      exact ⟨flip ε, mem_filter.mpr ⟨mem_univ _, by rw [hflip_inv ε]; exact (mem_filter.mp hε).2⟩,
        hflip_inv ε⟩
  have hunion : (univ : Finset (Fin d → Bool)) ⊆
      ((univ : Finset (Fin d → Bool)).filter P) ∪
      ((univ : Finset (Fin d → Bool)).filter fun ε => P (flip ε)) := by
    intro ε _
    rcases hcover ε with h1 | h2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ ε, h1⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ ε, h2⟩)
  have hle := (Finset.card_le_card hunion).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ, hcard_flip] at hle
  omega

private lemma sign_flip_upper {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty)
    (Q : (Fin d → Bool) → Prop) [DecidablePred Q]
    (huniq : ∀ k₀ ∈ S, ∀ ε₁ ε₂ : Fin d → Bool,
      Q ε₁ → Q ε₂ → ε₁ k₀ = ε₂ k₀ → ∀ k ∈ S, ε₁ k = ε₂ k) :
    ((univ : Finset (Fin d → Bool)).filter Q).card * 2 ^ (S.card - 1) ≤
      Fintype.card (Fin d → Bool) := by
  obtain ⟨k₀, hk₀⟩ := hS
  let T := S.erase k₀
  have hT_card : T.card = S.card - 1 := Finset.card_erase_of_mem hk₀
  let Φ : {ε : Fin d → Bool // Q ε} × (T → Bool) → (Fin d → Bool) :=
    fun ⟨⟨ε, _⟩, b⟩ i => if hi : i ∈ T then xor (ε i) (b ⟨i, hi⟩) else ε i
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨⟨ε₁, hQ₁⟩, b₁⟩ ⟨⟨ε₂, hQ₂⟩, b₂⟩ heq
    have hk₀_nt : k₀ ∉ T := notMem_erase k₀ S
    have heq_k₀ : ε₁ k₀ = ε₂ k₀ := by
      have h := congrFun heq k₀
      simpa [Φ, hk₀_nt] using h
    have heq_S : ∀ k ∈ S, ε₁ k = ε₂ k := huniq k₀ hk₀ ε₁ ε₂ hQ₁ hQ₂ heq_k₀
    have hε : ε₁ = ε₂ := by
      funext i
      by_cases hi : i ∈ S
      · exact heq_S i hi
      · have hi_nt : i ∉ T := fun hc => hi (mem_of_mem_erase hc)
        have h := congrFun heq i
        simpa [Φ, hi_nt] using h
    have hb : b₁ = b₂ := by
      funext ⟨i, hi⟩
      have h := congrFun heq i
      simp only [Φ, dif_pos hi, hε] at h
      cases ε₂ i <;> cases h1 : b₁ ⟨i, hi⟩ <;> cases h2 : b₂ ⟨i, hi⟩ <;> simp_all
    cases hε
    cases hb
    rfl
  have hle := Fintype.card_le_of_injective Φ hΦ_inj
  rw [Fintype.card_prod, Fintype.card_pi] at hle
  simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hT_card] at hle
  have hsub_card : Fintype.card {ε : Fin d → Bool // Q ε} =
      ((univ : Finset (Fin d → Bool)).filter Q).card := by
    rw [Fintype.card_subtype]
  rw [hsub_card] at hle
  exact hle

private def uVec {d : ℕ} (u₀ : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool)
    (i : Fin d) : ℤ :=
  (if ε i then (1 : ℤ) else -1) * u₀ (σ i)

private lemma uVec_dot_self {d : ℕ} (u₀ : Fin d → ℤ) (σ : Equiv.Perm (Fin d))
    (ε : Fin d → Bool) : uVec u₀ σ ε ⬝ᵥ uVec u₀ σ ε = u₀ ⬝ᵥ u₀ := by
  simp only [dotProduct, uVec]
  have hsq : ∀ i : Fin d,
      ((if ε i then (1 : ℤ) else -1) * u₀ (σ i)) * ((if ε i then (1 : ℤ) else -1) * u₀ (σ i)) =
        u₀ (σ i) * u₀ (σ i) := by
    intro i; cases ε i <;> simp
  simp_rw [hsq]
  exact Equiv.sum_comp σ (fun j => u₀ j * u₀ j)

private def houseOdd {d : ℕ} (N : ℤ) (u : Fin d → ℤ) : Matrix (Fin d) (Fin d) ℤ :=
  N • (1 : Matrix (Fin d) (Fin d) ℤ) - (2 : ℤ) • Matrix.vecMulVec u u

private lemma vecMulVec_mulVec_apply {d : ℕ} (u w : Fin d → ℤ) (k : Fin d) :
    (Matrix.vecMulVec u u *ᵥ w) k = (u ⬝ᵥ w) * u k := by
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma houseOdd_transpose {d : ℕ} (N : ℤ) (u : Fin d → ℤ) :
    (houseOdd N u)ᵀ = houseOdd N u := by
  ext i j
  simp only [houseOdd, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h; ring
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']; ring

private lemma houseOdd_ortho {d : ℕ} {L : ℕ} {u : Fin d → ℤ} (hu : u ⬝ᵥ u = (L : ℤ)) :
    IsOrthoSim L (houseOdd (L : ℤ) u) := by
  have hsq : houseOdd (L : ℤ) u * houseOdd (L : ℤ) u =
      ((L : ℤ) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℤ) := by
    ext i j
    simp only [houseOdd, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    have hexp : ∀ k : Fin d,
        ((L : ℤ) * (if i = k then 1 else 0) - 2 * (u i * u k)) *
        ((L : ℤ) * (if k = j then 1 else 0) - 2 * (u k * u j)) =
        (L : ℤ) ^ 2 * (if i = k then 1 else 0) * (if k = j then 1 else 0)
        - 2 * (L : ℤ) * (if i = k then 1 else 0) * (u k * u j)
        - 2 * (L : ℤ) * (u i * u k) * (if k = j then 1 else 0)
        + 4 * (u i * u j) * (u k * u k) := fun k => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ k : Fin d, (L : ℤ) ^ 2 * (if i = k then 1 else 0) * (if k = j then 1 else 0)) =
        (L : ℤ) ^ 2 * (if i = j then 1 else 0) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · intro hi; exact absurd (mem_univ i) hi
    have h2 : (∑ k : Fin d, 2 * (L : ℤ) * (if i = k then 1 else 0) * (u k * u j)) =
        2 * (L : ℤ) * (u i * u j) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · intro hi; exact absurd (mem_univ i) hi
    have h3 : (∑ k : Fin d, 2 * (L : ℤ) * (u i * u k) * (if k = j then 1 else 0)) =
        2 * (L : ℤ) * (u i * u j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (mem_univ j) hj
    have h4 : (∑ k : Fin d, 4 * (u i * u j) * (u k * u k)) = 4 * (u i * u j) * (L : ℤ) := by
      rw [← Finset.mul_sum]
      simpa [dotProduct] using congrArg (fun t => 4 * (u i * u j) * t) hu
    rw [h1, h2, h3, h4]
    ring
  exact ⟨by rw [houseOdd_transpose]; exact hsq, by rw [houseOdd_transpose]; exact hsq⟩

private def houseTwo {d : ℕ} (u : Fin d → ℤ) : Matrix (Fin d) (Fin d) ℤ :=
  (16 : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ) - Matrix.vecMulVec u u

private lemma houseTwo_transpose {d : ℕ} (u : Fin d → ℤ) : (houseTwo u)ᵀ = houseTwo u := by
  ext i j
  simp only [houseTwo, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h; ring
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']; ring

private lemma houseTwo_ortho {d : ℕ} {u : Fin d → ℤ} (hu : u ⬝ᵥ u = 32) :
    IsOrthoSim 16 (houseTwo u) := by
  have hsq : houseTwo u * houseTwo u = ((16 : ℤ) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℤ) := by
    ext i j
    simp only [houseTwo, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    have hexp : ∀ k : Fin d,
        (16 * (if i = k then 1 else 0) - u i * u k) *
        (16 * (if k = j then 1 else 0) - u k * u j) =
        256 * (if i = k then 1 else 0) * (if k = j then 1 else 0)
        - 16 * (if i = k then 1 else 0) * (u k * u j)
        - 16 * (u i * u k) * (if k = j then 1 else 0)
        + (u i * u j) * (u k * u k) := fun k => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ k : Fin d, (256 : ℤ) * (if i = k then 1 else 0) * (if k = j then 1 else 0)) =
        256 * (if i = j then 1 else 0) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · intro hi; exact absurd (mem_univ i) hi
    have h2 : (∑ k : Fin d, (16 : ℤ) * (if i = k then 1 else 0) * (u k * u j)) =
        16 * (u i * u j) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · intro hi; exact absurd (mem_univ i) hi
    have h3 : (∑ k : Fin d, (16 : ℤ) * (u i * u k) * (if k = j then 1 else 0)) =
        16 * (u i * u j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (mem_univ j) hj
    have h4 : (∑ k : Fin d, (u i * u j) * (u k * u k)) = (u i * u j) * 32 := by
      rw [← Finset.mul_sum]
      simpa [dotProduct] using congrArg (fun t => (u i * u j) * t) hu
    rw [h1, h2, h3, h4]
    ring
  exact ⟨by rw [houseTwo_transpose]; exact hsq, by rw [houseTwo_transpose]; exact hsq⟩

private lemma choose_ge_self {d r : ℕ} (hd : 5 ≤ d) (hr1 : 2 ≤ r) (hr2 : r ≤ 5) :
    d ≤ (r - 1) * 2 ^ (r - 2) * d.choose r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have h2 : 2 * (k + 5) ≤ (k + 5).choose 2 := by
    rw [Nat.choose_two_right]
    have hsub : (k + 5) - 1 = k + 4 := by omega
    rw [hsub]
    have : 4 * (k + 5) ≤ (k + 5) * (k + 4) := by nlinarith
    omega
  have h3 : 2 * (k + 5) ≤ (k + 5).choose 3 := by
    have h : (k + 5).choose 3 * 3 = (k + 5).choose 2 * ((k + 5) - 2) :=
      Nat.choose_succ_right_eq (k + 5) 2
    have hsub : (k + 5) - 2 = k + 3 := by omega
    rw [hsub] at h
    have : 6 * (k + 5) ≤ (k + 5).choose 2 * (k + 3) := by nlinarith
    omega
  have h4 : k + 5 ≤ (k + 5).choose 4 := by
    have h : (k + 5).choose 4 * 4 = (k + 5).choose 3 * ((k + 5) - 3) :=
      Nat.choose_succ_right_eq (k + 5) 3
    have hsub : (k + 5) - 3 = k + 2 := by omega
    rw [hsub] at h
    have : 4 * (k + 5) ≤ (k + 5).choose 3 * (k + 2) := by nlinarith
    omega
  interval_cases r
  · norm_num; omega
  · norm_num; omega
  · norm_num; omega
  · norm_num
    match k with
    | 0 => decide
    | 1 => decide
    | k' + 2 =>
      have h4' : 2 * (k' + 2 + 5) ≤ (k' + 2 + 5).choose 4 := by
        have h : (k' + 2 + 5).choose 4 * 4 = (k' + 2 + 5).choose 3 * ((k' + 2 + 5) - 3) :=
          Nat.choose_succ_right_eq (k' + 2 + 5) 3
        have hsub : (k' + 2 + 5) - 3 = k' + 4 := by omega
        rw [hsub] at h
        have : 8 * (k' + 2 + 5) ≤ (k' + 2 + 5).choose 3 * (k' + 4) := by nlinarith
        omega
      have h5 : k' + 2 + 5 ≤ (k' + 2 + 5).choose 5 := by
        have h : (k' + 2 + 5).choose 5 * 5 = (k' + 2 + 5).choose 4 * ((k' + 2 + 5) - 4) :=
          Nat.choose_succ_right_eq (k' + 2 + 5) 4
        have hsub : (k' + 2 + 5) - 4 = k' + 3 := by omega
        rw [hsub] at h
        have : 5 * (k' + 2 + 5) ≤ (k' + 2 + 5).choose 4 * (k' + 3) := by nlinarith
        omega
      omega

private lemma choose_four_ge {d : ℕ} (hd : 5 ≤ d) : d ≤ d.choose 4 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have h2 : 2 * (k + 5) ≤ (k + 5).choose 2 := by
    rw [Nat.choose_two_right]
    have hsub : (k + 5) - 1 = k + 4 := by omega
    rw [hsub]
    have : 4 * (k + 5) ≤ (k + 5) * (k + 4) := by nlinarith
    omega
  have h3 : 2 * (k + 5) ≤ (k + 5).choose 3 := by
    have h : (k + 5).choose 3 * 3 = (k + 5).choose 2 * ((k + 5) - 2) :=
      Nat.choose_succ_right_eq (k + 5) 2
    have hsub : (k + 5) - 2 = k + 3 := by omega
    rw [hsub] at h
    have : 6 * (k + 5) ≤ (k + 5).choose 2 * (k + 3) := by nlinarith
    omega
  have h : (k + 5).choose 4 * 4 = (k + 5).choose 3 * ((k + 5) - 3) :=
    Nat.choose_succ_right_eq (k + 5) 3
  have hsub : (k + 5) - 3 = k + 2 := by omega
  rw [hsub] at h
  have : 4 * (k + 5) ≤ (k + 5).choose 3 * (k + 2) := by nlinarith
  omega

-- Factored helpers for odd p so each lemma elaborates cleanly and quickly
private lemma odd_neg_row {d p : ℕ} (hp : p.Prime) (hp_ndvd2 : ¬ (p : ℤ) ∣ 2)
    (u₀ w₀ : Fin d → ℤ) (hu₀ : u₀ ⬝ᵥ u₀ = (p : ℤ) ^ 2) (hw₀_ne : w₀ ≠ 0)
    (i₀ : Fin d) (hwi₀ : ¬ (p : ℤ) ∣ w₀ i₀)
    (σ : Equiv.Perm (Fin d)) (hσ : ¬ (p : ℤ) ∣ u₀ (σ i₀)) :
    Fintype.card (Fin d → Bool) ≤
      2 * ((univ : Finset (Fin d → Bool)).filter fun ε =>
        vecVal p ((houseOdd ((p : ℤ) ^ 2) (uVec u₀ σ ε))ᵀ *ᵥ w₀) = 0).card := by
  have hp_primeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  apply sign_flip_lower _ i₀
  intro ε
  let ε' := Function.update ε i₀ (!ε i₀)
  have hdot_diff : ¬ (p : ℤ) ∣ (uVec u₀ σ ε ⬝ᵥ w₀) ∨ ¬ (p : ℤ) ∣ (uVec u₀ σ ε' ⬝ᵥ w₀) := by
    by_contra hboth
    push Not at hboth
    have hdiff_dvd : (p : ℤ) ∣ (uVec u₀ σ ε ⬝ᵥ w₀) - (uVec u₀ σ ε' ⬝ᵥ w₀) :=
      dvd_sub hboth.1 hboth.2
    have hdiff_eq : (uVec u₀ σ ε ⬝ᵥ w₀) - (uVec u₀ σ ε' ⬝ᵥ w₀) =
        (if ε i₀ then (2 : ℤ) else -2) * u₀ (σ i₀) * w₀ i₀ := by
      simp only [dotProduct, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i₀]
      · simp only [uVec, ε', Function.update_self]
        cases ε i₀ <;> simp <;> ring
      · intro j _ hji
        simp only [uVec, ε', Function.update_of_ne hji]
        ring
      · intro hi; exact absurd (mem_univ i₀) hi
    rw [hdiff_eq] at hdiff_dvd
    have hnd_s : ¬ (p : ℤ) ∣ (if ε i₀ then (2 : ℤ) else -2) := by
      cases ε i₀ <;> simpa using hp_ndvd2
    rcases hp_primeZ.dvd_or_dvd hdiff_dvd with h12 | h3
    · rcases hp_primeZ.dvd_or_dvd h12 with h1 | h2
      · exact hnd_s h1
      · exact hσ h2
    · exact hwi₀ h3
  have hzero_of_nd : ∀ δ₀ : Fin d → Bool, ¬ (p : ℤ) ∣ (uVec u₀ σ δ₀ ⬝ᵥ w₀) →
      vecVal p ((houseOdd ((p : ℤ) ^ 2) (uVec u₀ σ δ₀))ᵀ *ᵥ w₀) = 0 := by
    intro δ₀ hnd_dot
    have hsim : IsOrthoSim (p ^ 2) (houseOdd ((p : ℤ) ^ 2) (uVec u₀ σ δ₀)) := by
      have hd_q : uVec u₀ σ δ₀ ⬝ᵥ uVec u₀ σ δ₀ = ((p ^ 2 : ℕ) : ℤ) := by
        rw [uVec_dot_self, hu₀]; push_cast; rfl
      exact_mod_cast houseOdd_ortho hd_q
    have hne : (houseOdd ((p : ℤ) ^ 2) (uVec u₀ σ δ₀))ᵀ *ᵥ w₀ ≠ 0 :=
      hsim.transpose_mulVec_ne_zero (pow_pos hp.pos 2) hw₀_ne
    by_contra hpos
    have h1 : 1 ≤ vecVal p ((houseOdd ((p : ℤ) ^ 2) (uVec u₀ σ δ₀))ᵀ *ᵥ w₀) := by omega
    have hd1 := (dvdVec_pow_iff hp hne).mpr h1 i₀
    rw [pow_one] at hd1
    have hval : ((houseOdd ((p : ℤ) ^ 2) (uVec u₀ σ δ₀))ᵀ *ᵥ w₀) i₀ =
        (p : ℤ) ^ 2 * w₀ i₀ - 2 * (uVec u₀ σ δ₀ ⬝ᵥ w₀) * uVec u₀ σ δ₀ i₀ := by
      rw [houseOdd_transpose]
      simp only [houseOdd, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecMulVec_mulVec_apply]
      ring
    rw [hval] at hd1
    have hdiv_p2 : (p : ℤ) ∣ (p : ℤ) ^ 2 * w₀ i₀ :=
      dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
    have hdiv_term : (p : ℤ) ∣ 2 * (uVec u₀ σ δ₀ ⬝ᵥ w₀) * uVec u₀ σ δ₀ i₀ := by
      have := dvd_sub hdiv_p2 hd1
      simpa using this
    have hnd_u : ¬ (p : ℤ) ∣ uVec u₀ σ δ₀ i₀ := by
      dsimp [uVec]; cases δ₀ i₀ <;> simpa using hσ
    rcases hp_primeZ.dvd_or_dvd hdiv_term with h12 | h3
    · rcases hp_primeZ.dvd_or_dvd h12 with h1' | h2'
      · exact hp_ndvd2 h1'
      · exact hnd_dot h2'
    · exact hnd_u h3
  rcases hdot_diff with h1 | h2
  · exact Or.inl (hzero_of_nd ε h1)
  · exact Or.inr (hzero_of_nd ε' h2)

private lemma odd_pos_cond {d p : ℕ} (hd : 5 ≤ d) (hp : p.Prime) (hp2 : p ≠ 2)
    (u₀ w₀ : Fin d → ℤ) (hu₀ : u₀ ⬝ᵥ u₀ = (p : ℤ) ^ 2) (hu₀_0 : u₀ ⟨0, by omega⟩ = 1)
    (hw₀_nd : ¬ DvdVec (p : ℤ) w₀) (hw₀_ne : w₀ ≠ 0)
    (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool)
    (h3 : 3 ≤ vecVal p ((houseOdd ((p : ℤ) ^ 2) (uVec u₀ σ ε))ᵀ *ᵥ w₀)) :
    ∃ lam : ℤ, ¬ (p : ℤ) ∣ lam ∧ ∀ k, (p : ℤ) ∣ w₀ k - 2 * lam * uVec u₀ σ ε k := by
  have hsim : IsOrthoSim (p ^ 2) (houseOdd ((p : ℤ) ^ 2) (uVec u₀ σ ε)) := by
    have hd_q : uVec u₀ σ ε ⬝ᵥ uVec u₀ σ ε = ((p ^ 2 : ℕ) : ℤ) := by
      rw [uVec_dot_self, hu₀]; push_cast; rfl
    exact_mod_cast houseOdd_ortho hd_q
  have hne : (houseOdd ((p : ℤ) ^ 2) (uVec u₀ σ ε))ᵀ *ᵥ w₀ ≠ 0 :=
    hsim.transpose_mulVec_ne_zero (pow_pos hp.pos 2) hw₀_ne
  have hd3 := (dvdVec_pow_iff hp hne).mpr h3
  have hval : ∀ k, ((houseOdd ((p : ℤ) ^ 2) (uVec u₀ σ ε))ᵀ *ᵥ w₀) k =
      (p : ℤ) ^ 2 * w₀ k - 2 * (uVec u₀ σ ε ⬝ᵥ w₀) * uVec u₀ σ ε k := fun k => by
    rw [houseOdd_transpose]
    simp only [houseOdd, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecMulVec_mulVec_apply]
    ring
  let k0 : Fin d := σ.symm ⟨0, by omega⟩
  have huk0 : uVec u₀ σ ε k0 = 1 ∨ uVec u₀ σ ε k0 = -1 := by
    simp only [uVec, k0, Equiv.apply_symm_apply, hu₀_0]
    cases ε k0 <;> simp
  have hd2_k0 : (p : ℤ) ^ 2 ∣ 2 * (uVec u₀ σ ε ⬝ᵥ w₀) * uVec u₀ σ ε k0 := by
    have h1 : (p : ℤ) ^ 2 ∣ ((houseOdd ((p : ℤ) ^ 2) (uVec u₀ σ ε))ᵀ *ᵥ w₀) k0 :=
      dvd_trans ⟨(p : ℤ), by ring⟩ (hd3 k0)
    rw [hval k0] at h1
    have := dvd_sub (dvd_mul_right ((p : ℤ) ^ 2) (w₀ k0)) h1
    simpa using this
  have hd2_2dot : (p : ℤ) ^ 2 ∣ 2 * (uVec u₀ σ ε ⬝ᵥ w₀) := by
    rcases huk0 with h1 | h1 <;> simpa [h1] using hd2_k0
  have hcop_p2_2 : IsCoprime ((p : ℤ) ^ 2) 2 := by
    have hcop_nat : Nat.Coprime (p ^ 2) 2 :=
      (hp.coprime_iff_not_dvd.mpr fun h => by
        have := Nat.le_of_dvd (by decide) h; have := hp.two_le; omega).pow_left 2
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr hcop_nat
  have hd2_dot : (p : ℤ) ^ 2 ∣ (uVec u₀ σ ε ⬝ᵥ w₀) := hcop_p2_2.dvd_of_dvd_mul_left hd2_2dot
  obtain ⟨lam, hlam⟩ := hd2_dot
  have hp2_ne : ((p : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (Int.natCast_ne_zero.mpr hp.ne_zero)
  have hcong : ∀ k, (p : ℤ) ∣ w₀ k - 2 * lam * uVec u₀ σ ε k := by
    intro k
    obtain ⟨t, ht⟩ := hd3 k
    rw [hval k, hlam] at ht
    refine ⟨t, ?_⟩
    have ht' : (p : ℤ) ^ 2 * (w₀ k - 2 * lam * uVec u₀ σ ε k) = (p : ℤ) ^ 2 * ((p : ℤ) * t) := by
      linarith [show (p : ℤ) ^ 3 = (p : ℤ) ^ 2 * (p : ℤ) by ring]
    exact mul_left_cancel₀ hp2_ne ht'
  have hlam_nd : ¬ (p : ℤ) ∣ lam := by
    intro hpl
    apply hw₀_nd
    intro k
    have h1 := hcong k
    have h2 : (p : ℤ) ∣ 2 * lam * uVec u₀ σ ε k :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpl 2) _
    have := dvd_add h1 h2
    simpa using this
  exact ⟨lam, hlam_nd, hcong⟩

private lemma odd_pos_ub {d p : ℕ} (hd : 5 ≤ d) (hp : p.Prime) (hp2 : p ≠ 2)
    (hp_ndvd2 : ¬ (p : ℤ) ∣ 2)
    (u₀ w₀ : Fin d → ℤ) (hu₀ : u₀ ⬝ᵥ u₀ = (p : ℤ) ^ 2) (hu₀_0 : u₀ ⟨0, by omega⟩ = 1)
    (hw₀_nd : ¬ DvdVec (p : ℤ) w₀) (hw₀_ne : w₀ ≠ 0)
    (S₀ S_x : Finset (Fin d))
    (hS₀_def : ∀ i, i ∈ S₀ ↔ ¬ (p : ℤ) ∣ u₀ i)
    (hSx_def : ∀ i, i ∈ S_x ↔ ¬ (p : ℤ) ∣ w₀ i)
    (hSx_ne : S_x.Nonempty) :
    ((univ : Finset (Equiv.Perm (Fin d) × (Fin d → Bool))).filter fun q =>
      3 ≤ vecVal p ((houseOdd ((p : ℤ) ^ 2) (uVec u₀ q.1 q.2))ᵀ *ᵥ w₀)).card *
      (2 ^ (S₀.card - 1) * d.choose S₀.card) ≤
      Fintype.card (Equiv.Perm (Fin d) × (Fin d → Bool)) := by
  have hp_primeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hmatch_of_3 : ∀ σ ε, 3 ≤ vecVal p ((houseOdd ((p : ℤ) ^ 2) (uVec u₀ σ ε))ᵀ *ᵥ w₀) →
      ∀ k, σ k ∈ S₀ ↔ k ∈ S_x := by
    intro σ ε h3 k
    obtain ⟨lam, hlam_nd, hcong⟩ := odd_pos_cond hd hp hp2 u₀ w₀ hu₀ hu₀_0 hw₀_nd hw₀_ne σ ε h3
    rw [hS₀_def, hSx_def]
    constructor
    · intro hnd_u hd_w
      have h1 := dvd_sub hd_w (hcong k)
      have heq : w₀ k - (w₀ k - 2 * lam * uVec u₀ σ ε k) = 2 * lam * uVec u₀ σ ε k := by ring
      have h2 : (p : ℤ) ∣ 2 * lam * uVec u₀ σ ε k := heq ▸ h1
      have hnd_uv : ¬ (p : ℤ) ∣ uVec u₀ σ ε k := by
        dsimp [uVec]; cases ε k <;> simpa using hnd_u
      rcases hp_primeZ.dvd_or_dvd h2 with h12 | h3'
      · rcases hp_primeZ.dvd_or_dvd h12 with h1' | h2'
        · exact hp_ndvd2 h1'
        · exact hlam_nd h2'
      · exact hnd_uv h3'
    · intro hnd_w hd_u
      have hd_uv : (p : ℤ) ∣ uVec u₀ σ ε k := by dsimp [uVec]; exact dvd_mul_of_dvd_right hd_u _
      have h1 := dvd_add (hcong k) (dvd_mul_of_dvd_right hd_uv (2 * lam))
      have heq : (w₀ k - 2 * lam * uVec u₀ σ ε k) + 2 * lam * uVec u₀ σ ε k = w₀ k := by ring
      exact hnd_w (heq ▸ h1)
  by_cases hcard_eq : S_x.card = S₀.card
  · have hrow_ub : ∀ σ : Equiv.Perm (Fin d),
        ((univ : Finset (Fin d → Bool)).filter fun ε =>
          3 ≤ vecVal p ((houseOdd ((p : ℤ) ^ 2) (uVec u₀ σ ε))ᵀ *ᵥ w₀)).card * 2 ^ (S₀.card - 1) ≤
          if (∀ k, σ k ∈ S₀ ↔ k ∈ S_x) then Fintype.card (Fin d → Bool) else 0 := by
      intro σ
      by_cases hmatch : ∀ k, σ k ∈ S₀ ↔ k ∈ S_x
      · rw [if_pos hmatch, ← hcard_eq]
        refine sign_flip_upper S_x hSx_ne _ fun k₀ hk₀ ε₁ ε₂ hQ₁ hQ₂ heq_k₀ k hk => ?_
        obtain ⟨lam₁, hlam₁_nd, hc₁⟩ := odd_pos_cond hd hp hp2 u₀ w₀ hu₀ hu₀_0 hw₀_nd hw₀_ne σ ε₁ hQ₁
        obtain ⟨lam₂, -, hc₂⟩ := odd_pos_cond hd hp hp2 u₀ w₀ hu₀ hu₀_0 hw₀_nd hw₀_ne σ ε₂ hQ₂
        have hsub_k₀ : (p : ℤ) ∣ 2 * (lam₁ - lam₂) * uVec u₀ σ ε₁ k₀ := by
          have h1 := hc₁ k₀
          have h2 := hc₂ k₀
          have hu_eq : uVec u₀ σ ε₁ k₀ = uVec u₀ σ ε₂ k₀ := by simp [uVec, heq_k₀]
          rw [← hu_eq] at h2
          have hsub := dvd_sub h2 h1
          have heq : (w₀ k₀ - 2 * lam₂ * uVec u₀ σ ε₁ k₀) - (w₀ k₀ - 2 * lam₁ * uVec u₀ σ ε₁ k₀) =
              2 * (lam₁ - lam₂) * uVec u₀ σ ε₁ k₀ := by ring
          exact heq ▸ hsub
        have hu_k₀_nd : ¬ (p : ℤ) ∣ uVec u₀ σ ε₁ k₀ := by
          have hσk₀ : ¬ (p : ℤ) ∣ u₀ (σ k₀) := (hS₀_def _).mp ((hmatch k₀).mpr hk₀)
          dsimp [uVec]; cases ε₁ k₀ <;> simpa using hσk₀
        have hlam_eq : (p : ℤ) ∣ lam₁ - lam₂ := by
          rcases hp_primeZ.dvd_or_dvd hsub_k₀ with h12 | h3
          · rcases hp_primeZ.dvd_or_dvd h12 with h1 | h2
            · exact absurd h1 hp_ndvd2
            · exact h2
          · exact absurd h3 hu_k₀_nd
        have hsub_k : (p : ℤ) ∣ 2 * lam₁ * (uVec u₀ σ ε₁ k - uVec u₀ σ ε₂ k) := by
          have h1 := hc₁ k
          have h2 := hc₂ k
          have h3 : (p : ℤ) ∣ 2 * (lam₁ - lam₂) * uVec u₀ σ ε₂ k :=
            dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hlam_eq 2) _
          have h4 := dvd_sub (dvd_sub h2 h1) h3
          have heq : ((w₀ k - 2 * lam₂ * uVec u₀ σ ε₂ k) - (w₀ k - 2 * lam₁ * uVec u₀ σ ε₁ k)) -
              2 * (lam₁ - lam₂) * uVec u₀ σ ε₂ k =
              2 * lam₁ * (uVec u₀ σ ε₁ k - uVec u₀ σ ε₂ k) := by ring
          exact heq ▸ h4
        have hu_diff : (p : ℤ) ∣ uVec u₀ σ ε₁ k - uVec u₀ σ ε₂ k := by
          rcases hp_primeZ.dvd_or_dvd hsub_k with h12 | h3
          · rcases hp_primeZ.dvd_or_dvd h12 with h1 | h2
            · exact absurd h1 hp_ndvd2
            · exact absurd h2 hlam₁_nd
          · exact h3
        by_contra hne_ε
        have hnd_uk : ¬ (p : ℤ) ∣ u₀ (σ k) := (hS₀_def _).mp ((hmatch k).mpr hk)
        have hdiff_val : uVec u₀ σ ε₁ k - uVec u₀ σ ε₂ k = 2 * u₀ (σ k) ∨
            uVec u₀ σ ε₁ k - uVec u₀ σ ε₂ k = -(2 * u₀ (σ k)) := by
          dsimp [uVec]
          cases h1 : ε₁ k <;> cases h2 : ε₂ k
          · exact absurd (h1.trans h2.symm) hne_ε
          · right; simp; ring
          · left; simp; ring
          · exact absurd (h1.trans h2.symm) hne_ε
        have h2u : (p : ℤ) ∣ 2 * u₀ (σ k) := by
          rcases hdiff_val with he | he
          · rwa [he] at hu_diff
          · rw [he, dvd_neg] at hu_diff; exact hu_diff
        rcases hp_primeZ.dvd_or_dvd h2u with h1 | h2
        · exact hp_ndvd2 h1
        · exact hnd_uk h2
      · rw [if_neg hmatch]
        have hempty : ((univ : Finset (Fin d → Bool)).filter fun ε =>
            3 ≤ vecVal p ((houseOdd ((p : ℤ) ^ 2) (uVec u₀ σ ε))ᵀ *ᵥ w₀)) = ∅ := by
          ext ε
          simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          intro h3
          exact hmatch (hmatch_of_3 σ ε h3)
        rw [hempty, card_empty, zero_mul]
    have hPos_sum :
        ((univ : Finset (Equiv.Perm (Fin d) × (Fin d → Bool))).filter fun q =>
          3 ≤ vecVal p ((houseOdd ((p : ℤ) ^ 2) (uVec u₀ q.1 q.2))ᵀ *ᵥ w₀)).card =
        ∑ σ : Equiv.Perm (Fin d),
          ((univ : Finset (Fin d → Bool)).filter fun ε =>
            3 ≤ vecVal p ((houseOdd ((p : ℤ) ^ 2) (uVec u₀ σ ε))ᵀ *ᵥ w₀)).card := by
      simp only [Finset.card_filter, Fintype.sum_prod_type]
    have htot_ub :
        ((univ : Finset (Equiv.Perm (Fin d) × (Fin d → Bool))).filter fun q =>
          3 ≤ vecVal p ((houseOdd ((p : ℤ) ^ 2) (uVec u₀ q.1 q.2))ᵀ *ᵥ w₀)).card * 2 ^ (S₀.card - 1) ≤
        ((univ : Finset (Equiv.Perm (Fin d))).filter fun σ => ∀ k, σ k ∈ S₀ ↔ k ∈ S_x).card *
          Fintype.card (Fin d → Bool) := by
      rw [hPos_sum, Finset.sum_mul]
      calc
        (∑ σ : Equiv.Perm (Fin d),
            ((univ : Finset (Fin d → Bool)).filter fun ε =>
              3 ≤ vecVal p ((houseOdd ((p : ℤ) ^ 2) (uVec u₀ σ ε))ᵀ *ᵥ w₀)).card * 2 ^ (S₀.card - 1))
            ≤ ∑ σ : Equiv.Perm (Fin d),
                if (∀ k, σ k ∈ S₀ ↔ k ∈ S_x) then Fintype.card (Fin d → Bool) else 0 :=
          Finset.sum_le_sum fun σ _ => hrow_ub σ
        _ = ((univ : Finset (Equiv.Perm (Fin d))).filter fun σ => ∀ k, σ k ∈ S₀ ↔ k ∈ S_x).card *
              Fintype.card (Fin d → Bool) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    have hperm := perm_support_match_card S₀ S_x hcard_eq
    rw [Fintype.card_prod]
    calc
      ((univ : Finset (Equiv.Perm (Fin d) × (Fin d → Bool))).filter fun q =>
          3 ≤ vecVal p ((houseOdd ((p : ℤ) ^ 2) (uVec u₀ q.1 q.2))ᵀ *ᵥ w₀)).card *
          (2 ^ (S₀.card - 1) * d.choose S₀.card)
          = (((univ : Finset (Equiv.Perm (Fin d) × (Fin d → Bool))).filter fun q =>
              3 ≤ vecVal p ((houseOdd ((p : ℤ) ^ 2) (uVec u₀ q.1 q.2))ᵀ *ᵥ w₀)).card *
              2 ^ (S₀.card - 1)) * d.choose S₀.card := by ring
      _ ≤ (((univ : Finset (Equiv.Perm (Fin d))).filter fun σ => ∀ k, σ k ∈ S₀ ↔ k ∈ S_x).card *
            Fintype.card (Fin d → Bool)) * d.choose S₀.card := Nat.mul_le_mul_right _ htot_ub
      _ = (((univ : Finset (Equiv.Perm (Fin d))).filter fun σ => ∀ k, σ k ∈ S₀ ↔ k ∈ S_x).card *
            d.choose S₀.card) * Fintype.card (Fin d → Bool) := by ring
      _ = Fintype.card (Equiv.Perm (Fin d)) * Fintype.card (Fin d → Bool) := by rw [hperm]
  · have hempty :
        ((univ : Finset (Equiv.Perm (Fin d) × (Fin d → Bool))).filter fun q =>
          3 ≤ vecVal p ((houseOdd ((p : ℤ) ^ 2) (uVec u₀ q.1 q.2))ᵀ *ᵥ w₀)) = ∅ := by
      ext ⟨σ, ε⟩
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro h3
      apply hcard_eq
      have hmatch := hmatch_of_3 σ ε h3
      have hS_eq : S_x = S₀.map σ.symm.toEmbedding := by ext k; simp [← hmatch k]
      rw [hS_eq, Finset.card_map]
    rw [hempty, card_empty, zero_mul]
    exact Nat.zero_le _

private lemma one_step_family_odd {d p : ℕ} (hd : 5 ≤ d) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ (M : ℕ) (A : Fin M → Matrix (Fin d) (Fin d) ℤ), 0 < M ∧
      (∀ i, IsOrthoSim (p ^ 2) (A i)) ∧
      ∀ w : Fin d → ℤ, w ≠ 0 →
        (∀ i, (-2 : ℤ) ≤ (vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - 2 ∧
              (vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - 2 ≤ 2) ∧
        (∑ i : Fin M, (((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - 2 : ℤ) : ℝ)) ≤
          -(1 / (d : ℝ)) * (M : ℝ) := by
  obtain ⟨a, b, c, e, h4⟩ := Nat.sum_four_squares (p ^ 2 - 1)
  let u₀ : Fin d → ℤ := fun i =>
    if i.val = 0 then 1
    else if i.val = 1 then (a : ℤ)
    else if i.val = 2 then (b : ℤ)
    else if i.val = 3 then (c : ℤ)
    else if i.val = 4 then (e : ℤ)
    else 0
  have hu₀_0 : u₀ ⟨0, by omega⟩ = 1 := by simp [u₀]
  have hu₀_dot : u₀ ⬝ᵥ u₀ = (p : ℤ) ^ 2 := by
    let F5 : Finset (Fin d) :=
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩}
    have hsub : ∑ i : Fin d, u₀ i * u₀ i = ∑ i ∈ F5, u₀ i * u₀ i := by
      symm
      refine Finset.sum_subset (subset_univ F5) fun i _ hi => ?_
      have hi5 : 5 ≤ i.val := by
        by_contra hlt
        push Not at hlt
        apply hi
        rcases i with ⟨v, hv⟩
        interval_cases v <;> simp [F5]
      have hz : u₀ i = 0 := by dsimp [u₀]; split_ifs <;> omega
      simp [hz]
    change ∑ i : Fin d, u₀ i * u₀ i = (p : ℤ) ^ 2
    rw [hsub]
    have hsum5 : ∑ i ∈ F5, u₀ i * u₀ i = 1 + (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (e : ℤ) ^ 2 := by
      simp only [F5, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
        Finset.mem_singleton, Fin.mk.injEq, Nat.reduceEqDiff, or_self, not_false_eq_true, u₀]
      norm_num
      ring
    rw [hsum5]
    have hp1 : 1 ≤ p ^ 2 := by have := hp.two_le; nlinarith
    have h4Z : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (e : ℤ) ^ 2 = (p : ℤ) ^ 2 - 1 := by
      have h4' : a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 + 1 = p ^ 2 := by omega
      have h4'' : ((a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 + 1 : ℕ) : ℤ) = ((p ^ 2 : ℕ) : ℤ) := by
        exact_mod_cast h4'
      push_cast at h4''
      linarith
    linarith
  let S₀ : Finset (Fin d) := univ.filter fun i : Fin d => ¬ (p : ℤ) ∣ u₀ i
  have hS₀_le : S₀.card ≤ 5 := by
    let F5 : Finset (Fin d) :=
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩}
    have hsub : S₀ ⊆ F5 := by
      intro i hi
      have hnd := (mem_filter.mp hi).2
      have hi5 : i.val < 5 := by
        by_contra hge
        have hz : u₀ i = 0 := by dsimp [u₀]; split_ifs <;> omega
        exact hnd (hz ▸ dvd_zero _)
      rcases i with ⟨v, hv⟩
      interval_cases v <;> simp [F5]
    have hF5 : F5.card ≤ 5 := by
      refine (Finset.card_insert_le _ _).trans ?_
      have := Finset.card_insert_le (⟨1, by omega⟩ : Fin d) {⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩}
      have := Finset.card_insert_le (⟨2, by omega⟩ : Fin d) {⟨3, by omega⟩, ⟨4, by omega⟩}
      have := Finset.card_insert_le (⟨3, by omega⟩ : Fin d) {⟨4, by omega⟩}
      simp only [card_singleton] at *
      omega
    exact (Finset.card_le_card hsub).trans hF5
  have h0_mem : (⟨0, by omega⟩ : Fin d) ∈ S₀ := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [u₀, ↓reduceIte]
    intro hd1
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hd1)
  have hS₀_ge : 2 ≤ S₀.card := by
    by_contra hlt
    have hle1 : S₀.card ≤ 1 := by omega
    have hS₀_eq : S₀ = {⟨0, by omega⟩} := by
      have hsub : ({⟨0, by omega⟩} : Finset (Fin d)) ⊆ S₀ := Finset.singleton_subset_iff.mpr h0_mem
      exact (Finset.eq_of_subset_of_card_le hsub (by simp; omega)).symm
    have hdiv_other : ∀ i : Fin d, i ≠ ⟨0, by omega⟩ → (p : ℤ) ∣ u₀ i := by
      intro i hi
      by_contra hnd
      have him : i ∈ S₀ := mem_filter.mpr ⟨mem_univ i, hnd⟩
      rw [hS₀_eq, mem_singleton] at him
      exact hi him
    have hsum_dvd : (p : ℤ) ∣ ∑ i ∈ univ.erase ⟨0, by omega⟩, u₀ i * u₀ i :=
      Finset.dvd_sum fun i hi => dvd_mul_of_dvd_left (hdiv_other i (mem_erase.mp hi).1) _
    have hsplit : (p : ℤ) ^ 2 = 1 + ∑ i ∈ univ.erase ⟨0, by omega⟩, u₀ i * u₀ i := by
      rw [← hu₀_dot]
      change ∑ i : Fin d, u₀ i * u₀ i = _
      rw [← Finset.add_sum_erase univ (fun i => u₀ i * u₀ i) (mem_univ ⟨0, by omega⟩)]
      simp [u₀]
    have hp_dvd_p2 : (p : ℤ) ∣ (p : ℤ) ^ 2 := dvd_pow_self _ (by decide)
    have hp_dvd_1 : (p : ℤ) ∣ 1 := by
      have := dvd_sub hp_dvd_p2 hsum_dvd
      rwa [hsplit, add_sub_cancel_right] at this
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hp_dvd_1)
  let ι := Equiv.Perm (Fin d) × (Fin d → Bool)
  let M := Fintype.card ι
  have hM : 0 < M := Fintype.card_pos
  let eqv : ι ≃ Fin M := Fintype.equivFin ι
  let A_ι : ι → Matrix (Fin d) (Fin d) ℤ := fun q => houseOdd ((p : ℤ) ^ 2) (uVec u₀ q.1 q.2)
  let A : Fin M → Matrix (Fin d) (Fin d) ℤ := fun i => A_ι (eqv.symm i)
  have hA_sim : ∀ q : ι, IsOrthoSim (p ^ 2) (A_ι q) := fun q => by
    have hd_q : uVec u₀ q.1 q.2 ⬝ᵥ uVec u₀ q.1 q.2 = ((p ^ 2 : ℕ) : ℤ) := by
      rw [uVec_dot_self, hu₀_dot]; push_cast; rfl
    exact_mod_cast houseOdd_ortho hd_q
  refine ⟨M, A, hM, fun i => hA_sim (eqv.symm i), fun w hw => ?_⟩
  obtain ⟨w₀, hw_eq, hw₀_nd, hw₀_ne⟩ := vecVal_primitive hp hw
  have hshift : ∀ q : ι,
      (vecVal p ((A_ι q)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - 2 =
        (vecVal p ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 2 := by
    intro q
    have hmul : (A_ι q)ᵀ *ᵥ w = ((p : ℤ) ^ vecVal p w) • ((A_ι q)ᵀ *ᵥ w₀) := by
      calc
        (A_ι q)ᵀ *ᵥ w = (A_ι q)ᵀ *ᵥ (((p : ℤ) ^ vecVal p w) • w₀) := congrArg ((A_ι q)ᵀ *ᵥ ·) hw_eq
        _ = ((p : ℤ) ^ vecVal p w) • ((A_ι q)ᵀ *ᵥ w₀) := Matrix.mulVec_smul _ _ _
    have hne : (A_ι q)ᵀ *ᵥ w₀ ≠ 0 := (hA_sim q).transpose_mulVec_ne_zero (pow_pos hp.pos 2) hw₀_ne
    rw [hmul, vecVal_smul_pow hp hne]
    push_cast; ring
  have hbounds : ∀ q : ι,
      (-2 : ℤ) ≤ (vecVal p ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 2 ∧
      (vecVal p ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 2 ≤ 2 := by
    intro q
    have hle := vecVal_ortho_le hp (hA_sim q) hw₀_nd
    omega
  refine ⟨fun i => by rw [hshift (eqv.symm i)]; exact hbounds (eqv.symm i), ?_⟩
  have hsum_eq :
      (∑ i : Fin M, (((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - 2 : ℤ) : ℝ)) =
      ∑ q : ι, (((vecVal p ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 2 : ℤ) : ℝ) := by
    symm
    refine Fintype.sum_equiv eqv _ _ fun q => ?_
    simp only [A, Equiv.symm_apply_apply]
    rw [hshift q]
  rw [hsum_eq]
  have hp_ndvd2 : ¬ (p : ℤ) ∣ 2 := by
    intro h2
    have : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
    have hle := Nat.le_of_dvd (by decide) this
    have := hp.two_le
    omega
  let S_x : Finset (Fin d) := univ.filter fun i : Fin d => ¬ (p : ℤ) ∣ w₀ i
  have hSx_ne : S_x.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hw₀_nd
    intro i
    by_contra hi
    have : i ∈ S_x := mem_filter.mpr ⟨mem_univ i, hi⟩
    rw [h] at this
    exact notMem_empty i this
  obtain ⟨i₀, hi₀⟩ := hSx_ne
  have hwi₀ : ¬ (p : ℤ) ∣ w₀ i₀ := (mem_filter.mp hi₀).2
  let NegSet : Finset ι := univ.filter fun q : ι => vecVal p ((A_ι q)ᵀ *ᵥ w₀) = 0
  have hNeg_lb : S₀.card * M ≤ 2 * d * NegSet.card := by
    have hNeg_sum : NegSet.card =
        ∑ σ : Equiv.Perm (Fin d),
          ((univ : Finset (Fin d → Bool)).filter fun ε => vecVal p ((A_ι (σ, ε))ᵀ *ᵥ w₀) = 0).card := by
      simp only [NegSet, Finset.card_filter]
      exact Fintype.sum_prod_type _
    have hM_eq : M = Fintype.card (Equiv.Perm (Fin d)) * Fintype.card (Fin d → Bool) :=
      Fintype.card_prod _ _
    have hsum_ge : ((univ : Finset (Equiv.Perm (Fin d))).filter fun σ => σ i₀ ∈ S₀).card *
        Fintype.card (Fin d → Bool) ≤ 2 * NegSet.card := by
      rw [hNeg_sum, Finset.mul_sum]
      calc
        ((univ : Finset (Equiv.Perm (Fin d))).filter fun σ => σ i₀ ∈ S₀).card *
            Fintype.card (Fin d → Bool)
            = ∑ _σ ∈ (univ : Finset (Equiv.Perm (Fin d))).filter (fun σ => σ i₀ ∈ S₀),
                Fintype.card (Fin d → Bool) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ σ ∈ (univ : Finset (Equiv.Perm (Fin d))).filter (fun σ => σ i₀ ∈ S₀),
              2 * ((univ : Finset (Fin d → Bool)).filter fun ε =>
                vecVal p ((A_ι (σ, ε))ᵀ *ᵥ w₀) = 0).card :=
          Finset.sum_le_sum fun σ hσ =>
            odd_neg_row hp hp_ndvd2 u₀ w₀ hu₀_dot hw₀_ne i₀ hwi₀ σ (mem_filter.mp (mem_filter.mp hσ).2).2
        _ ≤ ∑ σ : Equiv.Perm (Fin d),
              2 * ((univ : Finset (Fin d → Bool)).filter fun ε =>
                vecVal p ((A_ι (σ, ε))ᵀ *ᵥ w₀) = 0).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hperm := perm_hit_card S₀ i₀
    rw [hM_eq]
    nlinarith
  let PosSet : Finset ι := univ.filter fun q : ι => 3 ≤ vecVal p ((A_ι q)ᵀ *ᵥ w₀)
  have hPos_ub : PosSet.card * (2 ^ (S₀.card - 1) * d.choose S₀.card) ≤ M :=
    odd_pos_ub hd hp hp2 hp_ndvd2 u₀ w₀ hu₀_dot hu₀_0 hw₀_nd hw₀_ne S₀ S_x
      (fun i => by simp [S₀]) (fun i => by simp [S_x]) ⟨i₀, hi₀⟩
  have hpt : ∀ q : ι,
      (((vecVal p ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 2 : ℤ) : ℝ) ≤
        (if q ∈ NegSet then (-2 : ℝ) else 0) + (if q ∈ PosSet then (2 : ℝ) else 0) := by
    intro q
    have hb := hbounds q
    by_cases h0 : vecVal p ((A_ι q)ᵀ *ᵥ w₀) = 0
    · have hm1 : q ∈ NegSet := mem_filter.mpr ⟨mem_univ q, h0⟩
      have hm2 : q ∉ PosSet := fun hc => by have := (mem_filter.mp hc).2; omega
      rw [if_pos hm1, if_neg hm2, h0]; norm_num
    · by_cases h3 : 3 ≤ vecVal p ((A_ι q)ᵀ *ᵥ w₀)
      · have hm1 : q ∉ NegSet := fun hc => h0 (mem_filter.mp hc).2
        have hm2 : q ∈ PosSet := mem_filter.mpr ⟨mem_univ q, h3⟩
        rw [if_neg hm1, if_pos hm2]
        have : ((vecVal p ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 2 : ℤ) ≤ 2 := hb.2
        have : (((vecVal p ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 2 : ℤ) : ℝ) ≤ 2 := by exact_mod_cast this
        linarith
      · have hm1 : q ∉ NegSet := fun hc => h0 (mem_filter.mp hc).2
        have hm2 : q ∉ PosSet := fun hc => h3 (mem_filter.mp hc).2
        rw [if_neg hm1, if_neg hm2]
        have : ((vecVal p ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 2 : ℤ) ≤ 0 := by omega
        have : (((vecVal p ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 2 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast this
        linarith
  have hsum_ub :
      (∑ q : ι, (((vecVal p ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 2 : ℤ) : ℝ)) ≤
        -2 * (NegSet.card : ℝ) + 2 * (PosSet.card : ℝ) := by
    calc
      (∑ q : ι, (((vecVal p ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 2 : ℤ) : ℝ))
          ≤ ∑ q : ι, ((if q ∈ NegSet then (-2 : ℝ) else 0) + (if q ∈ PosSet then (2 : ℝ) else 0)) :=
        Finset.sum_le_sum fun q _ => hpt q
      _ = -2 * (NegSet.card : ℝ) + 2 * (PosSet.card : ℝ) := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        ring
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hNeg_R : (S₀.card : ℝ) * (M : ℝ) / (d : ℝ) ≤ 2 * (NegSet.card : ℝ) := by
    rw [div_le_iff₀ hd_pos]
    have h : ((S₀.card * M : ℕ) : ℝ) ≤ ((2 * d * NegSet.card : ℕ) : ℝ) := by exact_mod_cast hNeg_lb
    push_cast at h; linarith
  have hcomb : d ≤ (S₀.card - 1) * 2 ^ (S₀.card - 2) * d.choose S₀.card :=
    choose_ge_self hd hS₀_ge hS₀_le
  have hPos_R : 2 * (PosSet.card : ℝ) ≤ ((S₀.card : ℝ) - 1) * (M : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    have hpow : 2 ^ (S₀.card - 1) = 2 * 2 ^ (S₀.card - 2) := by
      rw [← pow_succ']
      congr 1; omega
    have h1 : (PosSet.card : ℝ) * (2 * ((2 ^ (S₀.card - 2) : ℕ) : ℝ) * (d.choose S₀.card : ℝ)) ≤ (M : ℝ) := by
      have h : ((PosSet.card * (2 ^ (S₀.card - 1) * d.choose S₀.card) : ℕ) : ℝ) ≤ (M : ℝ) :=
        Nat.cast_le.mpr hPos_ub
      rw [hpow] at h
      push_cast at h ⊢
      linarith
    have h2 : (d : ℝ) ≤ ((S₀.card - 1 : ℕ) : ℝ) * ((2 ^ (S₀.card - 2) : ℕ) : ℝ) *
        (d.choose S₀.card : ℝ) := by exact_mod_cast hcomb
    have hS1 : ((S₀.card - 1 : ℕ) : ℝ) = (S₀.card : ℝ) - 1 := by
      have : 1 ≤ S₀.card := by omega
      simpa using Nat.cast_sub (R := ℝ) this
    rw [hS1] at h2
    have hpos_nn : (0 : ℝ) ≤ 2 * (PosSet.card : ℝ) :=
      mul_nonneg (by norm_num) (Nat.cast_nonneg _)
    have hch_pos : (0 : ℝ) < ((2 ^ (S₀.card - 2) : ℕ) : ℝ) * (d.choose S₀.card : ℝ) := by
      have hcpos : 0 < d.choose S₀.card := Nat.choose_pos (by omega)
      positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 hpos_nn]
  have hfinal : -2 * (NegSet.card : ℝ) + 2 * (PosSet.card : ℝ) ≤ -(1 / (d : ℝ)) * (M : ℝ) := by
    have : -((S₀.card : ℝ) * (M : ℝ) / (d : ℝ)) + ((S₀.card : ℝ) - 1) * (M : ℝ) / (d : ℝ) =
        -(1 / (d : ℝ)) * (M : ℝ) := by ring
    linarith
  exact hsum_ub.trans hfinal

-- Factored helpers for p = 2
private lemma two_neg_row {d : ℕ} (u₀ w₀ : Fin d → ℤ) (hu₀ : u₀ ⬝ᵥ u₀ = 32) (hw₀_ne : w₀ ≠ 0)
    (i₀ : Fin d) (hwi₀ : ¬ (2 : ℤ) ∣ w₀ i₀)
    (σ : Equiv.Perm (Fin d)) (hσ : ¬ (2 : ℤ) ∣ u₀ (σ i₀)) :
    Fintype.card (Fin d → Bool) ≤
      2 * ((univ : Finset (Fin d → Bool)).filter fun ε =>
        vecVal 2 ((houseTwo (uVec u₀ σ ε))ᵀ *ᵥ w₀) ≤ 1).card := by
  have hp : Nat.Prime 2 := Nat.prime_two
  apply sign_flip_lower _ i₀
  intro ε
  let ε' := Function.update ε i₀ (!ε i₀)
  have hdot_diff : ¬ (4 : ℤ) ∣ (uVec u₀ σ ε ⬝ᵥ w₀) ∨ ¬ (4 : ℤ) ∣ (uVec u₀ σ ε' ⬝ᵥ w₀) := by
    by_contra hboth
    push Not at hboth
    have hdiff_dvd : (4 : ℤ) ∣ (uVec u₀ σ ε ⬝ᵥ w₀) - (uVec u₀ σ ε' ⬝ᵥ w₀) :=
      dvd_sub hboth.1 hboth.2
    have hdiff_eq : (uVec u₀ σ ε ⬝ᵥ w₀) - (uVec u₀ σ ε' ⬝ᵥ w₀) =
        (if ε i₀ then (2 : ℤ) else -2) * u₀ (σ i₀) * w₀ i₀ := by
      simp only [dotProduct, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i₀]
      · simp only [uVec, ε', Function.update_self]
        cases ε i₀ <;> simp <;> ring
      · intro j _ hji
        simp only [uVec, ε', Function.update_of_ne hji]
        ring
      · intro hi; exact absurd (mem_univ i₀) hi
    rw [hdiff_eq] at hdiff_dvd
    have hodd_prod : ¬ (2 : ℤ) ∣ u₀ (σ i₀) * w₀ i₀ := by
      intro h2
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h2 with h1 | h2'
      · exact hσ h1
      · exact hwi₀ h2'
    apply hodd_prod
    obtain ⟨t, ht⟩ := hdiff_dvd
    cases hε : ε i₀ <;> rw [hε] at ht
    · simp only [Bool.false_eq_true, ↓reduceIte] at ht
      exact ⟨-t, by linarith⟩
    · simp only [↓reduceIte] at ht
      exact ⟨t, by linarith⟩
  have hle1_of_nd : ∀ δ₀ : Fin d → Bool, ¬ (4 : ℤ) ∣ (uVec u₀ σ δ₀ ⬝ᵥ w₀) →
      vecVal 2 ((houseTwo (uVec u₀ σ δ₀))ᵀ *ᵥ w₀) ≤ 1 := by
    intro δ₀ hnd_dot
    have hsim : IsOrthoSim 16 (houseTwo (uVec u₀ σ δ₀)) :=
      houseTwo_ortho (by rw [uVec_dot_self, hu₀])
    have hne : (houseTwo (uVec u₀ σ δ₀))ᵀ *ᵥ w₀ ≠ 0 :=
      hsim.transpose_mulVec_ne_zero (by decide) hw₀_ne
    by_contra hgt
    have h2 : 2 ≤ vecVal 2 ((houseTwo (uVec u₀ σ δ₀))ᵀ *ᵥ w₀) := by omega
    have hd4 := (dvdVec_pow_iff hp hne).mpr h2 i₀
    have hval : ((houseTwo (uVec u₀ σ δ₀))ᵀ *ᵥ w₀) i₀ =
        16 * w₀ i₀ - (uVec u₀ σ δ₀ ⬝ᵥ w₀) * uVec u₀ σ δ₀ i₀ := by
      rw [houseTwo_transpose]
      simp only [houseTwo, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecMulVec_mulVec_apply]
    rw [hval] at hd4
    have hdiv_16 : (4 : ℤ) ∣ 16 * w₀ i₀ := ⟨4 * w₀ i₀, by ring⟩
    have hdiv_prod : (4 : ℤ) ∣ (uVec u₀ σ δ₀ ⬝ᵥ w₀) * uVec u₀ σ δ₀ i₀ := by
      have := dvd_sub hdiv_16 (by norm_num at hd4; exact hd4)
      simpa using this
    have hnd_u : ¬ (2 : ℤ) ∣ uVec u₀ σ δ₀ i₀ := by
      dsimp [uVec]; cases δ₀ i₀ <;> simpa using hσ
    have hcop4 : IsCoprime (4 : ℤ) (uVec u₀ σ δ₀ i₀) := by
      have h2c : IsCoprime (2 : ℤ) (uVec u₀ σ δ₀ i₀) :=
        (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hnd_u
      have h4c : IsCoprime ((2 : ℤ) ^ 2) (uVec u₀ σ δ₀ i₀) := h2c.pow_left
      simpa [show (2 : ℤ) ^ 2 = 4 by norm_num] using h4c
    exact hnd_dot (hcop4.dvd_of_dvd_mul_right hdiv_prod)
  rcases hdot_diff with h1 | h2
  · exact Or.inl (hle1_of_nd ε h1)
  · exact Or.inr (hle1_of_nd ε' h2)

private lemma two_pos_cond {d : ℕ} (hd : 5 ≤ d)
    (u₀ w₀ : Fin d → ℤ) (hu₀ : u₀ ⬝ᵥ u₀ = 32) (hu₀_2 : u₀ ⟨2, by omega⟩ = 1)
    (hw₀_nd : ¬ DvdVec (2 : ℤ) w₀) (hw₀_ne : w₀ ≠ 0)
    (m_exp : ℕ) (hm_exp : 1 ≤ m_exp) (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool)
    (hv : 4 + m_exp ≤ vecVal 2 ((houseTwo (uVec u₀ σ ε))ᵀ *ᵥ w₀)) :
    ∃ lam : ℤ, ¬ (2 : ℤ) ∣ lam ∧ ∀ k, (2 : ℤ) ^ m_exp ∣ w₀ k - lam * uVec u₀ σ ε k := by
  have hp : Nat.Prime 2 := Nat.prime_two
  have hsim : IsOrthoSim 16 (houseTwo (uVec u₀ σ ε)) :=
    houseTwo_ortho (by rw [uVec_dot_self, hu₀])
  have hne : (houseTwo (uVec u₀ σ ε))ᵀ *ᵥ w₀ ≠ 0 :=
    hsim.transpose_mulVec_ne_zero (by decide) hw₀_ne
  have hdm := (dvdVec_pow_iff hp hne).mpr hv
  have hval : ∀ k, ((houseTwo (uVec u₀ σ ε))ᵀ *ᵥ w₀) k =
      16 * w₀ k - (uVec u₀ σ ε ⬝ᵥ w₀) * uVec u₀ σ ε k := fun k => by
    rw [houseTwo_transpose]
    simp only [houseTwo, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecMulVec_mulVec_apply]
  let k2 : Fin d := σ.symm ⟨2, by omega⟩
  have huk2 : uVec u₀ σ ε k2 = 1 ∨ uVec u₀ σ ε k2 = -1 := by
    simp only [uVec, k2, Equiv.apply_symm_apply, hu₀_2]
    cases ε k2 <;> simp
  have hd16_dot : (16 : ℤ) ∣ (uVec u₀ σ ε ⬝ᵥ w₀) := by
    have h1 : (16 : ℤ) ∣ ((houseTwo (uVec u₀ σ ε))ᵀ *ᵥ w₀) k2 :=
      dvd_trans (show (16 : ℤ) ∣ (2 : ℤ) ^ (4 + m_exp) by
        rw [pow_add]; exact ⟨(2 : ℤ) ^ m_exp, by norm_num⟩) (hdm k2)
    rw [hval k2] at h1
    have h2 := dvd_sub (dvd_mul_right (16 : ℤ) (w₀ k2)) h1
    have h3 : (16 : ℤ) ∣ (uVec u₀ σ ε ⬝ᵥ w₀) * uVec u₀ σ ε k2 := by simpa using h2
    rcases huk2 with hu | hu <;> simpa [hu] using h3
  obtain ⟨lam, hlam⟩ := hd16_dot
  have hcong : ∀ k, (2 : ℤ) ^ m_exp ∣ w₀ k - lam * uVec u₀ σ ε k := by
    intro k
    obtain ⟨t, ht⟩ := hdm k
    rw [hval k, hlam] at ht
    refine ⟨t, ?_⟩
    have ht' : (16 : ℤ) * (w₀ k - lam * uVec u₀ σ ε k) = (16 : ℤ) * ((2 : ℤ) ^ m_exp * t) := by
      have hp4 : ((2 : ℕ) : ℤ) ^ (4 + m_exp) = 16 * (2 : ℤ) ^ m_exp := by
        push_cast; rw [pow_add]; norm_num
      rw [hp4] at ht
      linarith
    exact mul_left_cancel₀ (by norm_num : (16 : ℤ) ≠ 0) ht'
  have hlam_nd : ¬ (2 : ℤ) ∣ lam := by
    intro h2l
    apply hw₀_nd
    intro k
    have h1 : (2 : ℤ) ∣ w₀ k - lam * uVec u₀ σ ε k :=
      dvd_trans (dvd_pow_self _ (by omega)) (hcong k)
    have h2 : (2 : ℤ) ∣ lam * uVec u₀ σ ε k := dvd_mul_of_dvd_left h2l _
    have := dvd_add h1 h2
    simpa using this
  exact ⟨lam, hlam_nd, hcong⟩

private lemma two_pos_ubs {d : ℕ} (hd : 5 ≤ d)
    (u₀ w₀ : Fin d → ℤ) (hu₀ : u₀ ⬝ᵥ u₀ = 32) (hu₀_2 : u₀ ⟨2, by omega⟩ = 1)
    (hw₀_nd : ¬ DvdVec (2 : ℤ) w₀) (hw₀_ne : w₀ ≠ 0)
    (S₀ S_x : Finset (Fin d)) (hS₀_card : S₀.card = 4)
    (hS₀_def : ∀ i, i ∈ S₀ ↔ ¬ (2 : ℤ) ∣ u₀ i)
    (hSx_def : ∀ i, i ∈ S_x ↔ ¬ (2 : ℤ) ∣ w₀ i)
    (hSx_ne : S_x.Nonempty) :
    ((univ : Finset (Equiv.Perm (Fin d) × (Fin d → Bool))).filter fun q =>
      5 ≤ vecVal 2 ((houseTwo (uVec u₀ q.1 q.2))ᵀ *ᵥ w₀)).card * d.choose 4 ≤
      Fintype.card (Equiv.Perm (Fin d) × (Fin d → Bool)) ∧
    ((univ : Finset (Equiv.Perm (Fin d) × (Fin d → Bool))).filter fun q =>
      6 ≤ vecVal 2 ((houseTwo (uVec u₀ q.1 q.2))ᵀ *ᵥ w₀)).card * (8 * d.choose 4) ≤
      Fintype.card (Equiv.Perm (Fin d) × (Fin d → Bool)) := by
  have hp : Nat.Prime 2 := Nat.prime_two
  have hmatch_of_5 : ∀ σ ε, 5 ≤ vecVal 2 ((houseTwo (uVec u₀ σ ε))ᵀ *ᵥ w₀) →
      ∀ k, σ k ∈ S₀ ↔ k ∈ S_x := by
    intro σ ε h5 k
    obtain ⟨lam, hlam_nd, hcong⟩ := two_pos_cond hd u₀ w₀ hu₀ hu₀_2 hw₀_nd hw₀_ne 1 le_rfl σ ε h5
    rw [hS₀_def, hSx_def]
    have hck : (2 : ℤ) ∣ w₀ k - lam * uVec u₀ σ ε k := by simpa using hcong k
    constructor
    · intro hnd_u hd_w
      have h1 : (2 : ℤ) ∣ lam * uVec u₀ σ ε k := by
        have hsub := dvd_sub hd_w hck
        have heq : w₀ k - (w₀ k - lam * uVec u₀ σ ε k) = lam * uVec u₀ σ ε k := by ring
        exact heq ▸ hsub
      have hnd_uv : ¬ (2 : ℤ) ∣ uVec u₀ σ ε k := by
        dsimp [uVec]; cases ε k <;> simpa using hnd_u
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h1 with h1' | h2'
      · exact hlam_nd h1'
      · exact hnd_uv h2'
    · intro hnd_w hd_u
      have hd_uv : (2 : ℤ) ∣ uVec u₀ σ ε k := by dsimp [uVec]; exact dvd_mul_of_dvd_right hd_u _
      have h1 := dvd_add hck (dvd_mul_of_dvd_right hd_uv lam)
      have heq : (w₀ k - lam * uVec u₀ σ ε k) + lam * uVec u₀ σ ε k = w₀ k := by ring
      exact hnd_w (heq ▸ h1)
  constructor
  · by_cases hcard_eq : S_x.card = 4
    · have hPos1_sub :
          ((univ : Finset (Equiv.Perm (Fin d) × (Fin d → Bool))).filter fun q =>
            5 ≤ vecVal 2 ((houseTwo (uVec u₀ q.1 q.2))ᵀ *ᵥ w₀)) ⊆
          ((univ : Finset (Equiv.Perm (Fin d))).filter fun σ => ∀ k, σ k ∈ S₀ ↔ k ∈ S_x) ×ˢ
            (univ : Finset (Fin d → Bool)) := by
        intro ⟨σ, ε⟩ hq
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hmatch_of_5 σ ε (mem_filter.mp hq).2⟩,
          mem_univ _⟩
      have hle := Finset.card_le_card hPos1_sub
      rw [Finset.card_product, Finset.card_univ] at hle
      have hperm := perm_support_match_card S₀ S_x (by rw [hS₀_card, hcard_eq])
      rw [hS₀_card] at hperm
      rw [Fintype.card_prod]
      calc
        ((univ : Finset (Equiv.Perm (Fin d) × (Fin d → Bool))).filter fun q =>
            5 ≤ vecVal 2 ((houseTwo (uVec u₀ q.1 q.2))ᵀ *ᵥ w₀)).card * d.choose 4
            ≤ (((univ : Finset (Equiv.Perm (Fin d))).filter fun σ => ∀ k, σ k ∈ S₀ ↔ k ∈ S_x).card *
                Fintype.card (Fin d → Bool)) * d.choose 4 := Nat.mul_le_mul_right _ hle
        _ = (((univ : Finset (Equiv.Perm (Fin d))).filter fun σ => ∀ k, σ k ∈ S₀ ↔ k ∈ S_x).card *
                d.choose 4) * Fintype.card (Fin d → Bool) := by ring
        _ = Fintype.card (Equiv.Perm (Fin d)) * Fintype.card (Fin d → Bool) := by rw [hperm]
    · have hempty :
          ((univ : Finset (Equiv.Perm (Fin d) × (Fin d → Bool))).filter fun q =>
            5 ≤ vecVal 2 ((houseTwo (uVec u₀ q.1 q.2))ᵀ *ᵥ w₀)) = ∅ := by
        ext ⟨σ, ε⟩
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        intro h5
        apply hcard_eq
        have hmatch := hmatch_of_5 σ ε h5
        have hS_eq : S_x = S₀.map σ.symm.toEmbedding := by ext k; simp [← hmatch k]
        rw [hS_eq, Finset.card_map, hS₀_card]
      rw [hempty, card_empty, zero_mul]
      exact Nat.zero_le _
  · by_cases hcard_eq : S_x.card = 4
    · have hrow_ub : ∀ σ : Equiv.Perm (Fin d),
          ((univ : Finset (Fin d → Bool)).filter fun ε =>
            6 ≤ vecVal 2 ((houseTwo (uVec u₀ σ ε))ᵀ *ᵥ w₀)).card * 8 ≤
            if (∀ k, σ k ∈ S₀ ↔ k ∈ S_x) then Fintype.card (Fin d → Bool) else 0 := by
        intro σ
        by_cases hmatch : ∀ k, σ k ∈ S₀ ↔ k ∈ S_x
        · rw [if_pos hmatch]
          have h8 : 8 = 2 ^ (S_x.card - 1) := by rw [hcard_eq]; norm_num
          rw [h8]
          refine sign_flip_upper S_x hSx_ne _ fun k₀ hk₀ ε₁ ε₂ hQ₁ hQ₂ heq_k₀ k hk => ?_
          obtain ⟨lam₁, hlam₁_nd, hc₁⟩ :=
            two_pos_cond hd u₀ w₀ hu₀ hu₀_2 hw₀_nd hw₀_ne 2 (by decide) σ ε₁ hQ₁
          obtain ⟨lam₂, -, hc₂⟩ :=
            two_pos_cond hd u₀ w₀ hu₀ hu₀_2 hw₀_nd hw₀_ne 2 (by decide) σ ε₂ hQ₂
          have h4k₀ : (4 : ℤ) ∣ (lam₁ - lam₂) * uVec u₀ σ ε₁ k₀ := by
            have h1 : (4 : ℤ) ∣ w₀ k₀ - lam₁ * uVec u₀ σ ε₁ k₀ := by
              simpa [show (2 : ℤ) ^ 2 = 4 by norm_num] using hc₁ k₀
            have h2 : (4 : ℤ) ∣ w₀ k₀ - lam₂ * uVec u₀ σ ε₂ k₀ := by
              simpa [show (2 : ℤ) ^ 2 = 4 by norm_num] using hc₂ k₀
            have hu_eq : uVec u₀ σ ε₁ k₀ = uVec u₀ σ ε₂ k₀ := by simp [uVec, heq_k₀]
            rw [← hu_eq] at h2
            have hsub := dvd_sub h2 h1
            have heq : (w₀ k₀ - lam₂ * uVec u₀ σ ε₁ k₀) - (w₀ k₀ - lam₁ * uVec u₀ σ ε₁ k₀) =
                (lam₁ - lam₂) * uVec u₀ σ ε₁ k₀ := by ring
            exact heq ▸ hsub
          have hu_k₀_odd : ¬ (2 : ℤ) ∣ uVec u₀ σ ε₁ k₀ := by
            have hσk₀ : ¬ (2 : ℤ) ∣ u₀ (σ k₀) := (hS₀_def _).mp ((hmatch k₀).mpr hk₀)
            dsimp [uVec]; cases ε₁ k₀ <;> simpa using hσk₀
          have hcop4_u : IsCoprime (4 : ℤ) (uVec u₀ σ ε₁ k₀) := by
            have h2c : IsCoprime (2 : ℤ) (uVec u₀ σ ε₁ k₀) :=
              (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hu_k₀_odd
            have h4c : IsCoprime ((2 : ℤ) ^ 2) (uVec u₀ σ ε₁ k₀) := h2c.pow_left
            simpa [show (2 : ℤ) ^ 2 = 4 by norm_num] using h4c
          have hlam_eq : (4 : ℤ) ∣ lam₁ - lam₂ := hcop4_u.dvd_of_dvd_mul_right h4k₀
          have h4k : (4 : ℤ) ∣ lam₁ * (uVec u₀ σ ε₁ k - uVec u₀ σ ε₂ k) := by
            have h1 : (4 : ℤ) ∣ w₀ k - lam₁ * uVec u₀ σ ε₁ k := by
              simpa [show (2 : ℤ) ^ 2 = 4 by norm_num] using hc₁ k
            have h2 : (4 : ℤ) ∣ w₀ k - lam₂ * uVec u₀ σ ε₂ k := by
              simpa [show (2 : ℤ) ^ 2 = 4 by norm_num] using hc₂ k
            have h3 : (4 : ℤ) ∣ (lam₁ - lam₂) * uVec u₀ σ ε₂ k := dvd_mul_of_dvd_left hlam_eq _
            have h4 := dvd_sub (dvd_sub h2 h1) h3
            have heq : ((w₀ k - lam₂ * uVec u₀ σ ε₂ k) - (w₀ k - lam₁ * uVec u₀ σ ε₁ k)) -
                (lam₁ - lam₂) * uVec u₀ σ ε₂ k =
                lam₁ * (uVec u₀ σ ε₁ k - uVec u₀ σ ε₂ k) := by ring
            exact heq ▸ h4
          have hcop4_l : IsCoprime (4 : ℤ) lam₁ := by
            have h2c : IsCoprime (2 : ℤ) lam₁ :=
              (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hlam₁_nd
            have h4c : IsCoprime ((2 : ℤ) ^ 2) lam₁ := h2c.pow_left
            simpa [show (2 : ℤ) ^ 2 = 4 by norm_num] using h4c
          have hu_diff : (4 : ℤ) ∣ uVec u₀ σ ε₁ k - uVec u₀ σ ε₂ k :=
            hcop4_l.dvd_of_dvd_mul_left h4k
          by_contra hne_ε
          have hnd_uk : ¬ (2 : ℤ) ∣ u₀ (σ k) := (hS₀_def _).mp ((hmatch k).mpr hk)
          have hdiff_val : uVec u₀ σ ε₁ k - uVec u₀ σ ε₂ k = 2 * u₀ (σ k) ∨
              uVec u₀ σ ε₁ k - uVec u₀ σ ε₂ k = -(2 * u₀ (σ k)) := by
            dsimp [uVec]
            cases h1 : ε₁ k <;> cases h2 : ε₂ k
            · exact absurd (h1.trans h2.symm) hne_ε
            · right; simp; ring
            · left; simp; ring
            · exact absurd (h1.trans h2.symm) hne_ε
          have h4u : (4 : ℤ) ∣ 2 * u₀ (σ k) := by
            rcases hdiff_val with he | he
            · rwa [he] at hu_diff
            · rw [he, dvd_neg] at hu_diff; exact hu_diff
          obtain ⟨t, ht⟩ := h4u
          exact hnd_uk ⟨t, by linarith⟩
        · rw [if_neg hmatch]
          have hempty : ((univ : Finset (Fin d → Bool)).filter fun ε =>
              6 ≤ vecVal 2 ((houseTwo (uVec u₀ σ ε))ᵀ *ᵥ w₀)) = ∅ := by
            ext ε
            simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
            intro h6
            exact hmatch (hmatch_of_5 σ ε (by omega))
          rw [hempty, card_empty, zero_mul]
      have hPos2_sum :
          ((univ : Finset (Equiv.Perm (Fin d) × (Fin d → Bool))).filter fun q =>
            6 ≤ vecVal 2 ((houseTwo (uVec u₀ q.1 q.2))ᵀ *ᵥ w₀)).card =
          ∑ σ : Equiv.Perm (Fin d),
            ((univ : Finset (Fin d → Bool)).filter fun ε =>
              6 ≤ vecVal 2 ((houseTwo (uVec u₀ σ ε))ᵀ *ᵥ w₀)).card := by
        simp only [Finset.card_filter, Fintype.sum_prod_type]
      have htot_ub :
          ((univ : Finset (Equiv.Perm (Fin d) × (Fin d → Bool))).filter fun q =>
            6 ≤ vecVal 2 ((houseTwo (uVec u₀ q.1 q.2))ᵀ *ᵥ w₀)).card * 8 ≤
          ((univ : Finset (Equiv.Perm (Fin d))).filter fun σ => ∀ k, σ k ∈ S₀ ↔ k ∈ S_x).card *
            Fintype.card (Fin d → Bool) := by
        rw [hPos2_sum, Finset.sum_mul]
        calc
          (∑ σ : Equiv.Perm (Fin d),
              ((univ : Finset (Fin d → Bool)).filter fun ε =>
                6 ≤ vecVal 2 ((houseTwo (uVec u₀ σ ε))ᵀ *ᵥ w₀)).card * 8)
              ≤ ∑ σ : Equiv.Perm (Fin d),
                  if (∀ k, σ k ∈ S₀ ↔ k ∈ S_x) then Fintype.card (Fin d → Bool) else 0 :=
            Finset.sum_le_sum fun σ _ => hrow_ub σ
          _ = ((univ : Finset (Equiv.Perm (Fin d))).filter fun σ => ∀ k, σ k ∈ S₀ ↔ k ∈ S_x).card *
                Fintype.card (Fin d → Bool) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      have hperm := perm_support_match_card S₀ S_x (by rw [hS₀_card, hcard_eq])
      rw [hS₀_card] at hperm
      rw [Fintype.card_prod]
      calc
        ((univ : Finset (Equiv.Perm (Fin d) × (Fin d → Bool))).filter fun q =>
            6 ≤ vecVal 2 ((houseTwo (uVec u₀ q.1 q.2))ᵀ *ᵥ w₀)).card * (8 * d.choose 4)
            = (((univ : Finset (Equiv.Perm (Fin d) × (Fin d → Bool))).filter fun q =>
                6 ≤ vecVal 2 ((houseTwo (uVec u₀ q.1 q.2))ᵀ *ᵥ w₀)).card * 8) * d.choose 4 := by ring
        _ ≤ (((univ : Finset (Equiv.Perm (Fin d))).filter fun σ => ∀ k, σ k ∈ S₀ ↔ k ∈ S_x).card *
              Fintype.card (Fin d → Bool)) * d.choose 4 := Nat.mul_le_mul_right _ htot_ub
        _ = (((univ : Finset (Equiv.Perm (Fin d))).filter fun σ => ∀ k, σ k ∈ S₀ ↔ k ∈ S_x).card *
              d.choose 4) * Fintype.card (Fin d → Bool) := by ring
        _ = Fintype.card (Equiv.Perm (Fin d)) * Fintype.card (Fin d → Bool) := by rw [hperm]
    · have hempty :
          ((univ : Finset (Equiv.Perm (Fin d) × (Fin d → Bool))).filter fun q =>
            6 ≤ vecVal 2 ((houseTwo (uVec u₀ q.1 q.2))ᵀ *ᵥ w₀)) = ∅ := by
        ext ⟨σ, ε⟩
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        intro h6
        apply hcard_eq
        have hmatch := hmatch_of_5 σ ε (by omega)
        have hS_eq : S_x = S₀.map σ.symm.toEmbedding := by ext k; simp [← hmatch k]
        rw [hS_eq, Finset.card_map, hS₀_card]
      rw [hempty, card_empty, zero_mul]
      exact Nat.zero_le _

private lemma one_step_family_two {d : ℕ} (hd : 5 ≤ d) :
    ∃ (M : ℕ) (A : Fin M → Matrix (Fin d) (Fin d) ℤ), 0 < M ∧
      (∀ i, IsOrthoSim (2 ^ 4) (A i)) ∧
      ∀ w : Fin d → ℤ, w ≠ 0 →
        (∀ i, (-4 : ℤ) ≤ (vecVal 2 ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal 2 w : ℤ) - 4 ∧
              (vecVal 2 ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal 2 w : ℤ) - 4 ≤ 4) ∧
        (∑ i : Fin M, (((vecVal 2 ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal 2 w : ℤ) - 4 : ℤ) : ℝ)) ≤
          -(1 / (d : ℝ)) * (M : ℝ) := by
  have hp : Nat.Prime 2 := Nat.prime_two
  let u₀ : Fin d → ℤ := fun i =>
    if i.val = 0 then 5
    else if i.val = 1 then 2
    else if i.val ≤ 4 then 1
    else 0
  have hu₀_2 : u₀ ⟨2, by omega⟩ = 1 := by simp [u₀]
  have hu₀_dot : u₀ ⬝ᵥ u₀ = 32 := by
    let F5 : Finset (Fin d) :=
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩}
    have hsub : ∑ i : Fin d, u₀ i * u₀ i = ∑ i ∈ F5, u₀ i * u₀ i := by
      symm
      refine Finset.sum_subset (subset_univ F5) fun i _ hi => ?_
      have hi5 : 5 ≤ i.val := by
        by_contra hlt
        push Not at hlt
        apply hi
        rcases i with ⟨v, hv⟩
        interval_cases v <;> simp [F5]
      have hz : u₀ i = 0 := by dsimp [u₀]; split_ifs <;> omega
      simp [hz]
    change ∑ i : Fin d, u₀ i * u₀ i = 32
    rw [hsub]
    simp only [F5, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
      Finset.mem_singleton, Fin.mk.injEq, Nat.reduceEqDiff, or_self, not_false_eq_true, u₀]
    norm_num
  let S₀ : Finset (Fin d) := univ.filter fun i : Fin d => ¬ (2 : ℤ) ∣ u₀ i
  have hS₀_eq : S₀ = {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} := by
    ext ⟨v, hv⟩
    simp only [S₀, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.mk.injEq, u₀]
    by_cases hv5 : v < 5
    · interval_cases v <;> norm_num
    · have h1 : v ≠ 0 := by omega
      have h2 : v ≠ 1 := by omega
      have h3 : ¬ v ≤ 4 := by omega
      simp [h1, h2, h3]
      omega
  have hS₀_card : S₀.card = 4 := by
    rw [hS₀_eq]
    simp [Finset.card_insert_of_notMem]
  let ι := Equiv.Perm (Fin d) × (Fin d → Bool)
  let M := Fintype.card ι
  have hM : 0 < M := Fintype.card_pos
  let eqv : ι ≃ Fin M := Fintype.equivFin ι
  let A_ι : ι → Matrix (Fin d) (Fin d) ℤ := fun q => houseTwo (uVec u₀ q.1 q.2)
  let A : Fin M → Matrix (Fin d) (Fin d) ℤ := fun i => A_ι (eqv.symm i)
  have hA_sim : ∀ q : ι, IsOrthoSim (2 ^ 4) (A_ι q) := fun q =>
    houseTwo_ortho (by rw [uVec_dot_self, hu₀_dot])
  refine ⟨M, A, hM, fun i => hA_sim (eqv.symm i), fun w hw => ?_⟩
  obtain ⟨w₀, hw_eq, hw₀_nd, hw₀_ne⟩ := vecVal_primitive hp hw
  have hshift : ∀ q : ι,
      (vecVal 2 ((A_ι q)ᵀ *ᵥ w) : ℤ) - (vecVal 2 w : ℤ) - 4 =
        (vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4 := by
    intro q
    have hmul : (A_ι q)ᵀ *ᵥ w = (((2 : ℕ) : ℤ) ^ vecVal 2 w) • ((A_ι q)ᵀ *ᵥ w₀) := by
      calc
        (A_ι q)ᵀ *ᵥ w = (A_ι q)ᵀ *ᵥ ((((2 : ℕ) : ℤ) ^ vecVal 2 w) • w₀) :=
          congrArg ((A_ι q)ᵀ *ᵥ ·) hw_eq
        _ = (((2 : ℕ) : ℤ) ^ vecVal 2 w) • ((A_ι q)ᵀ *ᵥ w₀) := Matrix.mulVec_smul _ _ _
    have hne : (A_ι q)ᵀ *ᵥ w₀ ≠ 0 := (hA_sim q).transpose_mulVec_ne_zero (by decide) hw₀_ne
    have hvv := vecVal_smul_pow (p := 2) (c := vecVal 2 w) hp hne
    rw [hmul, hvv]
    push_cast; ring
  have hbounds : ∀ q : ι,
      (-4 : ℤ) ≤ (vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4 ∧
      (vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4 ≤ 4 := by
    intro q
    have hle := vecVal_ortho_le hp (hA_sim q) hw₀_nd
    omega
  refine ⟨fun i => by rw [hshift (eqv.symm i)]; exact hbounds (eqv.symm i), ?_⟩
  have hsum_eq :
      (∑ i : Fin M, (((vecVal 2 ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal 2 w : ℤ) - 4 : ℤ) : ℝ)) =
      ∑ q : ι, (((vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4 : ℤ) : ℝ) := by
    symm
    refine Fintype.sum_equiv eqv _ _ fun q => ?_
    simp only [A, Equiv.symm_apply_apply]
    rw [hshift q]
  rw [hsum_eq]
  let S_x : Finset (Fin d) := univ.filter fun i : Fin d => ¬ (2 : ℤ) ∣ w₀ i
  have hSx_ne : S_x.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hw₀_nd
    intro i
    by_contra hi
    have : i ∈ S_x := mem_filter.mpr ⟨mem_univ i, hi⟩
    rw [h] at this
    exact notMem_empty i this
  obtain ⟨i₀, hi₀⟩ := hSx_ne
  have hwi₀ : ¬ (2 : ℤ) ∣ w₀ i₀ := (mem_filter.mp hi₀).2
  let NegSet : Finset ι := univ.filter fun q : ι => vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) ≤ 1
  have hNeg_lb : 4 * M ≤ 2 * d * NegSet.card := by
    have hNeg_sum : NegSet.card =
        ∑ σ : Equiv.Perm (Fin d),
          ((univ : Finset (Fin d → Bool)).filter fun ε => vecVal 2 ((A_ι (σ, ε))ᵀ *ᵥ w₀) ≤ 1).card := by
      simp only [NegSet, Finset.card_filter]
      exact Fintype.sum_prod_type _
    have hM_eq : M = Fintype.card (Equiv.Perm (Fin d)) * Fintype.card (Fin d → Bool) :=
      Fintype.card_prod _ _
    have hsum_ge : ((univ : Finset (Equiv.Perm (Fin d))).filter fun σ => σ i₀ ∈ S₀).card *
        Fintype.card (Fin d → Bool) ≤ 2 * NegSet.card := by
      rw [hNeg_sum, Finset.mul_sum]
      calc
        ((univ : Finset (Equiv.Perm (Fin d))).filter fun σ => σ i₀ ∈ S₀).card *
            Fintype.card (Fin d → Bool)
            = ∑ _σ ∈ (univ : Finset (Equiv.Perm (Fin d))).filter (fun σ => σ i₀ ∈ S₀),
                Fintype.card (Fin d → Bool) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ σ ∈ (univ : Finset (Equiv.Perm (Fin d))).filter (fun σ => σ i₀ ∈ S₀),
              2 * ((univ : Finset (Fin d → Bool)).filter fun ε =>
                vecVal 2 ((A_ι (σ, ε))ᵀ *ᵥ w₀) ≤ 1).card :=
          Finset.sum_le_sum fun σ hσ =>
            two_neg_row u₀ w₀ hu₀_dot hw₀_ne i₀ hwi₀ σ (mem_filter.mp (mem_filter.mp hσ).2).2
        _ ≤ ∑ σ : Equiv.Perm (Fin d),
              2 * ((univ : Finset (Fin d → Bool)).filter fun ε =>
                vecVal 2 ((A_ι (σ, ε))ᵀ *ᵥ w₀) ≤ 1).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hperm := perm_hit_card S₀ i₀
    rw [hS₀_card] at hperm
    rw [hM_eq]
    nlinarith
  let Pos1 : Finset ι := univ.filter fun q : ι => 5 ≤ vecVal 2 ((A_ι q)ᵀ *ᵥ w₀)
  let Pos2 : Finset ι := univ.filter fun q : ι => 6 ≤ vecVal 2 ((A_ι q)ᵀ *ᵥ w₀)
  obtain ⟨hPos1_ub, hPos2_ub⟩ := two_pos_ubs hd u₀ w₀ hu₀_dot hu₀_2 hw₀_nd hw₀_ne S₀ S_x
    hS₀_card (fun i => by simp [S₀]) (fun i => by simp [S_x]) ⟨i₀, hi₀⟩
  have hpt : ∀ q : ι,
      (((vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4 : ℤ) : ℝ) ≤
        (if q ∈ NegSet then (-3 : ℝ) else 0) +
        (if q ∈ Pos1 then (1 : ℝ) else 0) +
        (if q ∈ Pos2 then (3 : ℝ) else 0) := by
    intro q
    have hb := hbounds q
    by_cases h1 : vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) ≤ 1
    · have hm1 : q ∈ NegSet := mem_filter.mpr ⟨mem_univ q, h1⟩
      have hm2 : q ∉ Pos1 := fun hc => by have := (mem_filter.mp hc).2; omega
      have hm3 : q ∉ Pos2 := fun hc => by have := (mem_filter.mp hc).2; omega
      rw [if_pos hm1, if_neg hm2, if_neg hm3]
      have : ((vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4 : ℤ) ≤ -3 := by omega
      have : (((vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4 : ℤ) : ℝ) ≤ -3 := by exact_mod_cast this
      linarith
    · by_cases h6 : 6 ≤ vecVal 2 ((A_ι q)ᵀ *ᵥ w₀)
      · have hm1 : q ∉ NegSet := fun hc => h1 (mem_filter.mp hc).2
        have hm2 : q ∈ Pos1 := mem_filter.mpr ⟨mem_univ q, by omega⟩
        have hm3 : q ∈ Pos2 := mem_filter.mpr ⟨mem_univ q, h6⟩
        rw [if_neg hm1, if_pos hm2, if_pos hm3]
        have : ((vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4 : ℤ) ≤ 4 := hb.2
        have : (((vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4 : ℤ) : ℝ) ≤ 4 := by exact_mod_cast this
        linarith
      · by_cases h5 : 5 ≤ vecVal 2 ((A_ι q)ᵀ *ᵥ w₀)
        · have hm1 : q ∉ NegSet := fun hc => h1 (mem_filter.mp hc).2
          have hm2 : q ∈ Pos1 := mem_filter.mpr ⟨mem_univ q, h5⟩
          have hm3 : q ∉ Pos2 := fun hc => h6 (mem_filter.mp hc).2
          rw [if_neg hm1, if_pos hm2, if_neg hm3]
          have : ((vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4 : ℤ) ≤ 1 := by omega
          have : (((vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4 : ℤ) : ℝ) ≤ 1 := by exact_mod_cast this
          linarith
        · have hm1 : q ∉ NegSet := fun hc => h1 (mem_filter.mp hc).2
          have hm2 : q ∉ Pos1 := fun hc => h5 (mem_filter.mp hc).2
          have hm3 : q ∉ Pos2 := fun hc => h6 (mem_filter.mp hc).2
          rw [if_neg hm1, if_neg hm2, if_neg hm3]
          have : ((vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4 : ℤ) ≤ 0 := by omega
          have : (((vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast this
          linarith
  have hsum_ub :
      (∑ q : ι, (((vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4 : ℤ) : ℝ)) ≤
        -3 * (NegSet.card : ℝ) + (Pos1.card : ℝ) + 3 * (Pos2.card : ℝ) := by
    calc
      (∑ q : ι, (((vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4 : ℤ) : ℝ))
          ≤ ∑ q : ι, ((if q ∈ NegSet then (-3 : ℝ) else 0) +
              (if q ∈ Pos1 then (1 : ℝ) else 0) + (if q ∈ Pos2 then (3 : ℝ) else 0)) :=
        Finset.sum_le_sum fun q _ => hpt q
      _ = -3 * (NegSet.card : ℝ) + (Pos1.card : ℝ) + 3 * (Pos2.card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        ring
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hch4 : (d : ℝ) ≤ (d.choose 4 : ℝ) := by exact_mod_cast choose_four_ge hd
  have hNeg_R : 6 * ((M : ℝ) / (d : ℝ)) ≤ 3 * (NegSet.card : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ hd_pos]
    have h : ((4 * M : ℕ) : ℝ) ≤ ((2 * d * NegSet.card : ℕ) : ℝ) := by exact_mod_cast hNeg_lb
    push_cast at h; linarith
  have hPos1_ub' : Pos1.card * d.choose 4 ≤ M := hPos1_ub
  have hPos2_ub' : Pos2.card * (8 * d.choose 4) ≤ M := hPos2_ub
  have hPos1_R : (Pos1.card : ℝ) ≤ (M : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    have h : ((Pos1.card * d.choose 4 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hPos1_ub'
    push_cast at h
    nlinarith [Nat.cast_nonneg (α := ℝ) Pos1.card]
  have hPos2_R : 3 * (Pos2.card : ℝ) ≤ (M : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    have h : ((Pos2.card * (8 * d.choose 4) : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hPos2_ub'
    push_cast at h
    nlinarith [Nat.cast_nonneg (α := ℝ) Pos2.card]
  have hfinal : -3 * (NegSet.card : ℝ) + (Pos1.card : ℝ) + 3 * (Pos2.card : ℝ) ≤
      -(1 / (d : ℝ)) * (M : ℝ) := by
    have hMnn : (0 : ℝ) ≤ (M : ℝ) / (d : ℝ) := by positivity
    have hrew : -(1 / (d : ℝ)) * (M : ℝ) = -((M : ℝ) / (d : ℝ)) := by ring
    rw [hrew]
    linarith
  exact hsum_ub.trans hfinal

-- ============================================================================
-- Section 5: Exponential contraction and random-walk stopping-time induction
-- ============================================================================

private lemma exp_le_quad {x : ℝ} (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have hb := Real.exp_bound hx (n := 2) (by decide)
  have hsum : (∑ m ∈ Finset.range 2, x ^ m / (m.factorial : ℝ)) = 1 + x := by
    simp [Finset.sum_range_succ]
  rw [hsum] at hb
  have h1 := (abs_le.mp hb).2
  have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
  rw [hsq] at h1
  norm_num [Nat.factorial] at h1
  nlinarith [sq_nonneg x]

private def splitHead (T M : ℕ) : (Fin (T + 1) → Fin M) ≃ Fin M × (Fin T → Fin M) where
  toFun f := (f 0, fun j => f j.succ)
  invFun pr := Fin.cons pr.1 pr.2
  left_inv f := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp
    · simp
  right_inv pr := by
    rcases pr with ⟨i, g⟩
    ext
    · simp
    · simp

private def splitPrefix {T t : ℕ} (ht : t ≤ T) (M : ℕ) :
    (Fin T → Fin M) ≃ (Fin t → Fin M) × (Fin (T - t) → Fin M) where
  toFun f := (fun j => f ⟨j.val, by omega⟩, fun j => f ⟨t + j.val, by omega⟩)
  invFun pr k :=
    if hk : k.val < t then pr.1 ⟨k.val, hk⟩
    else pr.2 ⟨k.val - t, by omega⟩
  left_inv f := by
    funext ⟨k, hk⟩
    by_cases hlt : k < t
    · simp [hlt]
    · simp only [dif_neg hlt]
      congr 1
      apply Fin.ext
      change t + (k - t) = k
      omega
  right_inv pr := by
    rcases pr with ⟨g, h⟩
    apply Prod.ext
    · funext ⟨k, hk⟩
      simp [hk]
    · funext ⟨k, hk⟩
      have hnot : ¬ (t + k < t) := by omega
      simp only [dif_neg hnot]
      congr 1
      apply Fin.ext
      change t + k - t = k
      omega

private def matProd {d M : ℕ} (A : Fin M → Matrix (Fin d) (Fin d) ℤ) :
    ∀ T : ℕ, (Fin T → Fin M) → Matrix (Fin d) (Fin d) ℤ
  | 0, _ => 1
  | T + 1, f => A (f 0) * matProd A T (fun j => f j.succ)

private lemma matProd_ortho {d p s M : ℕ} {A : Fin M → Matrix (Fin d) (Fin d) ℤ}
    (hA : ∀ i, IsOrthoSim (p ^ s) (A i)) :
    ∀ T : ℕ, ∀ f : Fin T → Fin M, IsOrthoSim (p ^ (s * T)) (matProd A T f)
  | 0, _ => by simpa [matProd] using isOrthoSim_one
  | T + 1, f => by
    have h1 := hA (f 0)
    have h2 := matProd_ortho hA T (fun j => f j.succ)
    have hmul := h1.mul h2
    have hexp : p ^ s * p ^ (s * T) = p ^ (s * (T + 1)) := by
      rw [← pow_add]; congr 1; ring
    rwa [hexp] at hmul

private def iterVec {d M : ℕ} (A : Fin M → Matrix (Fin d) (Fin d) ℤ)
    (w : Fin d → ℤ) (T : ℕ) (f : Fin T → Fin M) : Fin d → ℤ :=
  (matProd A T f)ᵀ *ᵥ w

private lemma iterVec_zero {d M : ℕ} (A : Fin M → Matrix (Fin d) (Fin d) ℤ)
    (w : Fin d → ℤ) (f : Fin 0 → Fin M) : iterVec A w 0 f = w := by
  simp [iterVec, matProd]

private lemma iterVec_succ {d M : ℕ} (A : Fin M → Matrix (Fin d) (Fin d) ℤ)
    (w : Fin d → ℤ) (T : ℕ) (f : Fin (T + 1) → Fin M) :
    iterVec A w (T + 1) f = iterVec A ((A (f 0))ᵀ *ᵥ w) T (fun j => f j.succ) := by
  simp only [iterVec, matProd, Matrix.transpose_mul, Matrix.mulVec_mulVec]

private lemma exp_decay {d p s M : ℕ} (hp : p.Prime)
    {A : Fin M → Matrix (Fin d) (Fin d) ℤ}
    (hA : ∀ i, IsOrthoSim (p ^ s) (A i))
    {lam ρ : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ w : Fin d → ℤ, w ≠ 0 →
      ∑ i : Fin M, Real.exp (lam * (((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - (s : ℤ) : ℤ) : ℝ)) ≤
        ρ * (M : ℝ)) :
    ∀ T : ℕ, ∀ w : Fin d → ℤ, w ≠ 0 → ∀ K : ℤ,
      ∑ f : Fin T → Fin M,
        Real.exp (lam * (((vecVal p (iterVec A w T f) : ℤ) - (s : ℤ) * (T : ℤ) - K : ℤ) : ℝ)) ≤
        (ρ * (M : ℝ)) ^ T * Real.exp (lam * (((vecVal p w : ℤ) - K : ℤ) : ℝ)) := by
  intro T
  induction T with
  | zero =>
    intro w _ K
    rw [Fintype.sum_unique]
    simp [iterVec_zero]
  | succ T ih =>
    intro w hw K
    have hsplit :
        (∑ f : Fin (T + 1) → Fin M,
          Real.exp (lam * (((vecVal p (iterVec A w (T + 1) f) : ℤ) - (s : ℤ) * ((T + 1 : ℕ) : ℤ) - K : ℤ) : ℝ))) =
        ∑ i : Fin M, ∑ g : Fin T → Fin M,
          Real.exp (lam * (((vecVal p (iterVec A ((A i)ᵀ *ᵥ w) T g) : ℤ) - (s : ℤ) * (T : ℤ) - (K + (s : ℤ)) : ℤ) : ℝ)) := by
      have h1 := Fintype.sum_equiv (splitHead T M)
        (fun f : Fin (T + 1) → Fin M =>
          Real.exp (lam * (((vecVal p (iterVec A w (T + 1) f) : ℤ) - (s : ℤ) * ((T + 1 : ℕ) : ℤ) - K : ℤ) : ℝ)))
        (fun pr : Fin M × (Fin T → Fin M) =>
          Real.exp (lam * (((vecVal p (iterVec A ((A pr.1)ᵀ *ᵥ w) T pr.2) : ℤ) - (s : ℤ) * (T : ℤ) - (K + (s : ℤ)) : ℤ) : ℝ)))
        (fun f => by
          simp only [splitHead, Equiv.coe_fn_mk, iterVec_succ]
          congr 2; push_cast; ring)
      rw [h1, Fintype.sum_prod_type]
    rw [hsplit]
    have h1 : ∀ i : Fin M,
        (∑ g : Fin T → Fin M,
          Real.exp (lam * (((vecVal p (iterVec A ((A i)ᵀ *ᵥ w) T g) : ℤ) - (s : ℤ) * (T : ℤ) - (K + (s : ℤ)) : ℤ) : ℝ))) ≤
        (ρ * (M : ℝ)) ^ T * Real.exp (lam * (((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (K + (s : ℤ)) : ℤ) : ℝ)) :=
      fun i => ih ((A i)ᵀ *ᵥ w) ((hA i).transpose_mulVec_ne_zero (pow_pos hp.pos s) hw) (K + (s : ℤ))
    calc
      (∑ i : Fin M, ∑ g : Fin T → Fin M,
          Real.exp (lam * (((vecVal p (iterVec A ((A i)ᵀ *ᵥ w) T g) : ℤ) - (s : ℤ) * (T : ℤ) - (K + (s : ℤ)) : ℤ) : ℝ)))
          ≤ ∑ i : Fin M, (ρ * (M : ℝ)) ^ T *
              Real.exp (lam * (((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (K + (s : ℤ)) : ℤ) : ℝ)) :=
        Finset.sum_le_sum fun i _ => h1 i
      _ = (ρ * (M : ℝ)) ^ T * Real.exp (lam * (((vecVal p w : ℤ) - K : ℤ) : ℝ)) *
          ∑ i : Fin M,
            Real.exp (lam * (((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - (s : ℤ) : ℤ) : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        push_cast; ring
      _ ≤ (ρ * (M : ℝ)) ^ T * Real.exp (lam * (((vecVal p w : ℤ) - K : ℤ) : ℝ)) * (ρ * (M : ℝ)) := by
        have hnn : 0 ≤ (ρ * (M : ℝ)) ^ T * Real.exp (lam * (((vecVal p w : ℤ) - K : ℤ) : ℝ)) := by
          positivity
        exact mul_le_mul_of_nonneg_left (hstep w hw) hnn
      _ = (ρ * (M : ℝ)) ^ (T + 1) * Real.exp (lam * (((vecVal p w : ℤ) - K : ℤ) : ℝ)) := by
        rw [pow_succ]; ring

private noncomputable def hitSum {d p s M a : ℕ} (A : Fin M → Matrix (Fin d) (Fin d) ℤ)
    (T : ℕ) (w : Fin d → ℤ) (K : ℤ) : ℝ :=
  ∑ f : Fin T → Fin M, ∑ t : Fin T,
    if K ≤ (vecVal p (iterVec A w t.val (fun j => f ⟨j.val, by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) ∧
       (vecVal p (iterVec A w t.val (fun j => f ⟨j.val, by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (a : ℤ)
    then (1 : ℝ) else 0

private lemma hitSum_bound {d p s M a : ℕ} (hp : p.Prime)
    {A : Fin M → Matrix (Fin d) (Fin d) ℤ}
    (hA : ∀ i, IsOrthoSim (p ^ s) (A i))
    {lam ρ : ℝ} (hlam : 0 < lam) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hstep : ∀ w : Fin d → ℤ, w ≠ 0 →
      ∑ i : Fin M, Real.exp (lam * (((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - (s : ℤ) : ℤ) : ℝ)) ≤
        ρ * (M : ℝ)) :
    ∀ T : ℕ, ∀ w : Fin d → ℤ, w ≠ 0 → ∀ K : ℤ,
      hitSum (p := p) (s := s) (a := a) A T w K ≤
        (Real.exp (lam * (a : ℝ)) / (1 - ρ)) * (M : ℝ) ^ T := by
  let C₀ : ℝ := Real.exp (lam * (a : ℝ)) / (1 - ρ)
  have h1mr : 0 < 1 - ρ := by linarith
  have hC₀_nn : 0 ≤ C₀ := div_nonneg (Real.exp_pos _).le h1mr.le
  intro T
  induction T with
  | zero =>
    intro w _ K
    simp only [hitSum, Fin.sum_univ_zero, Finset.sum_const_zero, pow_zero, mul_one]
    exact hC₀_nn
  | succ T ih =>
    intro w hw K
    by_cases hhi : K + (a : ℤ) ≤ (vecVal p w : ℤ)
    · have hsplit : hitSum (p := p) (s := s) (a := a) A (T + 1) w K =
          ∑ i : Fin M, hitSum (p := p) (s := s) (a := a) A T ((A i)ᵀ *ᵥ w) (K + (s : ℤ)) := by
        unfold hitSum
        have hzero0 : ∀ f : Fin (T + 1) → Fin M,
            (∑ t : Fin (T + 1),
              if K ≤ (vecVal p (iterVec A w t.val (fun j => f ⟨j.val, by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) ∧
                 (vecVal p (iterVec A w t.val (fun j => f ⟨j.val, by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (a : ℤ)
              then (1 : ℝ) else 0) =
            ∑ t : Fin T,
              if K + (s : ℤ) ≤ (vecVal p (iterVec A ((A (f 0))ᵀ *ᵥ w) t.val (fun j => f ⟨j.val + 1, by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) ∧
                 (vecVal p (iterVec A ((A (f 0))ᵀ *ᵥ w) t.val (fun j => f ⟨j.val + 1, by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (s : ℤ) + (a : ℤ)
              then (1 : ℝ) else 0 := by
          intro f
          rw [Fin.sum_univ_succ]
          have h0_eq :
              (if K ≤ (vecVal p (iterVec A w 0 (fun j => f ⟨j.val, by omega⟩)) : ℤ) - (s : ℤ) * ((0 : ℕ) : ℤ) ∧
                  (vecVal p (iterVec A w 0 (fun j => f ⟨j.val, by omega⟩)) : ℤ) - (s : ℤ) * ((0 : ℕ) : ℤ) < K + (a : ℤ)
               then (1 : ℝ) else 0) = 0 := by
            rw [iterVec_zero]
            exact if_neg (fun hc => by omega)
          change (if K ≤ (vecVal p (iterVec A w 0 (fun j => f ⟨j.val, by omega⟩)) : ℤ) - (s : ℤ) * ((0 : ℕ) : ℤ) ∧
                     (vecVal p (iterVec A w 0 (fun j => f ⟨j.val, by omega⟩)) : ℤ) - (s : ℤ) * ((0 : ℕ) : ℤ) < K + (a : ℤ)
                  then (1 : ℝ) else 0) + _ = _
          rw [h0_eq, zero_add]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hstep_eq :
              iterVec A w t.succ.val (fun j => f ⟨j.val, by omega⟩) =
              iterVec A ((A (f 0))ᵀ *ᵥ w) t.val (fun j => f ⟨j.val + 1, by omega⟩) := by
            change iterVec A w (t.val + 1) (fun j => f ⟨j.val, by omega⟩) = _
            rw [iterVec_succ]
            rfl
          rw [hstep_eq]
          have hiff :
              (K ≤ (vecVal p (iterVec A ((A (f 0))ᵀ *ᵥ w) t.val (fun j => f ⟨j.val + 1, by omega⟩)) : ℤ) - (s : ℤ) * (t.succ.val : ℤ) ∧
               (vecVal p (iterVec A ((A (f 0))ᵀ *ᵥ w) t.val (fun j => f ⟨j.val + 1, by omega⟩)) : ℤ) - (s : ℤ) * (t.succ.val : ℤ) < K + (a : ℤ)) ↔
              (K + (s : ℤ) ≤ (vecVal p (iterVec A ((A (f 0))ᵀ *ᵥ w) t.val (fun j => f ⟨j.val + 1, by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) ∧
               (vecVal p (iterVec A ((A (f 0))ᵀ *ᵥ w) t.val (fun j => f ⟨j.val + 1, by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (s : ℤ) + (a : ℤ)) := by
            have hts : (t.succ.val : ℤ) = (t.val : ℤ) + 1 := by simp
            rw [hts]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
          simp only [hiff]
        simp_rw [hzero0]
        have heq1 := Fintype.sum_equiv (splitHead T M)
          (fun f : Fin (T + 1) → Fin M =>
            ∑ t : Fin T,
              if K + (s : ℤ) ≤ (vecVal p (iterVec A ((A (f 0))ᵀ *ᵥ w) t.val (fun j => f ⟨j.val + 1, by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) ∧
                 (vecVal p (iterVec A ((A (f 0))ᵀ *ᵥ w) t.val (fun j => f ⟨j.val + 1, by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (s : ℤ) + (a : ℤ)
              then (1 : ℝ) else 0)
          (fun pr : Fin M × (Fin T → Fin M) =>
            ∑ t : Fin T,
              if K + (s : ℤ) ≤ (vecVal p (iterVec A ((A pr.1)ᵀ *ᵥ w) t.val (fun j => pr.2 ⟨j.val, by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) ∧
                 (vecVal p (iterVec A ((A pr.1)ᵀ *ᵥ w) t.val (fun j => pr.2 ⟨j.val, by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (s : ℤ) + (a : ℤ)
              then (1 : ℝ) else 0)
          (fun _ => rfl)
        rw [heq1, Fintype.sum_prod_type]
      rw [hsplit]
      calc
        (∑ i : Fin M, hitSum (p := p) (s := s) (a := a) A T ((A i)ᵀ *ᵥ w) (K + (s : ℤ)))
            ≤ ∑ _i : Fin M, C₀ * (M : ℝ) ^ T :=
          Finset.sum_le_sum fun i _ =>
            ih ((A i)ᵀ *ᵥ w) ((hA i).transpose_mulVec_ne_zero (pow_pos hp.pos s) hw) (K + (s : ℤ))
        _ = C₀ * (M : ℝ) ^ (T + 1) := by
          rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
          ring
    · have hlo : (vecVal p w : ℤ) - K ≤ (a : ℤ) := by omega
      unfold hitSum
      rw [Finset.sum_comm]
      have hterm : ∀ t : Fin (T + 1),
          (∑ f : Fin (T + 1) → Fin M,
            if K ≤ (vecVal p (iterVec A w t.val (fun j => f ⟨j.val, by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) ∧
               (vecVal p (iterVec A w t.val (fun j => f ⟨j.val, by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (a : ℤ)
            then (1 : ℝ) else 0) ≤
          Real.exp (lam * (a : ℝ)) * ρ ^ t.val * (M : ℝ) ^ (T + 1) := by
        intro t
        have hpref :
            (∑ f : Fin (T + 1) → Fin M,
              if K ≤ (vecVal p (iterVec A w t.val (fun j => f ⟨j.val, by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) ∧
                 (vecVal p (iterVec A w t.val (fun j => f ⟨j.val, by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (a : ℤ)
              then (1 : ℝ) else 0) =
            (M : ℝ) ^ (T + 1 - t.val) *
              ∑ g : Fin t.val → Fin M,
                if K ≤ (vecVal p (iterVec A w t.val g) : ℤ) - (s : ℤ) * (t.val : ℤ) ∧
                   (vecVal p (iterVec A w t.val g) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (a : ℤ)
                then (1 : ℝ) else 0 := by
          have h1 := Fintype.sum_equiv (splitPrefix (show t.val ≤ T + 1 by omega) M)
            (fun f : Fin (T + 1) → Fin M =>
              if K ≤ (vecVal p (iterVec A w t.val (fun j => f ⟨j.val, by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) ∧
                 (vecVal p (iterVec A w t.val (fun j => f ⟨j.val, by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (a : ℤ)
              then (1 : ℝ) else 0)
            (fun pr : (Fin t.val → Fin M) × (Fin (T + 1 - t.val) → Fin M) =>
              if K ≤ (vecVal p (iterVec A w t.val pr.1) : ℤ) - (s : ℤ) * (t.val : ℤ) ∧
                 (vecVal p (iterVec A w t.val pr.1) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (a : ℤ)
              then (1 : ℝ) else 0)
            (fun _ => rfl)
          rw [h1, Fintype.sum_prod_type]
          have hconst : ∀ g : Fin t.val → Fin M,
              (∑ _h : Fin (T + 1 - t.val) → Fin M,
                if K ≤ (vecVal p (iterVec A w t.val g) : ℤ) - (s : ℤ) * (t.val : ℤ) ∧
                   (vecVal p (iterVec A w t.val g) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (a : ℤ)
                then (1 : ℝ) else 0) =
              (M : ℝ) ^ (T + 1 - t.val) *
                (if K ≤ (vecVal p (iterVec A w t.val g) : ℤ) - (s : ℤ) * (t.val : ℤ) ∧
                    (vecVal p (iterVec A w t.val g) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (a : ℤ)
                 then (1 : ℝ) else 0) := fun g => by
            rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow]
          simp_rw [hconst, ← Finset.mul_sum]
        rw [hpref]
        have hind_le :
            (∑ g : Fin t.val → Fin M,
              if K ≤ (vecVal p (iterVec A w t.val g) : ℤ) - (s : ℤ) * (t.val : ℤ) ∧
                 (vecVal p (iterVec A w t.val g) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (a : ℤ)
              then (1 : ℝ) else 0) ≤
            ∑ g : Fin t.val → Fin M,
              Real.exp (lam * (((vecVal p (iterVec A w t.val g) : ℤ) - (s : ℤ) * (t.val : ℤ) - K : ℤ) : ℝ)) := by
          refine Finset.sum_le_sum fun g _ => ?_
          split_ifs with hc
          · have hnn : (0 : ℝ) ≤ lam * (((vecVal p (iterVec A w t.val g) : ℤ) - (s : ℤ) * (t.val : ℤ) - K : ℤ) : ℝ) := by
              have hge : (0 : ℝ) ≤ (((vecVal p (iterVec A w t.val g) : ℤ) - (s : ℤ) * (t.val : ℤ) - K : ℤ) : ℝ) := by
                have : (0 : ℤ) ≤ (vecVal p (iterVec A w t.val g) : ℤ) - (s : ℤ) * (t.val : ℤ) - K := by omega
                exact_mod_cast this
              exact mul_nonneg hlam.le hge
            exact Real.one_le_exp hnn
          · exact (Real.exp_pos _).le
        have hdec := exp_decay hp hA hρ0 hstep t.val w hw K
        have hexp_le : Real.exp (lam * (((vecVal p w : ℤ) - K : ℤ) : ℝ)) ≤
            Real.exp (lam * (a : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hloR : (((vecVal p w : ℤ) - K : ℤ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hlo
          exact mul_le_mul_of_nonneg_left hloR hlam.le
        have hMpow : (M : ℝ) ^ (T + 1 - t.val) * (M : ℝ) ^ t.val = (M : ℝ) ^ (T + 1) := by
          rw [← pow_add]; congr 1; omega
        calc
          (M : ℝ) ^ (T + 1 - t.val) *
              (∑ g : Fin t.val → Fin M,
                if K ≤ (vecVal p (iterVec A w t.val g) : ℤ) - (s : ℤ) * (t.val : ℤ) ∧
                   (vecVal p (iterVec A w t.val g) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (a : ℤ)
                then (1 : ℝ) else 0)
              ≤ (M : ℝ) ^ (T + 1 - t.val) *
                  ((ρ * (M : ℝ)) ^ t.val * Real.exp (lam * (((vecVal p w : ℤ) - K : ℤ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (hind_le.trans hdec) (by positivity)
          _ ≤ (M : ℝ) ^ (T + 1 - t.val) *
                  ((ρ * (M : ℝ)) ^ t.val * Real.exp (lam * (a : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by positivity)
          _ = Real.exp (lam * (a : ℝ)) * ρ ^ t.val * ((M : ℝ) ^ (T + 1 - t.val) * (M : ℝ) ^ t.val) := by
            rw [mul_pow]; ring
          _ = Real.exp (lam * (a : ℝ)) * ρ ^ t.val * (M : ℝ) ^ (T + 1) := by rw [hMpow]
      have hgeom : (∑ t : Fin (T + 1), ρ ^ t.val) ≤ 1 / (1 - ρ) := by
        rw [le_div_iff₀ h1mr]
        have hfin : (∑ t : Fin (T + 1), ρ ^ t.val) = ∑ k ∈ Finset.range (T + 1), ρ ^ k :=
          Fin.sum_univ_eq_sum_range (fun k => ρ ^ k) (T + 1)
        rw [hfin, geom_sum_mul_neg]
        have hnn : 0 ≤ ρ ^ (T + 1) := pow_nonneg hρ0 _
        linarith
      calc
        (∑ t : Fin (T + 1), ∑ f : Fin (T + 1) → Fin M,
            if K ≤ (vecVal p (iterVec A w t.val (fun j => f ⟨j.val, by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) ∧
               (vecVal p (iterVec A w t.val (fun j => f ⟨j.val, by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (a : ℤ)
            then (1 : ℝ) else 0)
            ≤ ∑ t : Fin (T + 1), (Real.exp (lam * (a : ℝ)) * ρ ^ t.val * (M : ℝ) ^ (T + 1)) :=
          Finset.sum_le_sum fun t _ => hterm t
        _ = Real.exp (lam * (a : ℝ)) * (M : ℝ) ^ (T + 1) * (∑ t : Fin (T + 1), ρ ^ t.val) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
        _ ≤ Real.exp (lam * (a : ℝ)) * (M : ℝ) ^ (T + 1) * (1 / (1 - ρ)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = (Real.exp (lam * (a : ℝ)) / (1 - ρ)) * (M : ℝ) ^ (T + 1) := by ring

private lemma algFilter_primePower {d p a : ℕ} (hd : 5 ≤ d) (hp : p.Prime) (ha : 1 ≤ a)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (L m : ℕ) (B : Fin m → Matrix (Fin d) (Fin d) ℤ), AlgFilter (p ^ a) L m B δ := by
  have hfam : ∃ (s M : ℕ) (A : Fin M → Matrix (Fin d) (Fin d) ℤ),
      1 ≤ s ∧ 0 < M ∧ (∀ i, IsOrthoSim (p ^ s) (A i)) ∧
      ∀ w : Fin d → ℤ, w ≠ 0 →
        (∀ i, -(s : ℤ) ≤ (vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - (s : ℤ) ∧
              (vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - (s : ℤ) ≤ (s : ℤ)) ∧
        (∑ i : Fin M, (((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - (s : ℤ) : ℤ) : ℝ)) ≤
          -(1 / (d : ℝ)) * (M : ℝ) := by
    by_cases hp2 : p = 2
    · subst hp2
      obtain ⟨M, A, hM, hsim, hdrift⟩ := one_step_family_two hd
      exact ⟨4, M, A, by decide, hM, hsim, hdrift⟩
    · obtain ⟨M, A, hM, hsim, hdrift⟩ := one_step_family_odd hd hp hp2
      exact ⟨2, M, A, by decide, hM, hsim, hdrift⟩
  obtain ⟨s, M, A, hs, hM, hA, hdrift⟩ := hfam
  let c : ℝ := 1 / (d : ℝ)
  let lam : ℝ := c / (2 * (s : ℝ) ^ 2)
  let ρ : ℝ := 1 - c ^ 2 / (4 * (s : ℝ) ^ 2)
  have hd_ge5 : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_le1 : c ≤ 1 / 5 := by
    dsimp [c]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hρ0 : 0 ≤ ρ := by
    dsimp [ρ]
    have h1 : c ^ 2 / (4 * (s : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    linarith
  have hρ1 : ρ < 1 := by
    dsimp [ρ]
    have : 0 < c ^ 2 / (4 * (s : ℝ) ^ 2) := by positivity
    linarith
  have hstep : ∀ w : Fin d → ℤ, w ≠ 0 →
      ∑ i : Fin M, Real.exp (lam * (((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - (s : ℤ) : ℤ) : ℝ)) ≤
        ρ * (M : ℝ) := by
    intro w hw
    obtain ⟨hb, hsum⟩ := hdrift w hw
    have hterm : ∀ i : Fin M,
        Real.exp (lam * (((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - (s : ℤ) : ℤ) : ℝ)) ≤
          1 + lam * (((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - (s : ℤ) : ℤ) : ℝ) +
          lam ^ 2 * (s : ℝ) ^ 2 := by
      intro i
      let Δ : ℝ := (((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - (s : ℤ) : ℤ) : ℝ)
      have hΔ : |Δ| ≤ (s : ℝ) := by
        rw [abs_le]
        have h1 : -(s : ℝ) ≤ Δ := by dsimp only [Δ]; exact_mod_cast (hb i).1
        have h2 : Δ ≤ (s : ℝ) := by dsimp only [Δ]; exact_mod_cast (hb i).2
        exact ⟨h1, h2⟩
      have hlamΔ : |lam * Δ| ≤ 1 := by
        rw [abs_mul, abs_of_pos hlam_pos]
        have h1 : lam * |Δ| ≤ lam * (s : ℝ) := mul_le_mul_of_nonneg_left hΔ hlam_pos.le
        have h2 : lam * (s : ℝ) ≤ 1 := by
          dsimp [lam]
          rw [div_mul_eq_mul_div, div_le_one (by positivity)]
          nlinarith
        exact h1.trans h2
      have hq := exp_le_quad hlamΔ
      have hsq : (lam * Δ) ^ 2 ≤ lam ^ 2 * (s : ℝ) ^ 2 := by
        rw [mul_pow]
        have : Δ ^ 2 ≤ (s : ℝ) ^ 2 := by nlinarith [abs_le.mp hΔ]
        exact mul_le_mul_of_nonneg_left this (sq_nonneg lam)
      linarith
    calc
      (∑ i : Fin M, Real.exp (lam * (((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - (s : ℤ) : ℤ) : ℝ)))
          ≤ ∑ i : Fin M, (1 + lam * (((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - (s : ℤ) : ℤ) : ℝ) +
              lam ^ 2 * (s : ℝ) ^ 2) := Finset.sum_le_sum fun i _ => hterm i
      _ = (M : ℝ) + lam * (∑ i : Fin M, (((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - (s : ℤ) : ℤ) : ℝ)) +
          lam ^ 2 * (s : ℝ) ^ 2 * (M : ℝ) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring
      _ ≤ (M : ℝ) + lam * (-c * (M : ℝ)) + lam ^ 2 * (s : ℝ) ^ 2 * (M : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hsum hlam_pos.le
        have h2 : -(1 / (d : ℝ)) * (M : ℝ) = -c * (M : ℝ) := rfl
        linarith
      _ = ρ * (M : ℝ) := by
        dsimp [ρ, lam]
        field_simp
        ring
  let C₀ : ℝ := Real.exp (lam * (a : ℝ)) / (1 - ρ)
  let T : ℕ := Nat.ceil (C₀ / δ) + 1
  have hT_pos : 0 < T := Nat.succ_pos _
  have hC₀_le : C₀ ≤ δ * (T : ℝ) := by
    have hceil : C₀ / δ ≤ (Nat.ceil (C₀ / δ) : ℝ) := Nat.le_ceil _
    have hT_ge : C₀ / δ ≤ (T : ℝ) := by
      have : (Nat.ceil (C₀ / δ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.le_succ _
      exact hceil.trans this
    linarith [(div_le_iff₀ hδ).mp hT_ge]
  let m : ℕ := T * M ^ T
  have hm_pos : 0 < m := Nat.mul_pos hT_pos (pow_pos hM T)
  let idxType := Fin T × (Fin T → Fin M)
  have hcard_idx : Fintype.card idxType = m := by
    simp [idxType, m, Fintype.card_prod, Fintype.card_fin]
  let eIdx : idxType ≃ Fin m := (Fintype.equivFin idxType).trans (finCongr hcard_idx)
  let B_idx : idxType → Matrix (Fin d) (Fin d) ℤ := fun ⟨t, f⟩ =>
    ((p : ℤ) ^ (s * (T - t.val))) • matProd A t.val (fun j => f ⟨j.val, by omega⟩)
  let B : Fin m → Matrix (Fin d) (Fin d) ℤ := fun i => B_idx (eIdx.symm i)
  refine ⟨p ^ (s * T), m, B, pow_pos hp.pos _, hm_pos, ?_, ?_, ?_⟩
  · intro r hr hd
    have hrp : r ∣ p := hr.dvd_of_dvd_pow hd
    have hreq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
    rw [hreq]
    exact dvd_pow_self p (by omega)
  · intro i
    rcases htf : eIdx.symm i with ⟨t, f⟩
    change IsOrthoSim (p ^ (s * T)) (B_idx (eIdx.symm i))
    rw [htf]
    dsimp only [B_idx]
    have h1 := (matProd_ortho hA t.val (fun j => f ⟨j.val, by omega⟩)).smul (p ^ (s * (T - t.val)))
    have hexp : p ^ (s * (T - t.val)) * p ^ (s * t.val) = p ^ (s * T) := by
      rw [← pow_add, ← mul_add]; congr 2; omega
    rw [hexp] at h1
    simpa only [Nat.cast_pow] using h1
  · intro w hw
    have hcond_eq : ∀ q : idxType,
        (DvdVec (((p ^ (s * T) : ℕ) : ℤ) ^ 2) ((B_idx q)ᵀ *ᵥ w) ∧
         ¬ DvdVec (((p ^ a : ℕ) : ℤ) * ((p ^ (s * T) : ℕ) : ℤ) ^ 2) ((B_idx q)ᵀ *ᵥ w)) ↔
        (((s * T : ℕ) : ℤ) ≤
          (vecVal p (iterVec A w q.1.val (fun j => q.2 ⟨j.val, by omega⟩)) : ℤ) - (s : ℤ) * (q.1.val : ℤ) ∧
         (vecVal p (iterVec A w q.1.val (fun j => q.2 ⟨j.val, by omega⟩)) : ℤ) - (s : ℤ) * (q.1.val : ℤ) <
          ((s * T : ℕ) : ℤ) + (a : ℤ)) := by
      rintro ⟨t, f⟩
      dsimp only [B_idx]
      have hvec : (((p : ℤ) ^ (s * (T - t.val))) • matProd A t.val (fun j => f ⟨j.val, by omega⟩))ᵀ *ᵥ w =
          ((p : ℤ) ^ (s * (T - t.val))) • iterVec A w t.val (fun j => f ⟨j.val, by omega⟩) := by
        rw [Matrix.transpose_smul, Matrix.smul_mulVec]; rfl
      rw [hvec]
      have hiter_ne : iterVec A w t.val (fun j => f ⟨j.val, by omega⟩) ≠ 0 :=
        (matProd_ortho hA t.val _).transpose_mulVec_ne_zero (pow_pos hp.pos _) hw
      have hp_pow_ne : ((p : ℤ) ^ (s * (T - t.val))) ≠ 0 :=
        pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)
      have hsmul_ne : ((p : ℤ) ^ (s * (T - t.val))) • iterVec A w t.val (fun j => f ⟨j.val, by omega⟩) ≠ 0 := by
        intro hz
        apply hiter_ne
        funext j
        have hj := congrFun hz j
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
        exact (mul_eq_zero.mp hj).resolve_left hp_pow_ne
      have hp2 : (((p ^ a : ℕ) : ℤ) * ((p ^ (s * T) : ℕ) : ℤ) ^ 2) = (p : ℤ) ^ (2 * (s * T) + a) := by
        push_cast; rw [← pow_mul, ← pow_add]; congr 1; ring
      have hp1 : (((p ^ (s * T) : ℕ) : ℤ) ^ 2) = (p : ℤ) ^ (2 * (s * T)) := by
        push_cast; rw [← pow_mul, mul_comm]
      rw [hp2, hp1, dvdVec_pow_iff hp hsmul_ne, dvdVec_pow_iff hp hsmul_ne,
        vecVal_smul_pow hp hiter_ne]
      have ht_le : t.val ≤ T := t.isLt.le
      have hsub_nat : s * (T - t.val) + s * t.val = s * T := by
        rw [← mul_add, Nat.sub_add_cancel ht_le]
      push_cast
      omega
    have hcard_eq : ((univ.filter fun i : Fin m =>
          DvdVec (((p ^ (s * T) : ℕ) : ℤ) ^ 2) ((B i)ᵀ *ᵥ w) ∧
          ¬ DvdVec (((p ^ a : ℕ) : ℤ) * ((p ^ (s * T) : ℕ) : ℤ) ^ 2) ((B i)ᵀ *ᵥ w)).card : ℝ) =
        hitSum (p := p) (s := s) (a := a) A T w ((s * T : ℕ) : ℤ) := by
      rw [← Finset.sum_boole]
      unfold hitSum
      rw [Finset.sum_comm]
      have h1 := Fintype.sum_equiv eIdx
        (fun q : idxType =>
          if ((s * T : ℕ) : ℤ) ≤
               (vecVal p (iterVec A w q.1.val (fun j => q.2 ⟨j.val, by omega⟩)) : ℤ) - (s : ℤ) * (q.1.val : ℤ) ∧
             (vecVal p (iterVec A w q.1.val (fun j => q.2 ⟨j.val, by omega⟩)) : ℤ) - (s : ℤ) * (q.1.val : ℤ) <
               ((s * T : ℕ) : ℤ) + (a : ℤ)
          then (1 : ℝ) else 0)
        (fun i : Fin m =>
          if DvdVec (((p ^ (s * T) : ℕ) : ℤ) ^ 2) ((B i)ᵀ *ᵥ w) ∧
             ¬ DvdVec (((p ^ a : ℕ) : ℤ) * ((p ^ (s * T) : ℕ) : ℤ) ^ 2) ((B i)ᵀ *ᵥ w)
          then (1 : ℝ) else 0)
        (fun q => by simp only [B, Equiv.symm_apply_apply, hcond_eq q])
      rw [← h1, Fintype.sum_prod_type]
    rw [hcard_eq]
    have hhit := hitSum_bound (p := p) (s := s) (a := a) hp hA hlam_pos hρ0 hρ1 hstep T w hw ((s * T : ℕ) : ℤ)
    calc
      hitSum (p := p) (s := s) (a := a) A T w ((s * T : ℕ) : ℤ)
          ≤ C₀ * (M : ℝ) ^ T := hhit
      _ ≤ (δ * (T : ℝ)) * (M : ℝ) ^ T := mul_le_mul_of_nonneg_right hC₀_le (by positivity)
      _ = δ * (m : ℝ) := by dsimp [m]; push_cast; ring

end Erdos704Filter

theorem OMA.solution : OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1.H1 := by
  intro d hd
  dsimp only
  intro q hq δ hδ
  obtain ⟨L, m, B, hF⟩ :=
    Erdos704Filter.algFilter_of_primePower
      (fun p a hp ha δ' hδ' => Erdos704Filter.algFilter_primePower hd hp ha hδ')
      q hq δ hδ
  obtain ⟨γ, hγ, hfilt⟩ := Erdos704Filter.filter_of_alg hq hδ hF
  refine ⟨L, m, B, γ, hF.1, hF.2.1, hγ, fun i => (hF.2.2.2.1 i).sim, hfilt⟩
