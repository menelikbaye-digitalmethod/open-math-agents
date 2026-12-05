import OMAStatements.S_mo_512850
import Mathlib

/-! Normalized columns of a tensor power of the projection off the constants give
small pairwise distortion and large displacement from every isometric copy. -/

noncomputable section
open Finset
open scoped BigOperators
namespace NearisometryProof

private noncomputable def sourceDist {ι : Type} [DecidableEq ι] (u v : Option ι) : ℝ :=
  match u, v with
  | none, none => 0
  | some _, none | none, some _ => 1
  | some i, some j => if i = j then 0 else Real.sqrt 2


private def dot {ι : Type} [Fintype ι] (x y : ι → ℝ) : ℝ := ∑ j, x j * y j

private lemma dot_symm {ι : Type} [Fintype ι] (x y : ι → ℝ) : dot x y = dot y x := by
  simp [dot, mul_comm]

private lemma squaredDist {ι : Type} [Fintype ι] (x y : ι → ℝ) :
    (OMA.S_mo_512850.distE x y)^2 = dot x x + dot y y - 2 * dot x y := by
  rw [OMA.S_mo_512850.distE, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The orthogonal projection off the constant vectors on a q-element space. -/
private def K {q : ℕ} (i j : Fin q) : ℝ := (if i = j then 1 else 0) - (q:ℝ)⁻¹
private def A (q : ℕ) : ℝ := 1 - (q : ℝ)⁻¹
private def P {q t : ℕ} (i j : Fin t → Fin q) : ℝ := ∏ s, K (i s) (j s)

private lemma ksum {q : ℕ} (hq : 0 < q) (i : Fin q) : ∑ j, K i j = 0 := by
  simp [K, Finset.sum_sub_distrib, ne_of_gt hq]

private lemma kprod {q : ℕ} (hq : 0 < q) (i j : Fin q) :
    ∑ k, K i k * K j k = K i j := by
  classical
  calc
    _ = ∑ k : Fin q, ((if j = k then K i k else 0) - K i k * (q:ℝ)⁻¹) := by
      apply Finset.sum_congr rfl
      intro k _
      change K i k * ((if j = k then 1 else 0) - (q:ℝ)⁻¹) = _
      rw [mul_sub]
      split_ifs <;> ring
    _ = _ := by simp [Finset.sum_sub_distrib, ← Finset.sum_mul, ksum hq]

private lemma psymm {q t : ℕ} (i j : Fin t → Fin q) : P i j = P j i := by
  simp only [P, K, eq_comm]

private lemma pdot {q t : ℕ} (hq : 0 < q) (i j : Fin t → Fin q) :
    dot (P i) (P j) = P i j := by
  classical
  simp only [dot, P, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun k (v : Fin q) => K (i k) v * K (j k) v)]
  simp only [kprod hq]

private lemma pdiag {q t : ℕ} (i : Fin t → Fin q) : P i i = (A q)^t := by
  simp [P, K, A]

private lemma psum {q t : ℕ} (hq : 0 < q) (ht : 0 < t) (i : Fin t → Fin q) :
    ∑ j, P i j = 0 := by
  classical
  simp only [P]
  rw [← Fintype.prod_sum (fun k (v : Fin q) => K (i k) v)]
  simp [ksum hq, ne_of_gt ht]

private lemma poff {q t : ℕ} {η : ℝ} (ha : 0 ≤ A q) 
    (h1 : (q:ℝ)⁻¹ ≤ A q) (hη : (q:ℝ)⁻¹ ≤ A q * η)
    {i j : Fin t → Fin q} (hij : i ≠ j) :
    |P i j| ≤ A q ^ t * η := by
  classical
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hij
  have hka (s : Fin t) : |K (i s) (j s)| ≤ A q := by
    by_cases hs : i s = j s
    · change |(if i s = j s then 1 else 0) - (q:ℝ)⁻¹| ≤ A q
      rw [if_pos hs]; exact (abs_of_nonneg ha).le
    · simpa [K, hs, abs_of_nonneg (show 0 ≤ (q:ℝ)⁻¹ by positivity)] using h1
  have hk' : |K (i k) (j k)| ≤ A q * η := by
    simpa [K, hk, abs_of_nonneg (show 0 ≤ (q:ℝ)⁻¹ by positivity)] using hη
  rw [P, Finset.abs_prod]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
  calc
    _ ≤ (∏ _s ∈ (Finset.univ.erase k), A q) * (A q * η) := by
      exact mul_le_mul (Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun s _ => hka s)) hk'
        (abs_nonneg _) (Finset.prod_nonneg (fun _ _ => ha))
    _ = A q ^ t * η := by
      rw [← mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
      simp

private lemma dadd {ι : Type} [Fintype ι] (x y z : ι → ℝ) :
    dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]
private lemma dsub {ι : Type} [Fintype ι] (x y z : ι → ℝ) :
    dot (x - y) z = dot x z - dot y z := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]
private lemma dscl {ι : Type} [Fintype ι] (a : ℝ) (x y : ι → ℝ) :
    dot (a • x) y = a * dot x y := by
  simp [dot, Finset.mul_sum, mul_assoc]
private lemma dsum {ι κ : Type} [Fintype ι] [Fintype κ] (x : κ → ι → ℝ) (y : ι → ℝ) :
    dot (∑ k, x k) y = ∑ k, dot (x k) y := by
  simp only [dot, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm
private lemma dsumR {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → ℝ) (y : κ → ι → ℝ) :
    dot x (∑ k, y k) = ∑ k, dot x (y k) := by
  rw [dot_symm, dsum]; apply Finset.sum_congr rfl; intro _ _; apply dot_symm
private lemma dsclR {ι : Type} [Fintype ι] (a : ℝ) (x y : ι → ℝ) :
    dot x (a • y) = a * dot x y := by rw [dot_symm, dscl, dot_symm]
private lemma dnonneg {ι : Type} [Fintype ι] (x : ι → ℝ) : 0 ≤ dot x x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _
private lemma dot_zeroL {ι : Type} [Fintype ι] (x : ι → ℝ) : dot 0 x = 0 := by simp [dot]
private lemma daddR {ι : Type} [Fintype ι] (x y z : ι → ℝ) :
    dot x (y+z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]
private lemma dsubR {ι : Type} [Fintype ι] (x y z : ι → ℝ) :
    dot x (y-z) = dot x y - dot x z := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

/-- Correlation with any orthonormal frame is bounded by the trace of P. -/
private lemma correlation {q t : ℕ} (hq : 0 < q)
    (a : (Fin t → Fin q) → (Fin t → Fin q) → ℝ)
    (orth : ∀ i j, dot (a i) (a j) = if i = j then 1 else 0) :
    ∑ i, dot (P i) (a i) ≤ Fintype.card (Fin t → Fin q) * (A q)^t := by
  classical
  let b (k : Fin t → Fin q) := ∑ i, P k i • a i
  have bn (k) : dot (b k) (b k) = (A q)^t := by
    simp only [b, dsum, dscl, dsumR, dsclR, orth]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact (pdot hq k k).trans (pdiag k)
  have repr (i : Fin t → Fin q) : ∑ k, P k i • P k = P i := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      _ = dot (P i) (P j) := Finset.sum_congr rfl fun k _ => by rw [psymm k i, psymm k j]
      _ = _ := pdot hq i j
  have ident : ∑ k, dot (P k) (b k) = ∑ i, dot (P i) (a i) := by
    simp only [b, dsumR, dsclR]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    conv_rhs => rw [← repr i]
    simp only [dsum, dscl]
  rw [← ident]
  calc
    _ ≤ ∑ k : Fin t → Fin q, (A q)^t := by
      apply Finset.sum_le_sum
      intro k _
      have h := dnonneg (P k - b k)
      rw [dsub, dsubR, dsubR, dot_symm (b k) (P k), pdot hq, pdiag, bn] at h
      linarith
    _ = _ := by simp

/-- Translation can remove at most one unit of total squared norm from a frame. -/
private lemma translateEnergy {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → ι → ℝ) (hcard : 0 < Fintype.card ι)
    (orth : ∀ i j, dot (a i) (a j) = if i = j then 1 else 0) (v : ι → ℝ) :
    (Fintype.card ι : ℝ) - 1 ≤ ∑ i, dot (a i + v) (a i + v) := by
  classical
  let N : ℝ := Fintype.card ι
  let s := ∑ i, a i
  have hs : dot s s = N := by simp [s, dsum, dsumR, orth, N]
  have h := dnonneg (s + N • v)
  simp only [dadd, daddR, dsclR, dscl, dot_symm v s, hs] at h
  have hav : ∑ i, dot (a i) v = dot s v := (dsum a v).symm
  have he : ∑ i, dot (a i + v) (a i + v) =
      N + (dot s v + dot s v) + N * dot v v := by
    simp only [dadd, daddR, orth, if_true, dot_symm v (a _),
      Finset.sum_add_distrib, hav, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, N]
    ring
  rw [he]
  change N - 1 ≤ _
  have hp : 0 < N := Nat.cast_pos.mpr hcard
  apply (mul_le_mul_iff_right₀ hp).mp
  nlinarith

open OMA.S_mo_512850

private lemma orthoOfIso {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : Option ι → ι → ℝ) (hg : ∀ u v, distE (g u) (g v) = sourceDist u v) :
    ∀ i j, dot (g (some i) - g none) (g (some j) - g none) =
      if i = j then 1 else 0 := by
  intro i j
  have hnorm (k : ι) : dot (g (some k) - g none) (g (some k) - g none) = 1 := by
    have h := squaredDist (g (some k)) (g none)
    rw [hg] at h
    simp only [sourceDist, one_pow] at h
    rw [dsub, dsubR, dsubR, dot_symm (g none) (g (some k))]
    linarith
  by_cases hij : i = j
  · subst j; simpa using hnorm i
  rw [if_neg hij]
  have hh := squaredDist (g (some i) - g none) (g (some j) - g none)
  have eqd : distE (g (some i) - g none) (g (some j) - g none) =
    distE (g (some i)) (g (some j)) := by
    simp only [distE, Pi.sub_apply, sub_sub_sub_cancel_right]
  rw [eqd, hg, hnorm, hnorm] at hh
  simp [sourceDist,hij] at hh
  linarith

private def images {q t : ℕ} (r : ℝ) (u : Option (Fin t → Fin q)) : (Fin t → Fin q) → ℝ :=
  match u with
  | none => 0
  | some i => r⁻¹ • P i

private lemma imageGram {q t : ℕ} (hq : 0 < q) {r : ℝ} (hr : 0 < r) (_hr2 : r^2 = (A q)^t)
    (i j : Fin t → Fin q) :
    dot (images r (some i)) (images r (some j)) = P i j / r^2 := by
  rw [images, images, dscl, dsclR, pdot hq]
  field_simp

private lemma imageNorm {q t : ℕ} (hq : 0 < q) {r : ℝ} (hr : 0 < r) (hr2 : r^2 = (A q)^t)
    (i : Fin t → Fin q) : dot (images r (some i)) (images r (some i)) = 1 := by
  rw [imageGram hq hr hr2, pdiag, ← hr2, div_self (by positivity)]

private lemma totalZero {q t : ℕ} (hq : 0 < q) (ht : 0 < t) (r : ℝ) :
    ∑ i : Fin t → Fin q, images r (some i) = 0 := by
  funext j
  simp only [images, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Pi.zero_apply]
  have h : ∑ i, P i j = ∑ i, P j i := Finset.sum_congr rfl fun i _ => psymm i j
  rw [h, psum hq ht, mul_zero]

private lemma tol_of_sq {d ε : ℝ} (hd : 0 ≤ d) (he : 0 < ε)
    (hs : |d^2 - 2| ≤ 2*ε) : |d - Real.sqrt 2| ≤ ε*Real.sqrt 2 := by
  have hr := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h : |d - Real.sqrt 2| * Real.sqrt 2 ≤ |d^2 - 2| := by
    calc
      _ ≤ |d - Real.sqrt 2| * (d + Real.sqrt 2) := by gcongr; linarith
      _ = |(d - Real.sqrt 2)*(d + Real.sqrt 2)| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ d + Real.sqrt 2)]
      _ = _ := by congr 1; nlinarith
  apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2))).mp
  nlinarith [abs_nonneg (d - Real.sqrt 2), mul_assoc ε (Real.sqrt 2) (Real.sqrt 2)]

private lemma near {q t : ℕ} {ε r : ℝ} (hq : 0 < q) (he : 0 < ε) (hr : 0 < r)
    (hr2 : r^2 = (A q)^t) (ha : 0 ≤ A q)
    (h1 : (q:ℝ)⁻¹ ≤ A q) (hη : (q:ℝ)⁻¹ ≤ A q * ε)
    (u v : Option (Fin t → Fin q)) :
    |distE (images r u) (images r v) - sourceDist u v| ≤ ε * Real.sqrt 2 := by
  have nh (i : Fin t → Fin q) := imageNorm hq hr hr2 i
  have nn (x y : (Fin t → Fin q) → ℝ) : 0 ≤ distE x y := Real.sqrt_nonneg _
  cases u with
  | none =>
    cases v with
    | none => simp [images, distE, sourceDist]; positivity
    | some j =>
      have h := squaredDist (images r (none : Option (Fin t → Fin q))) (images r (some j))
      rw [nh] at h
      change (_:ℝ)^2 = dot 0 0 + 1 - 2 * dot 0 _ at h
      rw [dot_zeroL, dot_zeroL] at h
      have h' := nn (images r (none : Option (Fin t → Fin q))) (images r (some j))
      have : distE (images r (none : Option (Fin t → Fin q))) (images r (some j)) = 1 := by nlinarith
      simp [this,sourceDist]; positivity
  | some i =>
    cases v with
    | none =>
      have h := squaredDist (images r (some i)) (images r (none : Option (Fin t → Fin q)))
      rw [nh] at h
      change (_:ℝ)^2 = 1 + dot 0 0 - 2 * dot _ 0 at h
      rw [dot_zeroL, dot_symm _ 0, dot_zeroL] at h
      have h' := nn (images r (some i)) (images r (none : Option (Fin t → Fin q)))
      have : distE (images r (some i)) (images r (none : Option (Fin t → Fin q))) = 1 := by nlinarith
      simp [this,sourceDist]; positivity
    | some j =>
      by_cases hij : i = j
      · subst j; simp [sourceDist,distE]; positivity
      simp only [sourceDist, if_neg hij]
      apply tol_of_sq (nn _ _) he
      have hd := squaredDist (images r (some i)) (images r (some j))
      rw [nh, nh, imageGram hq hr hr2] at hd
      have hm := poff ha h1 hη hij
      rw [← hr2] at hm
      have hdiv : |P i j / r^2| ≤ ε := by
        rw [abs_div, abs_of_pos (sq_pos_of_pos hr), div_le_iff₀ (sq_pos_of_pos hr)]
        linarith
      rw [hd]
      have h' : 1+1-2*(P i j/r^2)-2 = -(2*(P i j/r^2)) := by ring
      rw [h',abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      linarith

private lemma far {q t : ℕ} {c r : ℝ} (hq : 0 < q) (ht : 0 < t) (hr : 0 < r)
    (hr2 : r^2 = (A q)^t)
    (hN : 0 < Fintype.card (Fin t → Fin q))
    (hgap : (Fintype.card (Fin t → Fin q) : ℝ)⁻¹ + 2*r < 2*(1-c^2))
    (g : Option (Fin t → Fin q) → (Fin t → Fin q) → ℝ)
    (hg : ∀ u v, distE (g u) (g v) = sourceDist u v) :
    ∃ u, c * Real.sqrt 2 < distE (images r u) (g u) := by
  classical
  let ι := Fin t → Fin q
  let a (i : ι) := g (some i) - g none
  let F (i : ι) := images r (some i)
  let N : ℝ := Fintype.card ι
  have hN' : 0 < N := Nat.cast_pos.mpr hN
  have hor : ∀ i j, dot (a i) (a j) = if i = j then 1 else 0 := orthoOfIso g hg
  have corr := correlation hq a hor
  have hac : ∑ i, dot (F i) (a i) ≤ N*r := by
    simp only [F, images, dscl, ← Finset.mul_sum]
    calc
      _ ≤ r⁻¹ * (N*(A q)^t) := mul_le_mul_of_nonneg_left corr (by positivity)
      _ = _ := by rw [← hr2]; field_simp
  have hz : ∑ i, dot (F i) (g none) = 0 := by
    rw [← dsum, show ∑ i, F i = 0 from totalZero hq ht r, dot_zeroL]
  have hcross : ∑ i : ι, dot (F i) (g (some i)) ≤ N*r := by
    calc
      _ = ∑ i, dot (F i) (a i + g none) := by simp [a]
      _ = ∑ i, dot (F i) (a i) := by simp only [daddR,Finset.sum_add_distrib,hz,add_zero]
      _ ≤ _ := hac
  have energy := translateEnergy a hN hor (g none)
  simp only [a, sub_add_cancel] at energy
  have hnorm (i : ι) : dot (F i) (F i) = 1 := imageNorm hq hr hr2 i
  by_contra! hsmall
  have hu : ∑ i : ι, (distE (F i) (g (some i)))^2 ≤ N * (2*c^2) := by
    calc
      _ ≤ ∑ _i : ι, (c*Real.sqrt 2)^2 := by
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hsmall (some i)) 2
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N,mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring
  simp only [squaredDist, hnorm,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hu
  change N + _ - 2 * _ ≤ _ at hu
  change N - 1 ≤ _ at energy
  change N⁻¹ + 2*r < _ at hgap
  have hg' := mul_lt_mul_of_pos_left hgap hN'
  rw [mul_add, mul_inv_cancel₀ hN'.ne'] at hg'
  linarith

end NearisometryProof
open NearisometryProof OMA.S_mo_512850
open Filter Topology

private theorem hardExamples : ∀ (ε c : ℝ), 0 < ε → ε < 1 → 0 ≤ c → c < 1 →
    ∃ (ι : Type) (_hf : Fintype ι) (_hd : DecidableEq ι),
      2 ≤ Fintype.card ι ∧ ∃ f : Option ι → ι → ℝ, f none = 0 ∧
        (∀ u v, |distE (f u) (f v) - sourceDist u v| ≤ ε * Real.sqrt 2) ∧
        ∀ g : Option ι → ι → ℝ,
          (∀ u v, distE (g u) (g v) = sourceDist u v) →
          ∃ u, c * Real.sqrt 2 < distE (f u) (g u) := by
  intro ε c he he1 hc hc1
  obtain ⟨q, hqε⟩ := exists_nat_gt (2/ε + 2)
  have h2 : 2 ≤ q := by
    have h' : (2:ℝ) < q := lt_trans (by linarith [show 0 < (2:ℝ)/ε by positivity]) hqε
    exact_mod_cast h'.le
  have hq : 0 < q := by omega
  have hqr : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hh : (q:ℝ)⁻¹ ≤ 1/2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hqr (by norm_num)]; simpa using (show (2:ℝ) ≤ (q:ℝ) by exact_mod_cast h2)
  have hA : 0 < A q := by dsimp [A]; linarith
  have hAl : A q < 1 := by dsimp [A]; linarith [inv_pos.mpr hqr]
  have hη : (q:ℝ)⁻¹ ≤ A q * ε := by
    have invsmall : (q:ℝ)⁻¹ < ε/2 := by
      rw [inv_eq_one_div,div_lt_div_iff₀ hqr (by norm_num)]
      have haux : 2/ε < (q:ℝ) := by linarith
      have := (div_lt_iff₀ he).mp haux
      linarith
    dsimp [A]
    nlinarith [mul_le_mul_of_nonneg_right hh he.le]
  have one_le : (q:ℝ)⁻¹ ≤ A q := by dsimp [A]; linarith
  have hqinv : (q:ℝ)⁻¹ < 1 := by linarith
  have ht1 := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr hqr).le hqinv
  have ht2 := (tendsto_pow_atTop_nhds_zero_of_lt_one hA.le hAl).sqrt
  have hlim : Tendsto (fun t : ℕ => ((q:ℝ)⁻¹)^t + 2 * Real.sqrt ((A q)^t)) atTop (𝓝 0) := by
    simpa using ht1.add (ht2.const_mul 2)
  have hcap : 0 < 2*(1-c^2) := by nlinarith [mul_pos (sub_pos.mpr hc1) (show 0 < 1+c by linarith)]
  obtain ⟨t, hgap, ht⟩ := ((hlim.eventually_lt_const hcap).and (Filter.eventually_gt_atTop 0)).exists
  let ι := Fin t → Fin q
  let r := Real.sqrt ((A q)^t)
  have hr : 0 < r := Real.sqrt_pos.mpr (pow_pos hA _)
  have hr2 : r^2 = (A q)^t := Real.sq_sqrt (pow_pos hA t).le
  have card : Fintype.card ι = q^t := by simp [ι]
  have hcard : 2 ≤ Fintype.card ι := by
    rw [card]
    exact le_trans h2 (Nat.le_self_pow (by omega) q)
  refine ⟨ι, inferInstance, inferInstance, hcard, images r, rfl,
    near hq he hr hr2 hA.le one_le hη, ?_⟩
  intro g hg
  apply far hq ht hr hr2 (by omega : 0 < Fintype.card ι) _ g hg
  change (Fintype.card ι : ℝ)⁻¹ + 2*r < _
  simpa [card, Nat.cast_pow, inv_pow, r] using hgap


private def basisPoints {ι : Type} [DecidableEq ι] (u : Option ι) : ι → ℝ :=
  match u with
  | none => 0
  | some i => fun j => if i = j then 1 else 0

private lemma basisDist {ι : Type} [Fintype ι] [DecidableEq ι] (u v : Option ι) :
    distE (basisPoints u) (basisPoints v) = sourceDist u v := by
  classical
  have d (i j : ι) : dot (basisPoints (some i)) (basisPoints (some j)) =
      if i = j then 1 else 0 := by
    simp [dot, basisPoints]
  have h := squaredDist (basisPoints u) (basisPoints v)
  have hn : 0 ≤ distE (basisPoints u) (basisPoints v) := Real.sqrt_nonneg _
  cases u with
  | none =>
    cases v with
    | none => simp [sourceDist, distE]
    | some j =>
      change (_:ℝ)^2 = dot 0 0 + _ - 2 * dot 0 _ at h
      rw [dot_zeroL, d, if_pos rfl, dot_zeroL] at h
      change _ = 1; nlinarith
  | some i =>
    cases v with
    | none =>
      change (_:ℝ)^2 = _ + dot 0 0 - 2 * dot _ 0 at h
      rw [dot_zeroL, d, if_pos rfl, dot_symm _ 0, dot_zeroL] at h
      change _ = 1; nlinarith
    | some j =>
      rw [d, d, d, if_pos rfl, if_pos rfl] at h
      by_cases hij : i = j
      · subst j; simp [sourceDist,distE]
      · rw [if_neg hij] at h; simp only [sourceDist, if_neg hij]
        exact (Real.sqrt_sq hn) ▸ congrArg Real.sqrt (show _ = 2 by nlinarith [h])

private lemma basisInjective {ι : Type} [DecidableEq ι] : Function.Injective (@basisPoints ι _) := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j => simpa [basisPoints] using congrFun hab j
  | some i =>
    cases b with
    | none => simpa [basisPoints] using congrFun hab i
    | some j =>
      by_contra hn
      have hne : i ≠ j := by simpa using hn
      simpa [basisPoints, Ne.symm hne] using congrFun hab i

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512850.main) := by
  rintro ⟨ε,c,he,he1,hc,hc1,h⟩
  obtain ⟨ι,hf,hd,hcard,f,hf0,hnear,hfar⟩ := hardExamples ε c he he1 hc hc1
  have bound (u v : Option ι) : sourceDist u v ≤ Real.sqrt 2 := by
    have hr := Real.sqrt_nonneg (2:ℝ)
    have hr2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    cases u <;> cases v <;> simp [sourceDist] <;> split_ifs <;> nlinarith
  have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  have diam : IsLUB {d : ℝ | ∃ u v : Option ι, distE (basisPoints u) (basisPoints v) = d} (Real.sqrt 2) := by
    constructor
    · rintro _ ⟨u,v,rfl⟩; rw [basisDist]; apply bound
    · intro z hz
      apply hz
      exact ⟨some i,some j, by simp [basisDist,sourceDist,hij]⟩
  obtain ⟨g,hg,hclose⟩ := h ι (Option ι) none basisPoints f (Real.sqrt 2) basisInjective rfl
    hf0 (by positivity) diam (by simpa only [basisDist] using hnear)
  obtain ⟨u,hu⟩ := hfar g (by simpa only [basisDist] using hg)
  exact (not_lt_of_ge (hclose u)) hu
