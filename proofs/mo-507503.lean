import OMAStatements.S_mo_507503

namespace MO507503

open scoped BigOperators

abbrev PlaneVec := Fin 5 → ℝ

def dot {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ i, u i * v i

def qnorm {n : ℕ} (u : Fin n → ℝ) : ℝ := ∑ i, u i ^ 2

theorem qnorm_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ qnorm u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem cs {n : ℕ} (u v : Fin n → ℝ) :
    dot u v ^ 2 ≤ qnorm u * qnorm v :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

def skew (v : PlaneVec) : PlaneVec :=
  ![v 1 + v 2 + v 3 + v 4,
    -v 0 + v 2 + v 3 + v 4,
    -v 0 - v 1 + v 3 + v 4,
    -v 0 - v 1 - v 2 + v 4,
    -v 0 - v 1 - v 2 - v 3]

def kernel : PlaneVec := ![1, -1, 1, -1, 1]

def adj (v : PlaneVec) : PlaneVec := fun i => -skew (skew v) i

noncomputable def bound : ℝ := 5 + 2 * Real.sqrt 5

theorem bound_nonneg : 0 ≤ bound := by unfold bound; positivity

theorem sq_norm_skew (v : PlaneVec) : qnorm (skew v) ≤ bound * qnorm v := by
  let w : PlaneVec := fun i => bound * v i - adj v i
  have hroot : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hb : bound ^ 2 - 10 * bound + 5 = 0 := by unfold bound; nlinarith
  have hb' : 5 ≤ bound ^ 2 := by
    have hh : 5 ≤ bound := by unfold bound; linarith [Real.sqrt_nonneg (5 : ℝ)]
    nlinarith [sq_nonneg (bound - 5)]
  have hscalar : 0 < 2 * bound - 10 := by
    unfold bound
    have hh : 0 < Real.sqrt (5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    linarith
  have hker : qnorm kernel = 5 := by norm_num [qnorm, kernel, Fin.sum_univ_succ]
  have hkw : dot kernel w = bound * dot kernel v := by
    simp [w, dot, kernel, adj, skew, Fin.sum_univ_succ]
    ring
  have hww : qnorm w =
      (2 * bound - 10) * (bound * qnorm v - qnorm (skew v))
        + dot kernel v ^ 2 - (bound ^ 2 - 10 * bound + 5) * qnorm v := by
    simp [w, qnorm, dot, kernel, adj, skew, Fin.sum_univ_succ]
    ring
  have hh := cs kernel w
  rw [hkw, hker, mul_pow] at hh
  have hnon := mul_nonneg (sub_nonneg.mpr hb') (sq_nonneg (dot kernel v))
  have hineq : dot kernel v ^ 2 ≤ qnorm w := by nlinarith
  rw [hww, hb, zero_mul, sub_zero] at hineq
  have hprod : 0 ≤ (2 * bound - 10) * (bound * qnorm v - qnorm (skew v)) := by
    linarith
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod hscalar)

def wedge {n : ℕ} (u v : Fin n → ℝ) (i j : Fin n) : ℝ :=
  u i * v j - u j * v i

def pairSum (F : Fin 5 → Fin 5 → ℝ) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5, if i < j then F i j else 0

theorem allPairs_eq (F : Fin 5 → Fin 5 → ℝ) (hs : ∀ i j, F i j = F j i)
    (hz : ∀ i, F i i = 0) : (∑ i, ∑ j, F i j) = 2 * pairSum F := by
  simp only [pairSum, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, hz]
  norm_num [Fin.lt_def]
  simp only [show Fin.succ (2 : Fin 4) = (3 : Fin 5) from rfl,
    show (Fin.succ (2 : Fin 3)).succ = (4 : Fin 5) from rfl]
  rw [hs 1 0, hs 2 0, hs 2 1, hs 3 0, hs 3 1, hs 3 2,
    hs 4 0, hs 4 1, hs 4 2, hs 4 3]
  ring

theorem pairSum_perm (F : Fin 5 → Fin 5 → ℝ) (hs : ∀ i j, F i j = F j i)
    (hz : ∀ i, F i i = 0) (p : Equiv.Perm (Fin 5)) :
    pairSum (fun i j => F (p i) (p j)) = pairSum F := by
  have hp := allPairs_eq (fun i j => F (p i) (p j)) (fun i j => hs _ _) (fun i => hz _)
  have hf := allPairs_eq F hs hz
  have heq : (∑ i, ∑ j, F (p i) (p j)) = ∑ i, ∑ j, F i j := by
    calc
      _ = ∑ i, ∑ j, F (p i) j := Finset.sum_congr rfl fun i _ => Equiv.sum_comp p (F (p i))
      _ = _ := Equiv.sum_comp p (fun i => ∑ j, F i j)
  linarith

theorem lagrange_plane (u v : PlaneVec) :
    pairSum (fun i j => wedge u v i j ^ 2) = qnorm u * qnorm v - dot u v ^ 2 := by
  simp only [pairSum, wedge, qnorm, dot, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  norm_num [Fin.lt_def]
  ring

theorem sum_wedge_eq (u v : PlaneVec) :
    pairSum (wedge u v) = dot u (skew v) := by
  simp only [pairSum, wedge, dot, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  norm_num [Fin.lt_def]
  simp only [show Fin.succ (2 : Fin 4) = (3 : Fin 5) from rfl,
    show (Fin.succ (2 : Fin 3)).succ = (4 : Fin 5) from rfl]
  change _ = u 0 * (v 1 + v 2 + v 3 + v 4) + (u 1 * (-v 0 + v 2 + v 3 + v 4) +
      (u 2 * (-v 0 - v 1 + v 3 + v 4) + (u 3 * (-v 0 - v 1 - v 2 + v 4) +
        u 4 * (-v 0 - v 1 - v 2 - v 3))))
  ring

theorem signed_plane (u v : PlaneVec) :
    pairSum (wedge u v) ^ 2 ≤ bound * pairSum (fun i j => wedge u v i j ^ 2) := by
  by_cases he : qnorm u = 0
  · have hu (i : Fin 5) : u i = 0 := by
      have h := Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
      change u i ^ 2 ≤ qnorm u at h
      nlinarith [sq_nonneg (u i)]
    simp [pairSum, wedge, hu]
  let c : ℝ := dot u v / qnorm u
  let z : PlaneVec := fun i => v i - c * u i
  have hz (i j : Fin 5) : wedge u z i j = wedge u v i j := by
    simp only [z, wedge]
    ring
  have hdot : dot u z = 0 := by
    unfold dot
    simp only [z, mul_sub, Finset.sum_sub_distrib]
    have hfactor : (∑ i : Fin 5, u i * (c * u i)) = c * qnorm u := by
      rw [qnorm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hfactor]
    change dot u v - c * qnorm u = 0
    dsimp [c]
    rw [div_mul_cancel₀ _ he, sub_self]
  have hcs := cs u (skew z)
  have h := mul_le_mul_of_nonneg_left (sq_norm_skew z) (qnorm_nonneg u)
  rw [← sum_wedge_eq] at hcs
  have hzz : wedge u z = wedge u v := funext fun i => funext fun j => hz i j
  rw [hzz] at hcs
  have hl := lagrange_plane u z
  simp only [hzz, hdot, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hl
  rw [hl]
  exact hcs.trans (by simpa [mul_left_comm] using h)

set_option maxHeartbeats 600000 in
theorem abs_plane (u v : PlaneVec) :
    pairSum (fun i j => |wedge u v i j|) ^ 2 ≤
      bound * pairSum (fun i j => wedge u v i j ^ 2) := by
  let sign : Fin 5 → ℝ := fun i =>
    if u i < 0 ∨ (u i = 0 ∧ v i < 0) then -1 else 1
  let a : PlaneVec := fun i => sign i * u i
  let b : PlaneVec := fun i => sign i * v i
  have ha (i : Fin 5) : 0 ≤ a i := by
    by_cases hi : u i < 0
    · simp [a, sign, hi, hi.le]
    · have hh : 0 ≤ u i := le_of_not_gt hi
      by_cases hz : u i = 0
      · simp [a, hz]
      · simpa [a, sign, hi, hz] using hh
  have hb (i : Fin 5) (hi : a i = 0) : 0 ≤ b i := by
    have hne : sign i ≠ 0 := by unfold sign; split <;> norm_num
    have hu : u i = 0 := (mul_eq_zero.mp hi).resolve_left hne
    by_cases hv : v i < 0
    · simp [b, sign, hu, hv, hv.le]
    · simpa [b, sign, hu, hv] using le_of_not_gt hv
  let slope : Fin 5 → WithTop ℝ := fun i =>
    if a i = 0 then ⊤ else (↑(b i / a i) : WithTop ℝ)
  let p := Tuple.sort slope
  have hmono : Monotone (slope ∘ p) := Tuple.monotone_sort slope
  have hord (i j : Fin 5) (hij : i < j) : 0 ≤ wedge (a ∘ p) (b ∘ p) i j := by
    have hkey : slope (p i) ≤ slope (p j) := hmono hij.le
    simp only [wedge, Function.comp_apply]
    by_cases hj : a (p j) = 0
    · simpa [hj] using mul_nonneg (ha (p i)) (hb (p j) hj)
    · by_cases hi : a (p i) = 0
      · simp [slope, hi, hj] at hkey
      · have hbi := lt_of_le_of_ne (ha (p i)) (Ne.symm hi)
        have hbj := lt_of_le_of_ne (ha (p j)) (Ne.symm hj)
        simp only [slope, hi, hj, if_false, WithTop.coe_le_coe] at hkey
        have hcross := (div_le_div_iff₀ hbi hbj).mp hkey
        exact sub_nonneg.mpr (by
          simpa only [mul_comm (b (p i)), mul_comm (b (p j))] using hcross)
  have hflip (i j : Fin 5) : wedge a b i j = sign i * sign j * wedge u v i j := by
    simp only [wedge, a, b]
    ring
  have habs (i : Fin 5) : |sign i| = 1 := by
    unfold sign
    split <;> norm_num
  have hsq (i : Fin 5) : sign i ^ 2 = 1 := by
    unfold sign
    split <;> norm_num
  have hsym (i j : Fin 5) : wedge u v i j = -wedge u v j i := by
    unfold wedge
    ring
  have hsym_abs (i j : Fin 5) : |wedge u v i j| = |wedge u v j i| := by
    rw [hsym i j, abs_neg]
  have hsym_sq (i j : Fin 5) : wedge u v i j ^ 2 = wedge u v j i ^ 2 := by
    rw [hsym i j, neg_sq]
  have hz (i : Fin 5) : wedge u v i i = 0 := by simp [wedge]
  have hL : pairSum (wedge (a ∘ p) (b ∘ p)) =
      pairSum (fun i j => |wedge u v i j|) := by
    calc
      _ = pairSum (fun i j => |wedge u v (p i) (p j)|) := by
        unfold pairSum
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : i < j
        · have hh := abs_of_nonneg (hord i j hij)
          change |wedge a b (p i) (p j)| = wedge a b (p i) (p j) at hh
          rw [if_pos hij, if_pos hij]
          change wedge a b (p i) (p j) = |wedge u v (p i) (p j)|
          calc
            _ = |wedge a b (p i) (p j)| := hh.symm
            _ = _ := by simp only [hflip, abs_mul, habs, one_mul]
        · simp [hij]
      _ = _ := pairSum_perm _ hsym_abs (by simp [hz]) p
  have hR : pairSum (fun i j => wedge (a ∘ p) (b ∘ p) i j ^ 2) =
      pairSum (fun i j => wedge u v i j ^ 2) := by
    calc
      _ = pairSum (fun i j => wedge u v (p i) (p j) ^ 2) := by
        have hall (i j : Fin 5) :
            wedge (a ∘ p) (b ∘ p) i j ^ 2 = wedge u v (p i) (p j) ^ 2 := by
          change wedge a b (p i) (p j) ^ 2 = _
          simp only [hflip, mul_pow, hsq, one_mul]
        simp only [hall]
      _ = _ := pairSum_perm _ hsym_sq (by simp [hz]) p
  simpa only [hL, hR] using signed_plane (a ∘ p) (b ∘ p)

end MO507503

namespace MO507503

open scoped BigOperators

abbrev Vec3 := Fin 3 → ℝ
abbrev Cloud := Fin 6 → Vec3

def det3 (x y z : Vec3) : ℝ :=
  x 0 * (y 1 * z 2 - y 2 * z 1) -
  x 1 * (y 0 * z 2 - y 2 * z 0) +
  x 2 * (y 0 * z 1 - y 1 * z 0)

theorem det3_eq (x y z : Vec3) :
    Matrix.det (Matrix.of ![x, y, z]) = det3 x y z := by
  rw [Matrix.det_fin_three]
  change x 0 * y 1 * z 2 - x 0 * y 2 * z 1 - x 1 * y 0 * z 2 +
    x 1 * y 2 * z 0 + x 2 * y 0 * z 1 - x 2 * y 1 * z 0 = det3 x y z
  unfold det3
  ring

theorem det3_swap₀₁ (x y z : Vec3) : det3 x y z = -det3 y x z := by
  unfold det3
  ring

theorem det3_swap₁₂ (x y z : Vec3) : det3 x y z = -det3 x z y := by
  unfold det3
  ring

def triangleSum (F : Fin 6 → Fin 6 → Fin 6 → ℝ) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 6, if i < j ∧ j < k then F i j k else 0

def rowSum (F : Fin 6 → Fin 6 → Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  pairSum (fun j k => F i (i.succAbove j) (i.succAbove k))

def sortedPairs : Finset (Fin 5 × Fin 5) :=
  Finset.univ.filter fun p => p.1 < p.2

def sortedTriples : Finset (Fin 6 × Fin 6 × Fin 6) :=
  Finset.univ.filter fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2

def rowTriples : Finset (Fin 6 × Fin 5 × Fin 5) :=
  Finset.univ ×ˢ sortedPairs

def packRow (t : Fin 6 × Fin 5 × Fin 5) : Fin 3 × (Fin 6 × Fin 6 × Fin 6) :=
  let i := t.1
  let j := i.succAbove t.2.1
  let k := i.succAbove t.2.2
  if i < j then (0, i, j, k)
  else if i < k then (1, j, i, k)
  else (2, j, k, i)

theorem triangleSum_eq (F : Fin 6 → Fin 6 → Fin 6 → ℝ) :
    triangleSum F = ∑ t ∈ sortedTriples, F t.1 t.2.1 t.2.2 := by
  unfold triangleSum sortedTriples
  rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.univ_product_univ, Finset.sum_product]

theorem rowSum_eq (F : Fin 6 → Fin 6 → Fin 6 → ℝ) :
    (∑ i, rowSum F i) = ∑ t ∈ rowTriples, F t.1 (t.1.succAbove t.2.1) (t.1.succAbove t.2.2) := by
  unfold rowTriples
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold rowSum pairSum sortedPairs
  rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]

theorem packRow_image :
    rowTriples.image packRow = (Finset.univ : Finset (Fin 3)) ×ˢ sortedTriples := by
  decide

theorem packRow_inj : Set.InjOn packRow rowTriples :=
  Finset.card_image_iff.mp (by decide)

theorem threefold (F : Fin 6 → Fin 6 → Fin 6 → ℝ)
    (h₀₁ : ∀ i j k, F i j k = F j i k) (h₁₂ : ∀ i j k, F i j k = F i k j) :
    (∑ i, rowSum F i) = 3 * triangleSum F := by
  let f : Fin 3 × (Fin 6 × Fin 6 × Fin 6) → ℝ := fun t => F t.2.1 t.2.2.1 t.2.2.2
  rw [rowSum_eq, triangleSum_eq]
  calc
    _ = ∑ t ∈ rowTriples, f (packRow t) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [f, packRow]
      split
      · rfl
      · split
        · exact h₀₁ _ _ _
        · exact (h₀₁ _ _ _).trans (h₁₂ _ _ _)
    _ = ∑ t ∈ rowTriples.image packRow, f t := (Finset.sum_image packRow_inj).symm
    _ = _ := by
      rw [packRow_image, Finset.sum_product]
      simp [f, nsmul_eq_mul]

theorem det_wedge (x : Vec3) (y : Fin 5 → Vec3) :
    ∃ u v : PlaneVec, ∀ i j, det3 x (y i) (y j) = wedge u v i j := by
  by_cases h₀ : x 0 = 0
  · by_cases h₁ : x 1 = 0
    · by_cases h₂ : x 2 = 0
      · exact ⟨0, 0, fun _ _ => by simp [det3, wedge, h₀, h₁, h₂]⟩
      · refine ⟨fun i => x 2 * y i 0 - x 0 * y i 2,
          fun i => y i 1 - x 1 / x 2 * y i 2, ?_⟩
        intro i j
        simp only [det3, wedge, h₀, h₁, zero_mul, zero_div, sub_zero]
        ring
    · refine ⟨fun i => x 1 * y i 2 - x 2 * y i 1,
        fun i => y i 0 - x 0 / x 1 * y i 1, ?_⟩
      intro i j
      simp only [det3, wedge, h₀, zero_mul, zero_div, sub_zero, zero_sub]
      ring
  · refine ⟨fun i => x 0 * y i 1 - x 1 * y i 0,
      fun i => y i 2 - x 2 / x 0 * y i 0, ?_⟩
    intro i j
    unfold det3 wedge
    field_simp
    ring

theorem row_abs_le (x : Cloud) (i : Fin 6) :
    rowSum (fun i j k => |det3 (x i) (x j) (x k)|) i ^ 2 ≤
      bound * rowSum (fun i j k => det3 (x i) (x j) (x k) ^ 2) i := by
  obtain ⟨u, v, huv⟩ := det_wedge (x i) (x ∘ i.succAbove)
  simp only [Function.comp_apply] at huv
  simpa only [rowSum, huv] using abs_plane u v

def column (x : Cloud) (i : Fin 3) : Fin 6 → ℝ := fun j => x j i

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2500000 in
/-- The Cauchy–Binet identity for the six-by-three matrix of rows. -/
theorem gram_identity (x : Cloud) :
    triangleSum (fun i j k => det3 (x i) (x j) (x k) ^ 2) =
      qnorm (column x 0) * qnorm (column x 1) * qnorm (column x 2) +
      2 * dot (column x 0) (column x 1) * dot (column x 0) (column x 2) *
        dot (column x 1) (column x 2) -
      qnorm (column x 0) * dot (column x 1) (column x 2) ^ 2 -
      qnorm (column x 1) * dot (column x 0) (column x 2) ^ 2 -
      qnorm (column x 2) * dot (column x 0) (column x 1) ^ 2 := by
  simp only [triangleSum, det3, qnorm, dot, column,
    Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  norm_num [Fin.lt_def]
  ring

theorem scalar_gram_bound (a b c d e f : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hab : b ^ 2 ≤ a * d) (hsum : a + d + f = 3) :
    a * d * f + 2 * b * c * e - a * e ^ 2 - d * c ^ 2 - f * b ^ 2 ≤ 1 := by
  have hdelta : 0 ≤ a * e ^ 2 + d * c ^ 2 + f * b ^ 2 - 2 * b * c * e := by
    by_cases hzero : a = 0
    · have hb : b = 0 := by rw [hzero, zero_mul] at hab; nlinarith
      simpa [hzero, hb] using mul_nonneg hd (sq_nonneg c)
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm hzero)
      have heq : a * (a * e ^ 2 + d * c ^ 2 + f * b ^ 2 - 2 * b * c * e) =
          (a * e - b * c) ^ 2 + (a * d - b ^ 2) * c ^ 2 + a * f * b ^ 2 := by ring
      have hpos : 0 ≤ a * (a * e ^ 2 + d * c ^ 2 + f * b ^ 2 - 2 * b * c * e) := by
        rw [heq]
        exact add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg _)))
          (mul_nonneg (mul_nonneg ha hf) (sq_nonneg _))
      exact nonneg_of_mul_nonneg_right hpos hap
  have had : a * d ≤ ((3 - f) / 2) ^ 2 := by
    have heq : ((3 - f) / 2) ^ 2 - a * d = (a - d) ^ 2 / 4 := by
      rw [← hsum]
      ring
    exact sub_nonneg.mp (by rw [heq]; positivity)
  have hf4 : 0 ≤ 4 - f := by linarith
  have hf' : ((3 - f) / 2) ^ 2 * f ≤ 1 := by
    nlinarith only [mul_nonneg (sq_nonneg (f - 1)) hf4]
  have hprod := (mul_le_mul_of_nonneg_right had hf).trans hf'
  linarith only [hdelta, hprod]

theorem sum_sq_dets_le (x : Cloud)
    (hx : (∑ j : Fin 6, ∑ m : Fin 3, (x j m) ^ 2) = 3) :
    triangleSum (fun i j k => det3 (x i) (x j) (x k) ^ 2) ≤ 1 := by
  have hsum : qnorm (column x 0) + qnorm (column x 1) + qnorm (column x 2) = 3 := by
    rw [Finset.sum_comm] at hx
    simpa [qnorm, column, Fin.sum_univ_succ, add_assoc] using hx
  rw [gram_identity]
  exact scalar_gram_bound _ _ _ _ _ _
    (qnorm_nonneg _) (qnorm_nonneg _) (qnorm_nonneg _) (cs _ _) hsum

theorem sharp_bound (x : Cloud)
    (hx : (∑ j : Fin 6, ∑ m : Fin 3, (x j m) ^ 2) = 3) :
    triangleSum (fun i j k => |det3 (x i) (x j) (x k)|) ≤ Real.sqrt (10 + 4 * Real.sqrt 5) := by
  let f : Fin 6 → Fin 6 → Fin 6 → ℝ := fun i j k => |det3 (x i) (x j) (x k)|
  let g : Fin 6 → Fin 6 → Fin 6 → ℝ := fun i j k => det3 (x i) (x j) (x k) ^ 2
  have hf : (∑ i, rowSum f i) = 3 * triangleSum f := by
    apply threefold
    · intro i j k
      exact (congrArg abs (det3_swap₀₁ (x i) (x j) (x k))).trans (abs_neg _)
    · intro i j k
      exact (congrArg abs (det3_swap₁₂ (x i) (x j) (x k))).trans (abs_neg _)
  have hg : (∑ i, rowSum g i) = 3 * triangleSum g := by
    apply threefold
    · intro i j k
      exact (congrArg (· ^ 2) (det3_swap₀₁ (x i) (x j) (x k))).trans (neg_sq _)
    · intro i j k
      exact (congrArg (· ^ 2) (det3_swap₁₂ (x i) (x j) (x k))).trans (neg_sq _)
  have hrow : (∑ i, rowSum f i ^ 2) ≤ ∑ i, bound * rowSum g i :=
    Finset.sum_le_sum fun i _ => row_abs_le x i
  rw [← Finset.mul_sum, hg] at hrow
  have hcs := cs (fun _ : Fin 6 => 1) (rowSum f)
  simp only [dot, qnorm, one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one] at hcs
  rw [hf] at hcs
  have hstep := hcs.trans (mul_le_mul_of_nonneg_left hrow (by norm_num : (0 : ℝ) ≤ 6))
  have hgram := sum_sq_dets_le x hx
  change triangleSum f ≤ _
  apply Real.le_sqrt_of_sq_le
  have hcut := mul_le_mul_of_nonneg_left hgram bound_nonneg
  change bound * triangleSum g ≤ _ at hcut
  unfold bound at hcut hstep
  nlinarith only [hstep, hcut]

end MO507503

/--
The six-generator case of the bound proved by Paul Filliman in
"Extremum problems for zonotopes", Geom. Dedicata 27 (1988), 251–262,
https://doi.org/10.1007/BF00181491. The proof uses a fixed real skew
operator for planar minors and Cauchy–Binet for the six vectors.
-/
theorem OMA.solution : type_of% @OMA.S_mo_507503.main := by
  intro x hx
  have hvol : OMA.S_mo_507503.volSum x =
      MO507503.triangleSum (fun i j k => |MO507503.det3 (x i) (x j) (x k)|) := by
    rw [MO507503.triangleSum_eq]
    unfold OMA.S_mo_507503.volSum MO507503.sortedTriples
    exact Finset.sum_congr rfl fun t _ => congrArg abs (MO507503.det3_eq (x t.1) (x t.2.1) (x t.2.2))
  rw [hvol]
  exact MO507503.sharp_bound x hx
