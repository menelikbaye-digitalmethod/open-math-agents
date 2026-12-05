import FormalConjectures.Wikipedia.SquarePacking

namespace Sq17
open EuclideanGeometry SquarePacking

def S : ℤ := 2000000

def sd (i : Fin 17) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  match i.val with
  | 0 => (1, 0, 1, 26, 26) | 1 => (1, 0, 1, 2000050, 26) | 2 => (1, 0, 1, 26, 2000050)
  | 3 => (1, 0, 1, 26, 7351174) | 4 => (1, 0, 1, 7351174, 26) | 5 => (1, 0, 1, 5351150, 26)
  | 6 => (1, 0, 1, 7351174, 2000050) | 7 => (1, 0, 1, 7351174, 7351174)
  | 8 => (178313, 148584, 232105, 297176037780, 928439178820)
  | 9 => (178313, 148584, 232105, 636908126280, 1245888723110)
  | 10 => (178313, 148584, 232105, 692935952230, 653963875280)
  | 11 => (178313, 148584, 232105, 1032668040730, 971413883780)
  | 12 => (178313, 148584, 232105, 1035781961410, 335395120680)
  | 13 => (178313, 148584, 232105, 1375514049910, 652844664970)
  | 14 => (1, 0, 1, 3694720, 7351174)
  | 15 => (103415, 139128, 173353, 1160815574720, 926737199946)
  | _ => (1, 0, 1, 7351174, 4226996)

def ax (k : Fin 12) : ℤ × ℤ × ℤ :=
  match k.val with
  | 0 => (1, 0, 1) | 1 => (0, 1, 1) | 2 => (178313, 148584, 232105)
  | 3 => (-148584, 178313, 232105) | 4 => (103415, 139128, 173353) | 5 => (-139128, 103415, 173353)
  | 6 => (-1, 0, 1) | 7 => (0, -1, 1) | 8 => (-178313, -148584, 232105)
  | 9 => (148584, -178313, 232105) | 10 => (-103415, -139128, 173353) | _ => (139128, -103415, 173353)

def inC (i : Fin 17) : Bool :=
  let (c, s, d, x, y) := sd i
  decide (0 < d) && decide (0 ≤ x + S * min c 0 + S * min (-s) 0) &&
  decide (10000 * (x + S * max c 0 + S * max (-s) 0) ≤ 46756 * (S * d)) &&
  decide (0 ≤ y + S * min s 0 + S * min c 0) &&
  decide (10000 * (y + S * max s 0 + S * max c 0) ≤ 46756 * (S * d))

def sepAt (i j : Fin 17) (k : Fin 12) : Bool :=
  let (ci, si, di, xi, yi) := sd i
  let (cj, sj, dj, xj, yj) := sd j
  let (nx, ny, dk) := ax k
  decide (0 < dk) &&
  decide (dj * (nx * xi + ny * yi + S * max (nx * ci + ny * si) 0 + S * max (-nx * si + ny * ci) 0) ≤
    di * (nx * xj + ny * yj + S * min (nx * cj + ny * sj) 0 + S * min (-nx * sj + ny * cj) 0))

lemma sqU : ∀ i : Fin 17, (sd i).1 ^ 2 + (sd i).2.1 ^ 2 = (sd i).2.2.1 ^ 2 := by decide
lemma axU : ∀ k : Fin 12, (ax k).1 ^ 2 + (ax k).2.1 ^ 2 = (ax k).2.2 ^ 2 := by decide
lemma inA : ∀ i : Fin 17, inC i = true := by decide
lemma sepA : ∀ i j : Fin 17, i < j → ∃ k : Fin 12, sepAt i j k = true := by decide

end Sq17

open EuclideanGeometry SquarePacking Sq17 in
theorem OMA.solution : type_of% @SquarePacking.seventeen_square_packing_in_square_bound := by
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have hD (i : Fin 17) : (0 : ℝ) < (sd i).2.2.1 := by
    have h := inA i; simp only [inC, Bool.and_eq_true, decide_eq_true_eq] at h; exact_mod_cast h.1.1.1.1
  let sC (i : Fin 17) : ℝ := (sd i).1 / (sd i).2.2.1
  let sS (i : Fin 17) : ℝ := (sd i).2.1 / (sd i).2.2.1
  let sX (i : Fin 17) : ℝ := (sd i).2.2.2.1 / ((S : ℝ) * (sd i).2.2.1)
  let sY (i : Fin 17) : ℝ := (sd i).2.2.2.2 / ((S : ℝ) * (sd i).2.2.1)
  have hcs (i : Fin 17) : sC i ^ 2 + sS i ^ 2 = 1 := by
    have hd := (hD i).ne'; have hu : ((sd i).1 : ℝ) ^ 2 + ((sd i).2.1 : ℝ) ^ 2 = ((sd i).2.2.1 : ℝ) ^ 2 := by exact_mod_cast sqU i
    dsimp [sC, sS]; field_simp; exact hu
  let emb (i : Fin 17) : ℝ² ≃ᵢ ℝ² := {
    toFun p := !₂[sX i + sC i * p 0 - sS i * p 1, sY i + sS i * p 0 + sC i * p 1]
    invFun q := !₂[sC i * (q 0 - sX i) + sS i * (q 1 - sY i), -sS i * (q 0 - sX i) + sC i * (q 1 - sY i)]
    left_inv p := by
      ext r; fin_cases r
      · dsimp; linear_combination p 0 * hcs i
      · dsimp; linear_combination p 1 * hcs i
    right_inv q := by
      ext r; fin_cases r
      · dsimp; linear_combination (q 0 - sX i) * hcs i
      · dsimp; linear_combination (q 1 - sY i) * hcs i
    isometry_toFun := Isometry.of_dist_eq fun x y => by
      rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]; congr 1
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]
      linear_combination ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) * hcs i }
  have hMax {A B u v : ℝ} (hAB : A ^ 2 + B ^ 2 = 1) (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) :
      A * u + B * v < max A 0 + max B 0 := by
    have hle (X t : ℝ) (h0 : 0 < t) (h1 : t < 1) : X * t ≤ max X 0 :=
      (le_total X 0).elim (fun h => (mul_nonpos_of_nonpos_of_nonneg h h0.le).trans (le_max_right _ _))
        fun h => (mul_le_of_le_one_right h h1.le).trans (le_max_left _ _)
    have hlt (X t : ℝ) (hn : X ≠ 0) (h0 : 0 < t) (h1 : t < 1) : X * t < max X 0 :=
      (lt_or_gt_of_ne hn).elim (fun h => (mul_neg_of_neg_of_pos h h0).trans_le (le_max_right _ _))
        fun h => (mul_lt_of_lt_one_right h h1).trans_le (le_max_left _ _)
    by_cases hA : A = 0
    · have hB : B ≠ 0 := fun hB => by subst hA hB; norm_num at hAB
      linarith [hle A u hu0 hu1, hlt B v hB hv0 hv1]
    · linarith [hlt A u hA hu0 hu1, hle B v hv0 hv1]
  have hMin {A B u v : ℝ} (hAB : A ^ 2 + B ^ 2 = 1) (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) :
      min A 0 + min B 0 < A * u + B * v := by
    have h := hMax (A := -A) (B := -B) (by linarith) hu0 hu1 hv0 hv1
    have h1 (X : ℝ) : max (-X) 0 = -min X 0 := by rcases le_total X 0 with hx | hx <;> simp [hx]
    rw [h1, h1] at h; linarith
  have mDiv {a d : ℝ} (hd : 0 < d) : min (a / d) 0 = min a 0 / d := by
    rcases le_total a 0 with h | h
    · rw [min_eq_left (div_nonpos_of_nonpos_of_nonneg h hd.le), min_eq_left h]
    · rw [min_eq_right (div_nonneg h hd.le), min_eq_right h, zero_div]
  have MDiv {a d : ℝ} (hd : 0 < d) : max (a / d) 0 = max a 0 / d := by
    rcases le_total a 0 with h | h
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg h hd.le), max_eq_right h, zero_div]
    · rw [max_eq_left (div_nonneg h hd.le), max_eq_left h]
  have hDisj {i j : Fin 17} (hij : i < j) : Disjoint (emb i '' UnitSquare) (emb j '' UnitSquare) := by
    obtain ⟨k, hk⟩ := sepA i j hij
    simp only [sepAt, Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨hdk, hle⟩ := hk
    have hdkr : (0 : ℝ) < (ax k).2.2 := by exact_mod_cast hdk
    have hdi := hD i; have hdj := hD j
    set nx : ℝ := (ax k).1 / (ax k).2.2; set ny : ℝ := (ax k).2.1 / (ax k).2.2
    have hax : nx ^ 2 + ny ^ 2 = 1 := by
      have hu : ((ax k).1 : ℝ) ^ 2 + ((ax k).2.1 : ℝ) ^ 2 = ((ax k).2.2 : ℝ) ^ 2 := by exact_mod_cast axU k
      have := hdkr.ne'; dsimp [nx, ny]; field_simp; exact hu
    set ai := nx * sC i + ny * sS i; set bi := -nx * sS i + ny * sC i
    set aj := nx * sC j + ny * sS j; set bj := -nx * sS j + ny * sC j
    have hai : ai ^ 2 + bi ^ 2 = 1 := by dsimp [ai, bi]; linear_combination (nx ^ 2 + ny ^ 2) * hcs i + hax
    have haj : aj ^ 2 + bj ^ 2 = 1 := by dsimp [aj, bj]; linear_combination (nx ^ 2 + ny ^ 2) * hcs j + hax
    have hler : ((sd j).2.2.1 : ℝ) * ((ax k).1 * (sd i).2.2.2.1 + (ax k).2.1 * (sd i).2.2.2.2 +
        S * max (((ax k).1 : ℝ) * (sd i).1 + (ax k).2.1 * (sd i).2.1) 0 +
        S * max (-((ax k).1 : ℝ) * (sd i).2.1 + (ax k).2.1 * (sd i).1) 0) ≤
        ((sd i).2.2.1 : ℝ) * ((ax k).1 * (sd j).2.2.2.1 + (ax k).2.1 * (sd j).2.2.2.2 +
        S * min (((ax k).1 : ℝ) * (sd j).1 + (ax k).2.1 * (sd j).2.1) 0 +
        S * min (-((ax k).1 : ℝ) * (sd j).2.1 + (ax k).2.1 * (sd j).1) 0) := by
      exact_mod_cast hle
    have hsep : nx * sX i + ny * sY i + max ai 0 + max bi 0 ≤ nx * sX j + ny * sY j + min aj 0 + min bj 0 := by
      rw [show ai = ((ax k).1 * (sd i).1 + (ax k).2.1 * (sd i).2.1) / ((ax k).2.2 * (sd i).2.2.1) by dsimp [ai, nx, ny, sC, sS]; field_simp,
        show bi = (-(ax k).1 * (sd i).2.1 + (ax k).2.1 * (sd i).1) / ((ax k).2.2 * (sd i).2.2.1) by dsimp [bi, nx, ny, sC, sS]; field_simp,
        show aj = ((ax k).1 * (sd j).1 + (ax k).2.1 * (sd j).2.1) / ((ax k).2.2 * (sd j).2.2.1) by dsimp [aj, nx, ny, sC, sS]; field_simp,
        show bj = (-(ax k).1 * (sd j).2.1 + (ax k).2.1 * (sd j).1) / ((ax k).2.2 * (sd j).2.2.1) by dsimp [bj, nx, ny, sC, sS]; field_simp,
        MDiv (mul_pos hdkr hdi), MDiv (mul_pos hdkr hdi), mDiv (mul_pos hdkr hdj), mDiv (mul_pos hdkr hdj)]
      have hden : (0 : ℝ) < S * (ax k).2.2 * (sd i).2.2.1 * (sd j).2.2.1 := by positivity
      have h1 := hdi.ne'; have h2 := hdj.ne'; have h3 := hdkr.ne'; have h4 := hS.ne'
      dsimp only [nx, ny, sX, sY]
      exact (le_of_eq_of_le (by field_simp) (div_le_div_of_nonneg_right hler hden.le)).trans_eq (by field_simp)
    rw [Set.disjoint_left]; rintro z ⟨p, ⟨h0, h1, h2, h3⟩, hp⟩ ⟨q, ⟨g0, g1, g2, g3⟩, hq⟩
    have hpi := hMax hai h0 h1 h2 h3; have hqj := hMin haj g0 g1 g2 g3
    have e1 : nx * z 0 + ny * z 1 = nx * sX i + ny * sY i + (ai * p 0 + bi * p 1) := by
      rw [← hp]; dsimp [emb, ai, bi]; ring
    have e2 : nx * z 0 + ny * z 1 = nx * sX j + ny * sY j + (aj * q 0 + bj * q 1) := by
      rw [← hq]; dsimp [emb, aj, bj]; ring
    linarith
  refine ⟨⟨emb, fun i j hij => (lt_or_gt_of_ne hij).elim hDisj fun h => (hDisj h).symm, fun i => ?_⟩⟩
  have hchk := inA i; simp only [inC, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hd, hx0⟩, hx1⟩, hy0⟩, hy1⟩
  have hdr : (0 : ℝ) < (sd i).2.2.1 := by exact_mod_cast hd
  have hSdr : (0 : ℝ) < S * (sd i).2.2.1 := mul_pos hS hdr
  have h1 := hdr.ne'; have h2 := hS.ne'
  have hx0r : 0 ≤ sX i + min (sC i) 0 + min (-sS i) 0 := by
    have h : (0 : ℝ) ≤ (sd i).2.2.2.1 + S * min ((sd i).1 : ℝ) 0 + S * min (-((sd i).2.1 : ℝ)) 0 := by exact_mod_cast hx0
    dsimp [sX, sC, sS]; rw [← neg_div, mDiv hdr, mDiv hdr]
    exact (div_nonneg h hSdr.le).trans_eq (by field_simp)
  have hx1r : sX i + max (sC i) 0 + max (-sS i) 0 ≤ 4.6756 := by
    have h : 10000 * ((sd i).2.2.2.1 + S * max ((sd i).1 : ℝ) 0 + S * max (-((sd i).2.1 : ℝ)) 0) ≤ 46756 * (S * (sd i).2.2.1) := by exact_mod_cast hx1
    dsimp [sX, sC, sS]; rw [← neg_div, MDiv hdr, MDiv hdr]
    have : ((sd i).2.2.2.1 + S * max ((sd i).1 : ℝ) 0 + S * max (-((sd i).2.1 : ℝ)) 0) / (S * (sd i).2.2.1) ≤ 4.6756 :=
      (div_le_iff₀ hSdr).mpr (by linarith)
    exact (by field_simp : _ = _).trans_le this
  have hy0r : 0 ≤ sY i + min (sS i) 0 + min (sC i) 0 := by
    have h : (0 : ℝ) ≤ (sd i).2.2.2.2 + S * min ((sd i).2.1 : ℝ) 0 + S * min ((sd i).1 : ℝ) 0 := by exact_mod_cast hy0
    dsimp [sY, sS, sC]; rw [mDiv hdr, mDiv hdr]
    exact (div_nonneg h hSdr.le).trans_eq (by field_simp)
  have hy1r : sY i + max (sS i) 0 + max (sC i) 0 ≤ 4.6756 := by
    have h : 10000 * ((sd i).2.2.2.2 + S * max ((sd i).2.1 : ℝ) 0 + S * max ((sd i).1 : ℝ) 0) ≤ 46756 * (S * (sd i).2.2.1) := by exact_mod_cast hy1
    dsimp [sY, sS, sC]; rw [MDiv hdr, MDiv hdr]
    have : ((sd i).2.2.2.2 + S * max ((sd i).2.1 : ℝ) 0 + S * max ((sd i).1 : ℝ) 0) / (S * (sd i).2.2.1) ≤ 4.6756 :=
      (div_le_iff₀ hSdr).mpr (by linarith)
    exact (by field_simp : _ = _).trans_le this
  rintro q ⟨p, ⟨h0, h1, h2, h3⟩, rfl⟩
  have h1' : sC i ^ 2 + (-sS i) ^ 2 = 1 := by linarith [hcs i]
  have h2' : sS i ^ 2 + sC i ^ 2 = 1 := by linarith [hcs i]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [emb] <;>
    linarith [hMin h1' h0 h1 h2 h3, hMax h1' h0 h1 h2 h3, hMin h2' h0 h1 h2 h3, hMax h2' h0 h1 h2 h3]
