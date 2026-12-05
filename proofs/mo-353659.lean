import OMAStatements.S_mo_353659
import Mathlib

open MvPolynomial

namespace OMA

abbrev TL := List ((ℕ × ℕ) × ℚ)

def dd (u w : ℚ) (v : TL) : TL :=
  v.flatMap (fun t => [((t.1.1 - 1, t.1.2), (t.1.1 : ℚ) * u * t.2),
    ((t.1.1, t.1.2 - 1), (t.1.2 : ℚ) * w * t.2)])

def ev (v : TL) : ℚ := (v.map (fun t => t.2 * 0 ^ t.1.1 * 0 ^ t.1.2)).sum

def lst0 (s : ℕ) : TL := (List.range 7).map (fun m => ((m, 0), (3:ℚ) ^ (m + s) / (m + s).factorial))
def lst1 (s : ℕ) : TL := (List.range 7).map (fun m => ((0, m), (3:ℚ) ^ (m + s) / (m + s).factorial))
def negL (v : TL) : TL := v.map (fun t => (t.1, -t.2))
def prodL (v w : TL) : TL :=
  v.flatMap (fun s => w.map (fun t => ((s.1.1 + t.1.1, s.1.2 + t.1.2), s.2 * t.2)))

def v0 : TL := prodL (lst0 1) (lst1 1) ++ negL (prodL (lst0 2) (lst1 1))

def v6 : TL := dd (-1) 2 (dd (-1) 2 (dd 1 1 (dd 1 1 (dd 2 (-1) (dd 2 (-1) v0)))))

set_option maxRecDepth 100000 in
theorem ev_v6 : ev v6 = 0 := by decide +kernel

noncomputable def L0 : MvPolynomial (Fin 2) ℚ := OMA.S_mo_353659.linearForm (n := 2) 0
noncomputable def L1 : MvPolynomial (Fin 2) ℚ := OMA.S_mo_353659.linearForm (n := 2) 1

theorem L0_eq : L0 = C 2 * X 0 - X 1 := by
  unfold L0 OMA.S_mo_353659.linearForm
  have h : (Finset.univ.filter (fun j : Fin 2 => j.val + 1 = (0 : Fin 2).val ∨
      (0 : Fin 2).val + 1 = j.val)) = {1} := by decide
  rw [h, Finset.sum_singleton]
  congr 1

theorem L1_eq : L1 = C 2 * X 1 - X 0 := by
  unfold L1 OMA.S_mo_353659.linearForm
  have h : (Finset.univ.filter (fun j : Fin 2 => j.val + 1 = (1 : Fin 2).val ∨
      (1 : Fin 2).val + 1 = j.val)) = {0} := by decide
  rw [h, Finset.sum_singleton]
  congr 1

noncomputable def PL (v : TL) : MvPolynomial (Fin 2) ℚ :=
  (v.map (fun t => C t.2 * L0 ^ t.1.1 * L1 ^ t.1.2)).sum

theorem PL_nil : PL [] = 0 := by simp [PL]

theorem PL_cons (t : (ℕ × ℕ) × ℚ) (v : TL) :
    PL (t :: v) = C t.2 * L0 ^ t.1.1 * L1 ^ t.1.2 + PL v := by
  simp [PL]

theorem PL_append (v w : TL) : PL (v ++ w) = PL v + PL w := by
  simp [PL, List.map_append, List.sum_append]

theorem dd_cons (u w : ℚ) (t : (ℕ × ℕ) × ℚ) (v : TL) :
    dd u w (t :: v) = [((t.1.1 - 1, t.1.2), (t.1.1 : ℚ) * u * t.2),
      ((t.1.1, t.1.2 - 1), (t.1.2 : ℚ) * w * t.2)] ++ dd u w v := by
  simp [dd]

theorem dd_spec (δ : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) (u w : ℚ)
    (hu : δ L0 = C u) (hw : δ L1 = C w) (v : TL) : δ (PL v) = PL (dd u w v) := by
  induction v with
  | nil => simp [PL, dd]
  | cons t v ih =>
    rw [PL_cons, map_add, ih, dd_cons, PL_append, PL_cons, PL_cons, PL_nil]
    rw [Derivation.leibniz, Derivation.leibniz, derivation_C, Derivation.leibniz_pow,
      Derivation.leibniz_pow, hu, hw]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, map_mul, map_natCast]
    ring

theorem cc_L0 : constantCoeff L0 = 0 := by simp [L0_eq]
theorem cc_L1 : constantCoeff L1 = 0 := by simp [L1_eq]

theorem cc_PL (v : TL) : constantCoeff (PL v) = ev v := by
  induction v with
  | nil => simp [PL, ev]
  | cons t v ih =>
    rw [PL_cons, map_add, ih]
    simp only [ev, List.map_cons, List.sum_cons, map_mul, map_pow, constantCoeff_C, cc_L0, cc_L1]

theorem pd0_L0 : pderiv 0 L0 = C 2 := by rw [L0_eq]; simp [pderiv_X]
theorem pd0_L1 : pderiv 0 L1 = C (-1) := by rw [L1_eq]; simp [pderiv_X]
theorem pd1_L0 : pderiv 1 L0 = C (-1) := by rw [L0_eq]; simp [pderiv_X]
theorem pd1_L1 : pderiv 1 L1 = C 2 := by rw [L1_eq]; simp [pderiv_X]

noncomputable def d01 : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) :=
  pderiv 0 + pderiv 1

theorem d01_L0 : d01 L0 = C 1 := by
  rw [d01, Derivation.add_apply, pd0_L0, pd1_L0, ← map_add]; norm_num
theorem d01_L1 : d01 L1 = C 1 := by
  rw [d01, Derivation.add_apply, pd0_L1, pd1_L1, ← map_add]; norm_num

theorem applyD_eq (p : MvPolynomial (Fin 2) ℚ) :
    OMA.S_mo_353659.applyD p = pderiv 1 (pderiv 1 (d01 (d01 (pderiv 0 (pderiv 0 p))))) := by
  have h1 : List.finRange 2 = [0, 1] := by decide
  have h00 : (Finset.univ.filter (fun k : Fin 2 => (0:Fin 2) ≤ k ∧ k ≤ 0)) = {0} := by decide
  have h01 : (Finset.univ.filter (fun k : Fin 2 => (0:Fin 2) ≤ k ∧ k ≤ 1)) = Finset.univ := by
    decide
  have h11 : (Finset.univ.filter (fun k : Fin 2 => (1:Fin 2) ≤ k ∧ k ≤ 1)) = {1} := by decide
  have f0 : (List.filter (fun j : Fin 2 => decide ((0 : Fin 2) ≤ j)) [0, 1]) = [0, 1] := by
    decide
  have f1 : (List.filter (fun j : Fin 2 => decide ((1 : Fin 2) ≤ j)) [0, 1]) = [1] := by decide
  simp only [OMA.S_mo_353659.applyD, h1, f0, f1, List.foldl_cons, List.foldl_nil,
    OMA.S_mo_353659.intervalDeriv, h00, h01, h11, Finset.sum_singleton, Fin.sum_univ_two, d01,
    Derivation.add_apply]

theorem fsum_list (f : ℕ → MvPolynomial (Fin 2) ℚ) (k : ℕ) :
    ∑ m ∈ Finset.range k, f m = ((List.range k).map f).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]
    simp

theorem factor0 (s : ℕ) : OMA.S_mo_353659.factor (n := 2) 0 s = PL (lst0 s) := by
  unfold OMA.S_mo_353659.factor
  rw [fsum_list]
  simp only [PL, lst0, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  simp [L0]

theorem factor1 (s : ℕ) : OMA.S_mo_353659.factor (n := 2) 1 s = PL (lst1 s) := by
  unfold OMA.S_mo_353659.factor
  rw [fsum_list]
  simp only [PL, lst1, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  simp [L1]

theorem PL_single_mul (s : (ℕ × ℕ) × ℚ) (w : TL) :
    (C s.2 * L0 ^ s.1.1 * L1 ^ s.1.2) * PL w =
      PL (w.map (fun t => ((s.1.1 + t.1.1, s.1.2 + t.1.2), s.2 * t.2))) := by
  induction w with
  | nil => simp [PL]
  | cons t w ih =>
    rw [PL_cons, List.map_cons, PL_cons, ← ih]
    simp only [map_mul, pow_add]
    ring

theorem prodL_cons (s : (ℕ × ℕ) × ℚ) (v w : TL) :
    prodL (s :: v) w = w.map (fun t => ((s.1.1 + t.1.1, s.1.2 + t.1.2), s.2 * t.2)) ++
      prodL v w := by
  simp [prodL]

theorem PL_mul (v w : TL) : PL v * PL w = PL (prodL v w) := by
  induction v with
  | nil => simp [PL, prodL]
  | cons s v ih =>
    rw [PL_cons, add_mul, ih, PL_single_mul, prodL_cons, PL_append]

theorem PL_negL (v : TL) : PL (negL v) = - PL v := by
  induction v with
  | nil => simp [PL, negL]
  | cons t v ih =>
    have e : negL (t :: v) = (t.1, -t.2) :: negL v := rfl
    rw [e, PL_cons, PL_cons, ih, map_neg]
    ring

theorem poly_eq : ((∏ i : Fin 2, OMA.S_mo_353659.factor i 1) -
    ∏ i : Fin 2, OMA.S_mo_353659.factor i (if i = (0 : Fin 2) then 2 else 1)) = PL v0 := by
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  have e0 : (if (0 : Fin 2) = (0 : Fin 2) then 2 else 1) = 2 := rfl
  have e1 : (if (1 : Fin 2) = (0 : Fin 2) then 2 else 1) = 1 := rfl
  rw [e0, e1, factor0, factor0, factor1, v0, PL_append, PL_negL, PL_mul, PL_mul]
  ring

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353659.main) := by
  intro h
  have h2 := h 2 le_rfl 0
  rw [OMA.poly_eq, OMA.applyD_eq,
    OMA.dd_spec (MvPolynomial.pderiv 0) 2 (-1) OMA.pd0_L0 OMA.pd0_L1,
    OMA.dd_spec (MvPolynomial.pderiv 0) 2 (-1) OMA.pd0_L0 OMA.pd0_L1,
    OMA.dd_spec OMA.d01 1 1 OMA.d01_L0 OMA.d01_L1,
    OMA.dd_spec OMA.d01 1 1 OMA.d01_L0 OMA.d01_L1,
    OMA.dd_spec (MvPolynomial.pderiv 1) (-1) 2 OMA.pd1_L0 OMA.pd1_L1,
    OMA.dd_spec (MvPolynomial.pderiv 1) (-1) 2 OMA.pd1_L0 OMA.pd1_L1, OMA.cc_PL] at h2
  change 0 < OMA.ev OMA.v6 at h2
  rw [OMA.ev_v6] at h2
  exact lt_irrefl _ h2
