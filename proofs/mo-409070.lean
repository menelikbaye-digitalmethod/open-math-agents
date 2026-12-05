import OMAStatements.S_mo_409070
import Mathlib

namespace D409070

open OMA.S_mo_409070

def area (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - b.1 * a.2

lemma same_side {x y : ℝ} (h : |x - y| < |x|) : 0 < x * y := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h; obtain ⟨_, _⟩ := abs_lt.mp h; nlinarith
  · rw [abs_of_neg hx] at h; obtain ⟨_, _⟩ := abs_lt.mp h; nlinarith

lemma opp_sides {u v : ℝ} (hu : |u| < |u - v|) (hv : |v| < |u - v|) : u * v < 0 := by
  rcases le_or_gt u v with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hu hv
    exact mul_neg_of_neg_of_pos (by linarith [le_abs_self v]) (by linarith [neg_abs_le u])
  · rw [abs_of_pos (sub_pos.mpr h)] at hu hv
    exact mul_neg_of_pos_of_neg (by linarith [neg_abs_le v]) (by linarith [le_abs_self u])

def tab : Fin 5 → Fin 5 → ℕ :=
  ![![10, 0, 5, 6, 9], ![10, 10, 4, 8, 1], ![10, 10, 10, 3, 7],
    ![10, 10, 10, 10, 2], ![10, 10, 10, 10, 10]]

def rnk (I : MinorIndex 2 5 2) : ℕ := tab (I.2.1 0) (I.2.1 1)

def mp (a b : Fin 5) (h : a < b) : MinorIndex 2 5 2 :=
  (⟨id, strictMono_id⟩, ⟨![a, b], fun u v huv => by fin_cases u <;> fin_cases v <;> simp_all⟩)

end D409070

open D409070 OMA.S_mo_409070 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409070.main) := by
  intro h
  have tinj : ∀ a b c d : Fin 5, a < b → c < d → tab a b = tab c d → a = c ∧ b = d := by decide
  have rinj : Function.Injective rnk := fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ he => by
    have z : (0 : Fin 2) < 1 := by decide
    obtain ⟨h0, h1⟩ := tinj _ _ _ _ (hj z) (hl z) he
    have hid (f : Fin 2 → Fin 2) (hf : StrictMono f) : f = id := by
      have := hf z; funext t; fin_cases t <;> dsimp <;> omega
    exact Prod.ext (Subtype.ext ((hid i hi).trans (hid k hk).symm))
      (Subtype.ext (by funext t; fin_cases t <;> assumption))
  obtain ⟨X, hX⟩ := h 2 5 2 (by decide) (by decide) (by decide) rnk rinj
  let p (t : Fin 5) : ℝ × ℝ := (X 0 t, X 1 t)
  have cmp (u v w z : Fin 5) (huv : u < v := by decide) (hwz : w < z := by decide)
      (hlt : tab u v < tab w z := by decide) : |area (p u) (p v)| < |area (p w) (p z)| := by
    have hm (a b : Fin 5) (hab : a < b) : minorAbs X (mp a b hab) = |area (p a) (p b)| := by
      rw [minorAbs, Matrix.det_fin_two]; rfl
    rw [← hm u v huv, ← hm w z hwz]; exact (hX _ _).mp hlt
  have h1 := cmp 0 1 1 4; have h2 := cmp 1 4 3 4; have h3 := cmp 3 4 2 3
  have h4 := cmp 2 3 1 2; have h5 := cmp 1 2 0 2; have h6 := cmp 0 2 0 3
  have h7 := cmp 0 3 2 4; have h8 := cmp 2 4 1 3; have h9 := cmp 1 3 0 4
  set a := p 0; set b := p 1; set c := p 2; set d := p 3; set e := p 4
  have pl (x y z w : ℝ × ℝ) : area x y * area z w = area x z * area y w - area x w * area y z := by
    dsimp [area]; ring
  have m1 : |area a d * area b c| < |area a c * area b d| := by
    rw [abs_mul, abs_mul, mul_comm |area a d|]
    exact mul_lt_mul_of_nonneg_of_pos h5 (by linarith) (abs_nonneg _) (by linarith [abs_nonneg (area a b)])
  have m2 : |area a c * area b e| < |area a e * area b c| := by
    rw [abs_mul, abs_mul, mul_comm |area a c|, mul_comm |area a e|]
    exact mul_lt_mul_of_nonneg_of_pos (by linarith) (by linarith) (abs_nonneg _) (by linarith [abs_nonneg (area a b)])
  have m3 : |area a b * area c e| < |area a e * area b c| := by
    rw [abs_mul, abs_mul, mul_comm |area a e|]
    exact mul_lt_mul_of_nonneg_of_pos (by linarith) (by linarith) (abs_nonneg _) (by linarith [abs_nonneg (area a b)])
  have m4 : |area b c * area d e| < |area b d * area c e| := by
    rw [abs_mul, abs_mul, mul_comm |area b c|]
    exact mul_lt_mul_of_nonneg_of_pos (by linarith) (by linarith) (abs_nonneg _) (by linarith [abs_nonneg (area a b)])
  have hx : 0 < (area a c * area b d) * (area a b * area c d) :=
    same_side (by rwa [show area a c * area b d - area a b * area c d = area a d * area b c by linarith [pl a b c d]])
  have hy : (area a c * area b e) * (area a b * area c e) < 0 := by
    have he : area a c * area b e - area a b * area c e = area a e * area b c := by linarith [pl a b c e]
    exact opp_sides (by rwa [he]) (by rwa [he])
  have hprod := mul_neg_of_pos_of_neg hx hy
  have hz : (area b d * area c e) * (area b e * area c d) < 0 := by
    by_contra! hn
    have h0 := mul_nonneg (sq_nonneg (area a c * area a b)) hn
    linarith [show (area a c * area a b) ^ 2 * ((area b d * area c e) * (area b e * area c d)) =
      ((area a c * area b d) * (area a b * area c d)) * ((area a c * area b e) * (area a b * area c e)) by ring]
  have hf : |area b d * area c e| < |area b d * area c e - area b e * area c d| := by
    rcases mul_neg_iff.mp hz with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · rw [abs_of_pos hv, abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg hv, abs_of_neg (by linarith)]; linarith
  rw [← pl b c d e] at hf
  exact lt_asymm m4 hf
