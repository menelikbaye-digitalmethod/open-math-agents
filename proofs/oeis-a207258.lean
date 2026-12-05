import OMAStatements.S_oeis_a207258
import Mathlib



namespace OMA.Helpers

open OMA.S_oeis_a207258 Finset


abbrev Row := Fin 7 → Fin 2


def H (z : Row) : Prop :=
  ∀ i : Fin 5, z ⟨i, by omega⟩ = z ⟨i + 2, by omega⟩ → z ⟨i + 1, by omega⟩ = z ⟨i, by omega⟩

instance decH (z : Row) : Decidable (H z) := by
  unfold H
  infer_instance


def V (_x y z : Row) : Prop := ∀ i : Fin 7, y i = 0 → z i = 0

instance decV (x y z : Row) : Decidable (V x y z) := by
  unfold V
  infer_instance


def AllH {m : ℕ} (A : Fin m → Row) : Prop := ∀ j, H (A j)


def Chain {m : ℕ} (A : Fin m → Row) : Prop :=
  ∀ (i : ℕ) (h : i + 2 < m), V (A ⟨i, by omega⟩) (A ⟨i + 1, by omega⟩) (A ⟨i + 2, h⟩)

noncomputable instance decAllH {m : ℕ} (A : Fin m → Row) : Decidable (AllH A) :=
  Classical.dec _

noncomputable instance decChain {m : ℕ} (A : Fin m → Row) : Decidable (Chain A) :=
  Classical.dec _

theorem tri_h (a b c : Fin 2) :
    ((a : ℕ), (b : ℕ), (c : ℕ)) ≠ (0, 0, 1) ∧ ((a : ℕ), (b : ℕ), (c : ℕ)) ≠ (1, 0, 1) ↔
      (b = 0 → c = 0) := by
  revert a b c
  decide

theorem tri_v (a b c : Fin 2) :
    ((a : ℕ), (b : ℕ), (c : ℕ)) ≠ (0, 1, 0) ∧ ((a : ℕ), (b : ℕ), (c : ℕ)) ≠ (1, 0, 1) ↔
      (a = c → b = a) := by
  revert a b c
  decide

theorem get_eq {m : ℕ} (x : Fin 7 → Fin m → Fin 2) (i j : ℕ) (hi : i < 7) (hj : j < m) :
    OMA.S_oeis_a207258.get x i j = (x ⟨i, hi⟩ ⟨j, hj⟩ : ℕ) := by
  unfold OMA.S_oeis_a207258.get
  rw [dif_pos ⟨hi, hj⟩]

theorem avoids_iff {m : ℕ} (x : Fin 7 → Fin m → Fin 2) :
    avoids x = true ↔ AllH (fun j i => x i j) ∧ Chain (fun j i => x i j) := by
  unfold avoids
  rw [decide_eq_true_iff, and_comm]
  apply and_congr
  · constructor
    · intro h j i
      have := h i.val (by omega) j.val j.isLt
      rw [get_eq x i j (by omega) j.isLt, get_eq x (i + 1) j (by omega) j.isLt,
        get_eq x (i + 2) j (by omega) j.isLt] at this
      exact (tri_v _ _ _).1 this
    · intro h i hi j hj
      rw [get_eq x i j (by omega) hj, get_eq x (i + 1) j (by omega) hj,
        get_eq x (i + 2) j (by omega) hj]
      exact (tri_v _ _ _).2 (h ⟨j, hj⟩ ⟨i, by omega⟩)
  · constructor
    · intro h j hj i
      have := h i.val i.isLt j (by omega)
      rw [get_eq x i j i.isLt (by omega), get_eq x i (j + 1) i.isLt (by omega),
        get_eq x i (j + 2) i.isLt hj] at this
      exact (tri_h _ _ _).1 this
    · intro h i hi j hj
      rw [get_eq x i j hi (by omega), get_eq x i (j + 1) hi (by omega),
        get_eq x i (j + 2) hi (by omega)]
      exact (tri_h _ _ _).2 (h j (by omega) ⟨i, hi⟩)

theorem chain_cons {m : ℕ} (x : Row) (B : Fin (m + 2) → Row) :
    Chain (Fin.cons x B : Fin (m + 3) → Row) ↔
      V x (B ⟨0, by omega⟩) (B ⟨1, by omega⟩) ∧ Chain B := by
  constructor
  · intro h
    have h0 := h 0 (by omega)
    exact ⟨h0, fun i hi => h (i + 1) (by omega)⟩
  · rintro ⟨h0, h⟩ i hi
    cases i with
    | zero => exact h0
    | succ i => exact h i (by omega)

theorem allH_cons {m : ℕ} (x : Row) (B : Fin m → Row) :
    AllH (Fin.cons x B : Fin (m + 1) → Row) ↔ H x ∧ AllH B := by
  unfold AllH
  rw [Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]


noncomputable def T (m : ℕ) (x y : Row) : ℕ := by
  classical
  exact ∑ B : Fin m → Row,
    if AllH B ∧ Chain (Fin.cons x (Fin.cons y B) : Fin (m + 2) → Row) then 1 else 0

theorem T_zero (x y : Row) : T 0 x y = 1 := by
  classical
  unfold T
  rw [Fintype.sum_unique, if_pos]
  exact ⟨fun i => i.elim0, fun i hi => by omega⟩

theorem T_succ (m : ℕ) (x y : Row) :
    T (m + 1) x y = ∑ z : Row, if H z ∧ V x y z then T m y z else 0 := by
  classical
  unfold T
  rw [Fintype.sum_equiv (Fin.consEquiv fun _ => Row).symm _
    (fun p => if AllH (Fin.cons p.1 p.2 : Fin (m + 1) → Row) ∧
      Chain (Fin.cons x (Fin.cons y (Fin.cons p.1 p.2)) : Fin (m + 3) → Row)
      then 1 else 0) (fun B => by simp), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hv : H z ∧ V x y z
  · rw [if_pos hv]
    refine Finset.sum_congr rfl fun B _ => if_congr ?_ rfl rfl
    rw [chain_cons, allH_cons]
    exact ⟨fun h => ⟨h.1.2, h.2.2⟩, fun h => ⟨⟨hv.1, h.1⟩, hv.2, h.2⟩⟩
  · rw [if_neg hv]
    refine Finset.sum_eq_zero fun B _ => if_neg ?_
    rw [chain_cons, allH_cons]
    exact fun h => hv ⟨h.1.1, h.2.1⟩


noncomputable def aN (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 7 → Fin n → Fin 2)).filter (fun x => avoids x)).card

theorem a_eq_aN (n : ℕ) : a n = (aN n : ℤ) := rfl

theorem aN_sum (n : ℕ) : aN n = ∑ A : Fin n → Row, if AllH A ∧ Chain A then 1 else 0 := by
  classical
  unfold aN
  rw [Finset.card_filter]
  exact Fintype.sum_equiv (Equiv.piComm fun (_ : Fin 7) (_ : Fin n) => Fin 2) _ _
    (fun x => if_congr (avoids_iff x) rfl rfl)

theorem aN_eq (n : ℕ) :
    aN (n + 2) = ∑ x : Row, ∑ y : Row, if H x ∧ H y then T n x y else 0 := by
  classical
  rw [aN_sum, Fintype.sum_equiv (Fin.consEquiv fun _ => Row).symm _
    (fun p => if AllH (Fin.cons p.1 p.2 : Fin (n + 2) → Row) ∧
      Chain (Fin.cons p.1 p.2 : Fin (n + 2) → Row) then 1 else 0) (fun A => by simp),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_equiv (Fin.consEquiv fun _ => Row).symm _
    (fun p => if AllH (Fin.cons x (Fin.cons p.1 p.2) : Fin (n + 2) → Row) ∧
      Chain (Fin.cons x (Fin.cons p.1 p.2) : Fin (n + 2) → Row) then 1 else 0)
    (fun A => by simp), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : H x ∧ H y
  · rw [if_pos hxy]
    unfold T
    refine Finset.sum_congr rfl fun B _ => if_congr ?_ rfl rfl
    rw [allH_cons, allH_cons]
    exact ⟨fun h => ⟨h.1.2.2, h.2⟩, fun h => ⟨⟨hxy.1, hxy.2, h.1⟩, h.2⟩⟩
  · rw [if_neg hxy]
    refine Finset.sum_eq_zero fun B _ => if_neg ?_
    rw [allH_cons, allH_cons]
    exact fun h => hxy ⟨h.1.1, h.1.2.1⟩

theorem aN_one : aN 1 = ∑ x : Row, if H x then 1 else 0 := by
  classical
  rw [aN_sum, Fintype.sum_equiv (Fin.consEquiv fun _ => Row).symm _
    (fun p => if AllH (Fin.cons p.1 p.2 : Fin 1 → Row) ∧
      Chain (Fin.cons p.1 p.2 : Fin 1 → Row) then 1 else 0) (fun A => by simp),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_unique]
  refine if_congr ?_ rfl rfl
  rw [allH_cons]
  exact ⟨fun h => h.1.1, fun h => ⟨⟨h, fun i => i.elim0⟩, fun i hi => by omega⟩⟩

end OMA.Helpers
namespace OMA.Helpers

open OMA.S_oeis_a207258 Finset


def row (c : Fin 128) : Row := fun j => ⟨c.val / 2 ^ (6 - j.val) % 2, Nat.mod_lt _ (by norm_num)⟩


def code (z : Row) : ℕ := ∑ j : Fin 7, (z j : ℕ) * 2 ^ (6 - j.val)

theorem code_row : ∀ c : Fin 128, code (row c) = c := by
  decide +kernel

theorem row_injective : Function.Injective row := fun a b h =>
  Fin.ext (by rw [← code_row a, ← code_row b, h])

theorem row_surjective : Function.Surjective row :=
  ((Fintype.bijective_iff_injective_and_card row).2 ⟨row_injective, by simp⟩).2

def vc : Fin 42 → Fin 128 := ![0, 1, 3, 6, 7, 12, 14, 15, 24, 25, 28, 30, 31, 48, 49, 51, 56, 57, 60, 62, 63, 64, 65, 67, 70, 71, 76, 78, 79, 96, 97, 99, 102, 103, 112, 113, 115, 120, 121, 124, 126, 127]

def polys : Fin 17 → Fin 8 → ℕ := ![
  ![1, 0, 0, 0, 0, 0, 0, 0],
  ![1, 1, 0, 0, 0, 0, 0, 0],
  ![1, 2, 1, 0, 0, 0, 0, 0],
  ![1, 3, 2, 0, 0, 0, 0, 0],
  ![1, 4, 4, 1, 0, 0, 0, 0],
  ![1, 5, 7, 3, 0, 0, 0, 0],
  ![1, 6, 9, 4, 0, 0, 0, 0],
  ![1, 7, 12, 6, 0, 0, 0, 0],
  ![1, 7, 12, 7, 1, 0, 0, 0],
  ![1, 8, 19, 18, 6, 0, 0, 0],
  ![1, 9, 20, 16, 4, 0, 0, 0],
  ![1, 10, 25, 24, 8, 0, 0, 0],
  ![1, 12, 32, 32, 12, 1, 0, 0],
  ![1, 14, 49, 70, 44, 10, 0, 0],
  ![1, 15, 50, 64, 33, 5, 0, 0],
  ![1, 20, 79, 121, 81, 21, 1, 0],
  ![1, 41, 260, 624, 696, 364, 74, 2]]

def pid (_i k : Fin 42) : Fin 17 := (![0, 1, 2, 1, 4, 1, 3, 8, 1, 3, 3, 6, 12, 1, 3, 5, 3, 7, 6, 11, 15, 1, 3, 5, 3, 10, 3, 7, 14, 2, 5, 9, 5, 13, 4, 10, 13, 8, 14, 12, 15, 16]) k

def e (i : Fin 42) : Row := row (vc i)

theorem vc_injective : Function.Injective vc := by
  decide +kernel

theorem H_row : ∀ c : Fin 128, H (row c) ↔ ∃ i : Fin 42, vc i = c := by
  decide +kernel

theorem H_iff (z : Row) : H z ↔ ∃ i, e i = z := by
  obtain ⟨c, rfl⟩ := row_surjective z
  rw [H_row]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, by rw [e, hi]⟩, fun ⟨i, hi⟩ => ⟨i, row_injective hi⟩⟩

theorem e_injective : Function.Injective e := row_injective.comp vc_injective

theorem sum_H (f : Row → ℕ) : (∑ z : Row, if H z then f z else 0) = ∑ i : Fin 42, f (e i) := by
  rw [← Finset.sum_filter]
  have hs : (Finset.univ.filter fun z => H z) = Finset.univ.image e := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact H_iff z
  rw [hs, Finset.sum_image (fun i _ k _ h => e_injective h)]


def G : ℕ → Fin 42 → Fin 42 → ℕ
  | 0, _, _ => 1
  | m + 1, i, k => ∑ l : Fin 42, if V (e i) (e k) (e l) then G m k l else 0

theorem T_eq_G (m : ℕ) : ∀ i k : Fin 42, T m (e i) (e k) = G m i k := by
  induction m with
  | zero => intro i k; rw [T_zero]; rfl
  | succ m ih =>
    intro i k
    rw [T_succ]
    simp only [ite_and]
    rw [sum_H (fun z => if V (e i) (e k) z then T m (e k) z else 0)]
    simp only [G]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ih k l]


def Pc (i k : Fin 42) : Fin 8 → ℕ := polys (pid i k)


def ev (c : Fin 8 → ℕ) (m : ℕ) : ℕ := ∑ d : Fin 8, c d * m.choose d


def nx (c : Fin 8 → ℕ) (d : Fin 8) : ℕ := if h : d.val + 1 < 8 then c ⟨d.val + 1, h⟩ else 0

theorem ev_succ (c : Fin 8 → ℕ) (m : ℕ) :
    ev c (m + 1) = ∑ d : Fin 8, (c d + nx c d) * m.choose d := by
  simp only [ev, nx, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [Nat.choose_succ_succ]
  ring

theorem base_check : ∀ i k : Fin 42, Pc i k 0 = 1 := by
  decide +kernel


def SC (i : Fin 42) : Prop :=
  ∀ k : Fin 42, ∀ d : Fin 8,
    (∑ l : Fin 42, if V (e i) (e k) (e l) then Pc k l d else 0) = Pc i k d + nx (Pc i k) d

instance decSC (i : Fin 42) : Decidable (SC i) := by
  unfold SC
  infer_instance

theorem sc0 : SC 0 := by
  decide +kernel

theorem step_check (i : Fin 42) : SC i := by
  exact sc0

end OMA.Helpers
namespace OMA.Helpers

open OMA.S_oeis_a207258 Finset

theorem G_eq (m : ℕ) : ∀ i k : Fin 42, G m i k = ev (Pc i k) m := by
  induction m with
  | zero =>
    intro i k
    simp [G, ev, Fin.sum_univ_succ, base_check]
  | succ m ih =>
    intro i k
    rw [ev_succ]
    have h1 : ∀ d : Fin 8, Pc i k d + nx (Pc i k) d =
        ∑ l : Fin 42, if V (e i) (e k) (e l) then Pc k l d else 0 :=
      fun d => (step_check i k d).symm
    simp only [h1, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [G, ih]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · rfl
    · simp


def Sv : Fin 8 → ℕ := ![1764,12642,37128,55440,44520,18396,3192,84]

theorem sum_check : ∀ d : Fin 8, (∑ i : Fin 42, ∑ k : Fin 42, Pc i k d) = Sv d := by
  decide +kernel

theorem aN_two (n : ℕ) : aN (n + 2) = ∑ d : Fin 8, Sv d * n.choose d := by
  rw [aN_eq]
  have h1 : ∀ x : Row, (∑ y : Row, if H x ∧ H y then T n x y else 0) =
      if H x then ∑ y : Row, (if H y then T n x y else 0) else 0 := by
    intro x
    by_cases hx : H x
    · simp only [hx, true_and, if_true]
    · simp only [hx, false_and, if_false, Finset.sum_const_zero]
  simp only [h1]
  rw [sum_H]
  simp only [sum_H, T_eq_G, G_eq, ev]
  simp only [← sum_check, Finset.sum_mul]
  calc (∑ i : Fin 42, ∑ k : Fin 42, ∑ d : Fin 8, Pc i k d * n.choose d)
      = ∑ i : Fin 42, ∑ d : Fin 8, ∑ k : Fin 42, Pc i k d * n.choose d :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ d : Fin 8, ∑ i : Fin 42, ∑ k : Fin 42, Pc i k d * n.choose d := Finset.sum_comm

theorem aN_one' : aN 1 = 42 := by
  rw [aN_one, sum_H (fun _ => 1)]
  simp

theorem chq (m d : ℕ) :
    (m.choose d : ℚ) = (descPochhammer ℚ d).eval (m : ℚ) / (d.factorial : ℚ) :=
  Nat.cast_choose_eq_descPochhammer_div ℚ m d


theorem closed (n : ℕ) (hn : 1 ≤ n) :
    60 * (aN n : ℚ) = (n : ℚ)^7 + 231 * n^6 + 2527 * n^5 + 1785 * n^4 - 2576 * n^3 + 504 * n^2 + 48 * n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    rw [aN_one']
    norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [aN_two]
    push_cast
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, chq]
    simp [Sv, descPochhammer_succ_eval, Nat.factorial]
    ring

theorem closedQ (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = ((n : ℚ)^7 + 231 * n^6 + 2527 * n^5 + 1785 * n^4 - 2576 * n^3 + 504 * n^2 + 48 * n) / 60 := by
  rw [a_eq_aN, ← closed n hn]
  push_cast
  ring

theorem recurrence (n : ℕ) (hn : 9 ≤ n) :
    (a n : ℚ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) +
      56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8) := by
  rw [closedQ n (by omega), closedQ (n - 1) (by omega), closedQ (n - 2) (by omega),
    closedQ (n - 3) (by omega), closedQ (n - 4) (by omega), closedQ (n - 5) (by omega),
    closedQ (n - 6) (by omega), closedQ (n - 7) (by omega), closedQ (n - 8) (by omega)]
  push_cast [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
    show 4 ≤ n by omega, show 5 ≤ n by omega, show 6 ≤ n by omega, show 7 ≤ n by omega, show 8 ≤ n by omega]
  ring

open PowerSeries in
theorem gen_fun :
    PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * ((1 - X) ^ 8 : PowerSeries ℚ) =
      42 * X * (1 + 34 * X + 35 * X ^ 2 - 96 * X ^ 3 + 15 * X ^ 4 + 14 * X ^ 5 - X ^ 6) := by
  set F : ℕ → ℚ := fun n => if n < 1 then 0 else (a n : ℚ) with hF
  have key : PowerSeries.mk F * (1 - X) ^ 8 = C 1 * (PowerSeries.mk F * X ^ 0) - C 8 * (PowerSeries.mk F * X ^ 1) + C 28 * (PowerSeries.mk F * X ^ 2) - C 56 * (PowerSeries.mk F * X ^ 3) + C 70 * (PowerSeries.mk F * X ^ 4) - C 56 * (PowerSeries.mk F * X ^ 5) + C 28 * (PowerSeries.mk F * X ^ 6) - C 8 * (PowerSeries.mk F * X ^ 7) + C 1 * (PowerSeries.mk F * X ^ 8) := by
    simp only [map_one, map_ofNat]
    ring
  have hrhs : (42 : ℚ⟦X⟧) * X * (1 + 34 * X + 35 * X ^ 2 - 96 * X ^ 3 + 15 * X ^ 4 + 14 * X ^ 5 - X ^ 6) = C 42 * X ^ 1 + C 1428 * X ^ 2 + C 1470 * X ^ 3 - C 4032 * X ^ 4 + C 630 * X ^ 5 + C 588 * X ^ 6 - C 42 * X ^ 7 := by
    simp only [map_ofNat]
    ring
  rw [key, hrhs]
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  by_cases hk : k < 9
  · interval_cases k <;> norm_num [hF, closedQ]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 9 := ⟨k - 9, by omega⟩
    have r := recurrence (j + 9) (by omega)
    simp only [show j + 9 - 1 = j + 8 by omega, show j + 9 - 2 = j + 7 by omega, show j + 9 - 3 = j + 6 by omega, show j + 9 - 4 = j + 5 by omega, show j + 9 - 5 = j + 4 by omega, show j + 9 - 6 = j + 3 by omega, show j + 9 - 7 = j + 2 by omega, show j + 9 - 8 = j + 1 by omega] at r
    simp only [show 0 ≤ j + 9 by omega, show 1 ≤ j + 9 by omega, show 2 ≤ j + 9 by omega, show 3 ≤ j + 9 by omega, show 4 ≤ j + 9 by omega, show 5 ≤ j + 9 by omega, show 6 ≤ j + 9 by omega, show 7 ≤ j + 9 by omega, show 8 ≤ j + 9 by omega, show j + 9 - 0 = j + 9 by omega, show j + 9 - 1 = j + 8 by omega, show j + 9 - 2 = j + 7 by omega, show j + 9 - 3 = j + 6 by omega, show j + 9 - 4 = j + 5 by omega, show j + 9 - 5 = j + 4 by omega, show j + 9 - 6 = j + 3 by omega, show j + 9 - 7 = j + 2 by omega, show j + 9 - 8 = j + 1 by omega, show ¬ (j + 9 = 1) by omega, show ¬ (j + 9 = 2) by omega, show ¬ (j + 9 = 3) by omega, show ¬ (j + 9 = 4) by omega, show ¬ (j + 9 = 5) by omega, show ¬ (j + 9 = 6) by omega, show ¬ (j + 9 = 7) by omega, show ¬ (j + 1 < 1) by omega, show ¬ (j + 2 < 1) by omega, show ¬ (j + 3 < 1) by omega, show ¬ (j + 4 < 1) by omega, show ¬ (j + 5 < 1) by omega, show ¬ (j + 6 < 1) by omega, show ¬ (j + 7 < 1) by omega, show ¬ (j + 8 < 1) by omega, show ¬ (j + 9 < 1) by omega, if_true, if_false, hF]
    linarith

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a207258.main :=
  ⟨OMA.Helpers.gen_fun, OMA.Helpers.recurrence⟩