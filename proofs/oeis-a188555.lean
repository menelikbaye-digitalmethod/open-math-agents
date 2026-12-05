import OMAStatements.S_oeis_a188555
import Mathlib

/-!
# oeis-a188555: counting the 4 X n arrays

Split an array (a list of columns) into its first column and the rest. All the conditions are a
condition on each column and a chain condition on consecutive columns, so the number of valid
arrays with a given first column satisfies a linear recursion over the next column. Its explicit
polynomial closed forms are checked by induction over the 16 possible first columns. Summing them
gives Hardin's polynomial for n >= 1, and the generating function (with a(0) = 1) and Barker's
recurrence follow from it.

Source: OEIS A188555, https://oeis.org/A188555.
-/
namespace OMA.P_oeis_a188555

open OMA.S_oeis_a188555

abbrev R := Fin 4 → Fin 2

lemma sumk (g : R → ℚ) : ∑ s : R, g s = ∑ y0 : Fin 2, ∑ y1 : Fin 2, ∑ y2 : Fin 2, ∑ y3 : Fin 2, g ![y0, y1, y2, y3] := by
  let e : Fin 2 × Fin 2 × Fin 2 × Fin 2 ≃ R :=
    ⟨fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2], fun f => (f 0, f 1, f 2, f 3), fun p => by simp,
      fun f => by ext i; fin_cases i <;> rfl⟩
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

def rowOK (c : R) : Prop := ∀ i : Fin 3, ¬ (c i.castSucc = 0 ∧ c i.succ = 1)

def adj (c d : R) : Prop := (∀ i, ¬ (c i = 0 ∧ d i = 1)) ∧
  ∀ i : Fin 3, ¬ (c i.castSucc = 0 ∧ d i.succ = 1) ∧ ¬ (d i.castSucc = 0 ∧ c i.succ = 1)

instance : DecidablePred rowOK := fun r => by unfold rowOK; infer_instance
instance (r s : R) : Decidable (adj r s) := by unfold adj; infer_instance

open Classical

def Pall (l : List R) : Prop := (∀ r ∈ l, rowOK r) ∧ l.IsChain adj

lemma isSol_iff (l : List R) : IsSolution l ↔ Pall l := by
  unfold IsSolution Pall rowOK adj
  first | exact Iff.rfl

lemma pall_cons_nil (r : R) : Pall [r] ↔ rowOK r := by
  simp [Pall]

lemma pall_cons_cons (r s : R) (m : List R) :
    Pall (r :: s :: m) ↔ (rowOK r ∧ adj r s) ∧ Pall (s :: m) := by
  unfold Pall
  rw [List.isChain_cons]
  simp only [List.mem_cons, forall_eq_or_imp, List.head?_cons, Option.mem_def,
    Option.some.injEq, forall_eq']
  tauto

def LL : ℕ → Finset (List R)
  | 0 => {[]}
  | n + 1 => ((Finset.univ : Finset R) ×ˢ LL n).image (fun p => p.1 :: p.2)

lemma mem_LL (n : ℕ) (l : List R) : l ∈ LL n ↔ l.length = n := by
  induction n generalizing l with
  | zero => simp [LL]
  | succ n ih =>
    cases l with
    | nil => simp [LL]
    | cons x m => simp [LL, ih]

lemma card_cons (n : ℕ) (Q : List R → Prop) [DecidablePred Q] :
    ((LL (n + 1)).filter Q).card = ∑ s : R, ((LL n).filter (fun m => Q (s :: m))).card := by
  rw [LL, Finset.filter_image, Finset.card_image_of_injective _ (by
    intro p q h; simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2)]
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.card_filter]

noncomputable def f (n : ℕ) (r : R) : ℕ := ((LL n).filter (fun l => Pall (r :: l))).card

lemma a_succ (n : ℕ) : a (n + 1) = ∑ r : R, f n r := by
  have e : {l : List R // l.length = n + 1 ∧ IsSolution l} ≃
      {l // l ∈ (LL (n + 1)).filter Pall} :=
    Equiv.subtypeEquivRight (fun l => by simp [mem_LL, isSol_iff])
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, card_cons]
  rfl

lemma a_zero : a 0 = 1 := by
  have e : {l : List R // l.length = 0 ∧ IsSolution l} ≃ {l // l ∈ (LL 0).filter Pall} :=
    Equiv.subtypeEquivRight (fun l => by simp [mem_LL, isSol_iff])
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  simp only [LL]
  rw [Finset.filter_singleton, if_pos (by simp [Pall])]
  rfl

lemma f_zero (r : R) : f 0 r = if rowOK r then 1 else 0 := by
  unfold f; simp only [LL]; rw [Finset.filter_singleton]
  by_cases h : rowOK r
  · rw [if_pos ((pall_cons_nil r).mpr h), if_pos h]; rfl
  · rw [if_neg (fun h' => h ((pall_cons_nil r).mp h')), if_neg h]; rfl

lemma f_succ (n : ℕ) (r : R) :
    f (n + 1) r = ∑ s : R, if rowOK r ∧ adj r s then f n s else 0 := by
  unfold f
  rw [card_cons]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [pall_cons_cons]
  split_ifs with h
  · congr 1; ext m; simp [h]
  · simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro m _ hm; exact h hm.1

def T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℚ → ℚ :=
  ![![![![(fun x : ℚ => (1 : ℚ) * x ^ 0), (fun x : ℚ => 0)], ![(fun x : ℚ => 0), (fun x : ℚ => 0)]], ![![(fun x : ℚ => 0), (fun x : ℚ => 0)], ![(fun x : ℚ => 0), (fun x : ℚ => 0)]]], ![![![(fun x : ℚ => (1 : ℚ) * x ^ 1 + (1 : ℚ) * x ^ 0), (fun x : ℚ => 0)], ![(fun x : ℚ => 0), (fun x : ℚ => 0)]], ![![(fun x : ℚ => ((1 : ℚ) / 2) * x ^ 2 + ((1 : ℚ) / 2) * x ^ 1 + (1 : ℚ) * x ^ 0), (fun x : ℚ => 0)], ![(fun x : ℚ => ((1 : ℚ) / 6) * x ^ 3 + ((5 : ℚ) / 6) * x ^ 1 + (1 : ℚ) * x ^ 0), (fun x : ℚ => ((1 : ℚ) / 24) * x ^ 4 + ((-1 : ℚ) / 12) * x ^ 3 + ((11 : ℚ) / 24) * x ^ 2 + ((7 : ℚ) / 12) * x ^ 1 + (1 : ℚ) * x ^ 0)]]]]

set_option maxHeartbeats 40000000 in
theorem f_closed (n : ℕ) : ∀ (i0 i1 i2 i3 : Fin 2), (f n ![i0, i1, i2, i3] : ℚ) = T i0 i1 i2 i3 n := by
  induction n with
  | zero =>
    intro i0 i1 i2 i3; rw [f_zero]
    fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;> simp +decide [T, rowOK]
  | succ n ih =>
    intro i0 i1 i2 i3; rw [f_succ]; push_cast
    rw [sumk]
    simp only [Fin.sum_univ_two]
    fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;>
      simp +decide only [rowOK, adj, if_true, if_false, add_zero, zero_add] <;>
      (try simp only [ih]) <;>
      simp [T] <;> ring

set_option maxHeartbeats 4000000 in
theorem a_closed (n : ℕ) (hn : 1 ≤ n) : (a n : ℚ) = ((1 : ℚ) / 24) * (n : ℚ) ^ 4 + ((-1 : ℚ) / 12) * (n : ℚ) ^ 3 + ((23 : ℚ) / 24) * (n : ℚ) ^ 2 + ((13 : ℚ) / 12) * (n : ℚ) ^ 1 + (3 : ℚ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [a_succ]; push_cast
  rw [sumk]
  simp only [Fin.sum_univ_two, f_closed]
  simp [T]
  ring

lemma av (j : ℕ) : (a (j + 1) : ℚ) = ((1 : ℚ) / 24) * ((j : ℚ) + 1) ^ 4 + ((-1 : ℚ) / 12) * ((j : ℚ) + 1) ^ 3 + ((23 : ℚ) / 24) * ((j : ℚ) + 1) ^ 2 + ((13 : ℚ) / 12) * ((j : ℚ) + 1) ^ 1 + (3 : ℚ) := by
  rw [a_closed (j + 1) (by omega)]; push_cast; ring

open PowerSeries in
theorem full :
    (∀ n ≥ 1, (a n : ℚ) = (1 / 24) * n ^ 4 - (1 / 12) * n ^ 3 + (23 / 24) * n ^ 2 + (13 / 12) * n + 3) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * (1 - X) ^ 5 =
      1 - 6 * X ^ 2 + 11 * X ^ 3 - 7 * X ^ 4 + 2 * X ^ 5) ∧
    (∀ n > 5, (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + 1 * a (n - 5)) := by
  refine ⟨fun n hn => by rw [a_closed n hn]; ring, ?_, fun n hn => ?_⟩
  · have hX : (PowerSeries.mk (fun n => (a n : ℚ))) * (1 - X) ^ 5 =
        PowerSeries.mk (fun n => (a n : ℚ)) + C (-5 : ℚ) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 1) + C (10 : ℚ) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 2) + C (-10 : ℚ) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 3) + C (5 : ℚ) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 4) + C (-1 : ℚ) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 5) := by
      simp only [map_neg, map_ofNat, map_one, neg_mul, one_mul]; ring
    rw [hX, show (1 - 6 * X ^ 2 + 11 * X ^ 3 - 7 * X ^ 4 + 2 * X ^ 5 : PowerSeries ℚ) = C (1 : ℚ) * X ^ 0 + C (-6 : ℚ) * X ^ 2 + C (11 : ℚ) * X ^ 3 + C (-7 : ℚ) * X ^ 4 + C (2 : ℚ) * X ^ 5 by
      simp only [map_neg, map_ofNat, map_one, neg_mul, pow_zero, mul_one]; ring]
    ext c
    simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk]
    rcases Nat.lt_or_ge c 6 with h | h
    · interval_cases c <;> simp [av, a_zero] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, c = m + 6 := ⟨c - 6, by omega⟩
      simp only [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show 1 ≤ m + 6 by omega, show 2 ≤ m + 6 by omega, show 3 ≤ m + 6 by omega, show 4 ≤ m + 6 by omega, show 5 ≤ m + 6 by omega, if_true, coeff_C]
      simp only [show m + 6 = (m + 5) + 1 by omega, show m + 5 = (m + 4) + 1 by omega, show m + 4 = (m + 3) + 1 by omega, show m + 3 = (m + 2) + 1 by omega, show m + 2 = (m + 1) + 1 by omega, show m + 1 = (m + 0) + 1 by omega, av]
      first | (push_cast; ring)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    simp only [show m + 6 - 1 = m + 4 + 1 by omega, show m + 6 - 2 = m + 3 + 1 by omega, show m + 6 - 3 = m + 2 + 1 by omega, show m + 6 - 4 = m + 1 + 1 by omega, show m + 6 - 5 = m + 0 + 1 by omega, show m + 6 = m + 5 + 1 by omega]
    qify
    simp only [av]; push_cast; ring

end OMA.P_oeis_a188555

theorem OMA.solution : type_of% @OMA.S_oeis_a188555.main := OMA.P_oeis_a188555.full
