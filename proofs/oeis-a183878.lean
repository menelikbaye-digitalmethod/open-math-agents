import OMAStatements.S_oeis_a183878
import Mathlib

/-!
Proof of the conjectures of OEIS A183878 (closed form of V. Kotesovec, g.f. and recurrence of
C. Barker).

Method: whether a word over Z/4 is valid depends only on how often each letter occurs, capped at
3 for the letter 0 and at 2 for the others. A word is therefore tracked by its capped count vector, a
state among 108; the words of each
length are counted by the corresponding transfer matrix, the order-7 recurrence is checked on the
row vectors by kernel evaluation, and the closed form and g.f. follow from it and the first values.
-/

namespace OMA.Helpers_a183878

open Finset

section Gen
variable {K : ℕ} (M : Fin K → Fin K → ℤ)

def stepF (v : Fin K → ℤ) : Fin K → ℤ := fun j => ∑ i, M i j * v i

def itF : ℕ → (Fin K → ℤ) → (Fin K → ℤ)
  | 0, v => v
  | n + 1, v => stepF M (itF n v)

theorem itF_add (m n : ℕ) (v : Fin K → ℤ) : itF M (m + n) v = itF M m (itF M n v) := by
  induction m with
  | zero => simp [itF]
  | succ m ih => rw [show m + 1 + n = (m + n) + 1 by omega]; simp only [itF, ih]

theorem getD_map_finRange (g : Fin K → ℤ) (j : Fin K) :
    ((List.finRange K).map g).getD j 0 = g j := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

def stepR (g : Fin K → ℤ) : Fin K → ℤ := fun i => ∑ j, M i j * g j

def itR : ℕ → (Fin K → ℤ) → (Fin K → ℤ)
  | 0, g => g
  | t + 1, g => itR t (stepR M g)

theorem adj (t : ℕ) : ∀ (f v : Fin K → ℤ), ∑ j, f j * itF M t v j = ∑ i, itR M t f i * v i := by
  induction t with
  | zero => intro f v; rfl
  | succ t ih =>
    intro f v
    rw [show itR M (t + 1) f = itR M t (stepR M f) from rfl, ← ih]
    simp only [itF, stepF, stepR, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

def stepRL (g : List ℤ) : List ℤ := (List.finRange K).map fun i => ∑ j : Fin K, M i j * g.getD j 0

def itRL : ℕ → List ℤ → List ℤ
  | 0, g => g
  | t + 1, g => itRL t (stepRL M g)

theorem itRL_eq (t : ℕ) : ∀ (g : List ℤ) (i : Fin K), (itRL M t g).getD i 0 = itR M t (fun j => g.getD j 0) i := by
  induction t with
  | zero => intro g i; rfl
  | succ t ih =>
    intro g i
    rw [show itRL M (t + 1) g = itRL M t (stepRL M g) from rfl, ih]
    show itR M t _ i = itR M t (stepR M _) i
    congr 1
    funext j
    rw [stepRL, getD_map_finRange]
    rfl

/-- the row vector of the recurrence `Σ_l cs_l u(n + m + l) = 0` -/
def chkL (cs fL : List ℤ) (m : ℕ) : Bool :=
  (List.finRange K).all fun i => (∑ l ∈ Finset.range cs.length, cs.getD l 0 * (itRL M (m + l) fL).getD i 0) == 0

theorem rec_of_check (cs fL : List ℤ) (m : ℕ) (h : chkL M cs fL m = true) (v : Fin K → ℤ) (n : ℕ) :
    ∑ l ∈ Finset.range cs.length, cs.getD l 0 * (∑ j : Fin K, fL.getD (j : ℕ) 0 * itF M (n + m + l) v j) = 0 := by
  unfold chkL at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq, itRL_eq] at h
  have e : ∀ l, ∑ j : Fin K, fL.getD (j : ℕ) 0 * itF M (n + m + l) v j =
      ∑ i, itR M (m + l) (fun j : Fin K => fL.getD (j : ℕ) 0) i * itF M n v i := by
    intro l; rw [show n + m + l = (m + l) + n by omega, itF_add, adj]
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := h i
  calc ∑ l ∈ Finset.range cs.length, cs.getD l 0 * (itR M (m + l) (fun j : Fin K => fL.getD (j : ℕ) 0) i * itF M n v i)
      = (∑ l ∈ Finset.range cs.length, cs.getD l 0 * itR M (m + l) (fun j : Fin K => fL.getD (j : ℕ) 0) i) * itF M n v i := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => ?_; ring
    _ = 0 := by rw [this, zero_mul]

end Gen

/-- the number of occurrences of the letter u in w -/
def cnt4 {m : ℕ} (w : Fin m → Fin 4) (u : Fin 4) : ℕ := (univ.filter fun i => w i = u).card

/-- the cap of the count of the letter u: 3 for the letter 0, 2 for the others -/
def cap (u : Fin 4) : ℕ := if u = 0 then 3 else 2

/-- the place value of the digit u in the mixed radix (4, 3, 3, 3) -/
def pl (u : Fin 4) : ℕ := if u = 0 then 1 else 4 * 3 ^ ((u : ℕ) - 1)

/-- the digit u of a state -/
def dec (s : Fin 108) (u : Fin 4) : ℕ := (s : ℕ) / pl u % (cap u + 1)

theorem enc_lt (f : Fin 4 → ℕ) (hf : ∀ u, f u ≤ cap u) : ∑ u : Fin 4, pl u * f u < 108 := by
  have h0 := hf 0; have h1 := hf 1; have h2 := hf 2; have h3 := hf 3
  simp only [Fin.sum_univ_four, pl, cap] at *
  simp at *
  omega

/-- the state of a word: its letter counts capped, as mixed-radix digits -/
def st {m : ℕ} (w : Fin m → Fin 4) : Fin 108 :=
  ⟨∑ u : Fin 4, pl u * min (cnt4 w u) (cap u), enc_lt _ fun u => min_le_right _ _⟩

theorem digit (f : Fin 4 → ℕ) (hf : ∀ u, f u ≤ cap u) (u : Fin 4) :
    (∑ v : Fin 4, pl v * f v) / pl u % (cap u + 1) = f u := by
  have h0 := hf 0; have h1 := hf 1; have h2 := hf 2; have h3 := hf 3
  simp only [Fin.sum_univ_four, pl, cap] at *
  fin_cases u <;> simp at * <;> omega

theorem dec_st {m : ℕ} (w : Fin m → Fin 4) (u : Fin 4) : dec (st w) u = min (cnt4 w u) (cap u) := by
  unfold dec st
  exact digit (fun u => min (cnt4 w u) (cap u)) (fun u => min_le_right _ _) u

/-- the successor state after appending the letter v -/
def succ (s : Fin 108) (v : Fin 4) : Fin 108 :=
  ⟨∑ u : Fin 4, pl u * min (dec s u + if u = v then 1 else 0) (cap u), enc_lt _ fun u => min_le_right _ _⟩

theorem cnt4_snoc {m : ℕ} (w : Fin m → Fin 4) (v u : Fin 4) :
    cnt4 (Fin.snoc (α := fun _ => Fin 4) w v) u = cnt4 w u + if u = v then 1 else 0 := by
  unfold cnt4
  rw [card_filter, card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  by_cases h : u = v
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]

theorem st_snoc {m : ℕ} (w : Fin m → Fin 4) (v : Fin 4) :
    st (Fin.snoc (α := fun _ => Fin 4) w v) = succ (st w) v := by
  apply Fin.ext
  show ∑ u : Fin 4, pl u * min (cnt4 (Fin.snoc (α := fun _ => Fin 4) w v) u) (cap u) =
    ∑ u : Fin 4, pl u * min (dec (st w) u + if u = v then 1 else 0) (cap u)
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [cnt4_snoc, dec_st]
  congr 1
  have : cap u ≤ 3 := by unfold cap; split_ifs <;> omega
  split_ifs <;> omega

/-! validity in terms of counts -/

theorem one_iff {m : ℕ} (w : Fin m → Fin 4) (i : Fin m) (x : Fin 4) :
    (∃ j, j ≠ i ∧ w j = x) ↔ 1 + (if x = w i then 1 else 0) ≤ cnt4 w x := by
  have e : ((univ.filter fun j => w j = x).erase i).card + (if x = w i then 1 else 0) = cnt4 w x := by
    unfold cnt4
    split_ifs with h
    · rw [card_erase_of_mem (by simp [h])]
      have : 0 < (univ.filter fun j => w j = x).card := card_pos.mpr ⟨i, by simp [h]⟩
      omega
    · rw [erase_eq_of_notMem (by simp [Ne.symm h]), add_zero]
  constructor
  · rintro ⟨j, hj, hx⟩
    have : 0 < ((univ.filter fun j => w j = x).erase i).card := card_pos.mpr ⟨j, by simp [hj, hx]⟩
    omega
  · intro h
    obtain ⟨j, hj⟩ := card_pos.mp (show 0 < ((univ.filter fun j => w j = x).erase i).card by omega)
    simp only [mem_erase, mem_filter, mem_univ, true_and] at hj
    exact ⟨j, hj.1, hj.2⟩

theorem two_iff {m : ℕ} (w : Fin m → Fin 4) (i : Fin m) (x : Fin 4) :
    (∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ w j = x ∧ w k = x) ↔ 2 + (if x = w i then 1 else 0) ≤ cnt4 w x := by
  have e : ((univ.filter fun j => w j = x).erase i).card + (if x = w i then 1 else 0) = cnt4 w x := by
    unfold cnt4
    split_ifs with h
    · rw [card_erase_of_mem (by simp [h])]
      have : 0 < (univ.filter fun j => w j = x).card := card_pos.mpr ⟨i, by simp [h]⟩
      omega
    · rw [erase_eq_of_notMem (by simp [Ne.symm h]), add_zero]
  constructor
  · rintro ⟨j, k, hj, hk, hjk, hx, hy⟩
    have : 1 < ((univ.filter fun j => w j = x).erase i).card :=
      one_lt_card.mpr ⟨j, by simp [hj, hx], k, by simp [hk, hy], hjk⟩
    omega
  · intro h
    obtain ⟨j, hj, k, hk, hjk⟩ := one_lt_card.mp (show 1 < ((univ.filter fun j => w j = x).erase i).card by omega)
    simp only [mem_erase, mem_filter, mem_univ, true_and] at hj hk
    exact ⟨j, k, hj.1, hk.1, hjk, hj.2, hk.2⟩

/-- the condition for the letter v given the counts c, through the first summand x -/
def Cnd (c : Fin 4 → ℕ) (v x : Fin 4) : Prop :=
  (x ≠ v - x ∧ 1 + (if x = v then 1 else 0) ≤ c x ∧ 1 + (if v - x = v then 1 else 0) ≤ c (v - x)) ∨
    (x = v - x ∧ 2 + (if x = v then 1 else 0) ≤ c x)

theorem pos_iff {m : ℕ} (w : Fin m → Fin 4) (i : Fin m) :
    (∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ w j + w k = w i) ↔ ∃ x, Cnd (cnt4 w) (w i) x := by
  constructor
  · rintro ⟨j, k, hj, hk, hjk, hs⟩
    have hy : w k = w i - w j := eq_sub_of_add_eq' hs
    refine ⟨w j, ?_⟩
    by_cases hxy : w j = w i - w j
    · right
      refine ⟨hxy, (two_iff w i (w j)).mp ⟨j, k, hj, hk, hjk, rfl, hy.trans hxy.symm⟩⟩
    · left
      exact ⟨hxy, (one_iff w i (w j)).mp ⟨j, hj, rfl⟩, (one_iff w i (w i - w j)).mp ⟨k, hk, hy⟩⟩
  · rintro ⟨x, ⟨hxy, h1, h2⟩ | ⟨hxy, h1⟩⟩
    · obtain ⟨j, hj, hjx⟩ := (one_iff w i x).mpr h1
      obtain ⟨k, hk, hky⟩ := (one_iff w i (w i - x)).mpr h2
      refine ⟨j, k, hj, hk, ?_, ?_⟩
      · intro e; subst e; exact hxy (hjx.symm.trans hky)
      · rw [hjx, hky]; abel
    · obtain ⟨j, k, hj, hk, hjk, hjx, hkx⟩ := (two_iff w i x).mpr h1
      refine ⟨j, k, hj, hk, hjk, ?_⟩
      rw [hjx, hkx]; nth_rewrite 2 [hxy]; abel

/-- the acceptance condition on states -/
def acc (s : Fin 108) : Prop := ∀ v : Fin 4, 1 ≤ dec s v → ∃ x, Cnd (dec s) v x

instance : DecidablePred acc := fun s => by unfold acc Cnd; infer_instance

theorem two_le_cap (x : Fin 4) : 2 ≤ cap x := by unfold cap; split_ifs <;> omega

theorem cap_two (v x : Fin 4) (h : x = v - x) : 2 + (if x = v then 1 else 0) ≤ cap x := by
  revert h; revert v x; decide

theorem valid_iff {m : ℕ} (w : Fin m → Fin 4) : OMA.S_oeis_a183878.Valid w ↔ acc (st w) := by
  have hc : ∀ x, ∀ k ≤ cap x, (k ≤ dec (st w) x ↔ k ≤ cnt4 w x) := fun x k hk => by
    rw [dec_st]; omega
  have hC : ∀ v x, Cnd (dec (st w)) v x ↔ Cnd (cnt4 w) v x := by
    intro v x
    unfold Cnd
    have t1 := two_le_cap x; have t2 := two_le_cap (v - x)
    rw [hc x _ (by split_ifs <;> omega), hc (v - x) _ (by split_ifs <;> omega)]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, (hc x _ (cap_two v x h1)).mp h2⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, (hc x _ (cap_two v x h1)).mpr h2⟩
  unfold OMA.S_oeis_a183878.Valid acc
  simp only [hC, pos_iff]
  constructor
  · intro h v hv
    rw [hc v 1 (by have := two_le_cap v; omega)] at hv
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (univ.filter fun i => w i = v).card from hv)
    simp only [mem_filter, mem_univ, true_and] at hi
    rw [← hi]; exact h i
  · intro h i
    apply h
    rw [hc _ 1 (by have := two_le_cap (w i); omega)]
    exact card_pos.mpr ⟨i, by simp⟩

/-! counting words by state -/

def cntW (m : ℕ) (s : Fin 108) : ℕ := (univ.filter fun w : Fin m → Fin 4 => st w = s).card

theorem sum_fiber {m : ℕ} (g : Fin 108 → ℕ) :
    ∑ w : Fin m → Fin 4, g (st w) = ∑ s, cntW m s * g s := by
  rw [← Finset.sum_fiberwise (s := univ) (g := st) (f := fun w => g (st w))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [cntW, card_eq_sum_ones, Finset.sum_mul, one_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  simp only [mem_filter] at hw
  rw [hw.2]

def MZ (s s' : Fin 108) : ℤ := ((univ.filter fun v : Fin 4 => succ s v = s').card : ℤ)

theorem cntW_succ (m : ℕ) (s' : Fin 108) : (cntW (m + 1) s' : ℤ) = ∑ s, MZ s s' * cntW m s := by
  have h1 : cntW (m + 1) s' = ∑ w : Fin m → Fin 4, (univ.filter fun v : Fin 4 => succ (st w) v = s').card := by
    unfold cntW
    rw [card_filter, ← Fintype.sum_equiv (Fin.snocEquiv fun _ => Fin 4) _ _ (fun _ => rfl),
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [card_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    show (if st (Fin.snoc (α := fun _ => Fin 4) w v) = s' then 1 else 0) = _
    rw [st_snoc]
  rw [h1, sum_fiber (fun s => (univ.filter fun v : Fin 4 => succ s v = s').card)]
  push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [MZ]; ring

theorem cntW_zero (s : Fin 108) : cntW 0 s = if s = 0 then 1 else 0 := by
  have h : ∀ w : Fin 0 → Fin 4, st w = 0 := fun w => by
    apply Fin.ext; simp [st, cnt4]
  unfold cntW
  split_ifs with hs
  · subst hs; rw [card_eq_one]
    refine ⟨Fin.elim0, ?_⟩
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_singleton, h]
    exact ⟨fun _ => funext fun i => i.elim0, fun _ => trivial⟩
  · rw [card_eq_zero, filter_eq_empty_iff]; intro w _; rw [h]; exact Ne.symm hs

def e0 : Fin 108 → ℤ := fun s => if s = 0 then 1 else 0

theorem cnt_itF (m : ℕ) (s : Fin 108) : (cntW m s : ℤ) = itF MZ m e0 s := by
  induction m generalizing s with
  | zero => rw [cntW_zero, itF, e0]; split_ifs <;> simp
  | succ m ih => rw [cntW_succ, itF, stepF]; exact Finset.sum_congr rfl fun i _ => by rw [ih]

def wF : Fin 108 → ℤ := fun s => if acc s then 1 else 0

theorem a_eq (n : ℕ) : (OMA.S_oeis_a183878.a n : ℤ) = itR MZ (n + 2) wF 0 := by
  have h1 : OMA.S_oeis_a183878.a n = ∑ w : Fin (n + 2) → Fin 4, (if acc (st w) then 1 else 0) := by
    unfold OMA.S_oeis_a183878.a
    rw [card_filter]
    exact Finset.sum_congr rfl fun w _ => by simp only [valid_iff]
  rw [h1, sum_fiber (fun s => if acc s then 1 else 0)]
  push_cast
  have := adj MZ (n + 2) wF e0
  have e : ∑ i, itR MZ (n + 2) wF i * e0 i = itR MZ (n + 2) wF 0 := by
    rw [Finset.sum_eq_single (0 : Fin 108)]
    · simp [e0]
    · intro b _ hb; simp [e0, hb]
    · simp
  rw [← e, ← this]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [cnt_itF, wF]
  split_ifs <;> simp [mul_comm]

/-! sparse row iteration -/

def stepS (g : List ℤ) : List ℤ := (List.finRange 108).map fun s => ∑ v : Fin 4, g.getD (succ s v : ℕ) 0

def itS : ℕ → List ℤ → List ℤ
  | 0, g => g
  | t + 1, g => itS t (stepS g)

theorem stepRL_eq (g : List ℤ) : stepRL MZ g = stepS g := by
  unfold stepRL stepS
  congr 1
  funext s
  unfold MZ
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_ite_eq]
  simp

theorem itRL_eq' (t : ℕ) : ∀ g : List ℤ, itRL MZ t g = itS t g := by
  induction t with
  | zero => intro g; rfl
  | succ t ih => intro g; rw [show itRL MZ (t + 1) g = itRL MZ t (stepRL MZ g) from rfl, ih, stepRL_eq]; rfl

def wL : List ℤ := (List.finRange 108).map wF

def chkS (cs fL : List ℤ) (m : ℕ) : Bool :=
  (List.finRange 108).all fun i => (∑ l ∈ Finset.range cs.length, cs.getD l 0 * (itS (m + l) fL).getD i 0) == 0

set_option maxHeartbeats 4000000 in
theorem chk : chkL MZ [-16, 84, -184, 217, -148, 58, -12, 1] wL 5 = true := by
  have : chkS [-16, 84, -184, 217, -148, 58, -12, 1] wL 5 = true := by decide +kernel
  unfold chkL; simp only [itRL_eq']; exact this

def U (t : ℕ) : ℤ := ∑ j : Fin 108, wF j * itF MZ t e0 j

theorem U_eq (t : ℕ) : U t = (itS t wL).getD 0 0 := by
  unfold U
  rw [adj, Finset.sum_eq_single (0 : Fin 108) (fun b _ hb => by simp [e0, hb]) (by simp)]
  simp only [e0, if_true, mul_one]
  rw [← itRL_eq']
  have := itRL_eq MZ t wL 0
  rw [show ((0 : Fin 108) : ℕ) = 0 from rfl] at this
  rw [this]
  congr 1
  funext j
  rw [wL, getD_map_finRange]

theorem a_U (n : ℕ) : (OMA.S_oeis_a183878.a n : ℤ) = U (n + 2) := by
  rw [a_eq]
  unfold U
  rw [adj, Finset.sum_eq_single (0 : Fin 108) (fun b _ hb => by simp [e0, hb]) (by simp)]
  simp [e0]

theorem U_rec (k : ℕ) : -16 * U (k + 5) + 84 * U (k + 6) - 184 * U (k + 7) + 217 * U (k + 8) - 148 * U (k + 9) +
    58 * U (k + 10) - 12 * U (k + 11) + U (k + 12) = 0 := by
  have := rec_of_check MZ _ _ 5 chk e0 k
  simp only [List.length, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, List.getD_cons_succ,
    List.getD_cons_zero] at this
  have hw : ∀ j : Fin 108, wL.getD (j : ℕ) 0 = wF j := fun j => by rw [wL, getD_map_finRange]
  simp only [hw] at this
  unfold U
  linear_combination this

theorem U_vals : U 3 = 4 ∧ U 4 = 35 ∧ U 5 = 446 ∧ U 6 = 2827 ∧ U 7 = 13686 ∧ U 8 = 59859 ∧
    U 9 = 250198 ∧ U 10 = 1023347 ∧ U 11 = 4140830 := by
  simp only [U_eq]
  decide +kernel

open OMA.S_oeis_a183878

theorem a_rec (n : ℕ) (hn : 9 < n) : (a n : ℤ) = 12 * a (n - 1) - 58 * a (n - 2) + 148 * a (n - 3) - 217 * a (n - 4) +
        184 * a (n - 5) - 84 * a (n - 6) + 16 * a (n - 7) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
  simp only [show k + 10 - 1 = k + 9 by omega, show k + 10 - 2 = k + 8 by omega, show k + 10 - 3 = k + 7 by omega,
    show k + 10 - 4 = k + 6 by omega, show k + 10 - 5 = k + 5 by omega, show k + 10 - 6 = k + 4 by omega,
    show k + 10 - 7 = k + 3 by omega, a_U]
  linear_combination U_rec k

theorem vals : (a 1 : ℤ) = 4 ∧ (a 2 : ℤ) = 35 ∧ (a 3 : ℤ) = 446 ∧ (a 4 : ℤ) = 2827 ∧ (a 5 : ℤ) = 13686 ∧
    (a 6 : ℤ) = 59859 ∧ (a 7 : ℤ) = 250198 ∧ (a 8 : ℤ) = 1023347 ∧ (a 9 : ℤ) = 4140830 := by
  simp only [a_U]; exact U_vals

theorem closed (n : ℕ) (hn : 3 ≤ n) : (a n : ℤ) =
      4 ^ (n + 2) - (2 * (n : ℤ) + 7) * 2 ^ (n + 2) - 2 * (n : ℤ) ^ 3 - 9 * (n : ℤ) ^ 2 -
        10 * (n : ℤ) + 3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := vals
    by_cases hs : n ≤ 9
    · interval_cases n
      · rw [v3]; norm_num
      · rw [v4]; norm_num
      · rw [v5]; norm_num
      · rw [v6]; norm_num
      · rw [v7]; norm_num
      · rw [v8]; norm_num
      · rw [v9]; norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
      rw [a_rec (k + 10) (by omega)]
      simp only [show k + 10 - 1 = k + 9 by omega, show k + 10 - 2 = k + 8 by omega, show k + 10 - 3 = k + 7 by omega,
        show k + 10 - 4 = k + 6 by omega, show k + 10 - 5 = k + 5 by omega, show k + 10 - 6 = k + 4 by omega,
        show k + 10 - 7 = k + 3 by omega]
      rw [ih (k + 9) (by omega) (by omega), ih (k + 8) (by omega) (by omega), ih (k + 7) (by omega) (by omega),
        ih (k + 6) (by omega) (by omega), ih (k + 5) (by omega) (by omega), ih (k + 4) (by omega) (by omega),
        ih (k + 3) (by omega) (by omega)]
      push_cast
      ring

open PowerSeries in
theorem gf_eq : gf * ((1 - PowerSeries.X) ^ 4 * (1 - 2 * PowerSeries.X) ^ 2 * (1 - 4 * PowerSeries.X)) =
      PowerSeries.X * (4 - 13 * PowerSeries.X + 258 * PowerSeries.X ^ 2 -
        1087 * PowerSeries.X ^ 3 + 1318 * PowerSeries.X ^ 4 + 444 * PowerSeries.X ^ 5 -
        2040 * PowerSeries.X ^ 6 + 1536 * PowerSeries.X ^ 7 - 384 * PowerSeries.X ^ 8) := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := vals
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℤ, f = fun n => if n = 0 then 0 else (a n : ℤ) := ⟨_, rfl⟩
  have g0 : f 0 = 0 := by simp [hf]
  have g1 : f 1 = 4 := by rw [hf]; simp only [one_ne_zero, if_false]; exact v1
  have g2 : f 2 = 35 := by rw [hf]; simp only [OfNat.ofNat_ne_zero, if_false]; exact v2
  have g3 : f 3 = 446 := by rw [hf]; simp only [OfNat.ofNat_ne_zero, if_false]; exact v3
  have g4 : f 4 = 2827 := by rw [hf]; simp only [OfNat.ofNat_ne_zero, if_false]; exact v4
  have g5 : f 5 = 13686 := by rw [hf]; simp only [OfNat.ofNat_ne_zero, if_false]; exact v5
  have g6 : f 6 = 59859 := by rw [hf]; simp only [OfNat.ofNat_ne_zero, if_false]; exact v6
  have g7 : f 7 = 250198 := by rw [hf]; simp only [OfNat.ofNat_ne_zero, if_false]; exact v7
  have g8 : f 8 = 1023347 := by rw [hf]; simp only [OfNat.ofNat_ne_zero, if_false]; exact v8
  have g9 : f 9 = 4140830 := by rw [hf]; simp only [OfNat.ofNat_ne_zero, if_false]; exact v9
  have grec : ∀ k, 10 ≤ k → f k = 12 * f (k - 1) - 58 * f (k - 2) + 148 * f (k - 3) - 217 * f (k - 4) +
      184 * f (k - 5) - 84 * f (k - 6) + 16 * f (k - 7) := by
    intro k hk
    rw [hf]; simp only [show k ≠ 0 by omega, show k - 1 ≠ 0 by omega, show k - 2 ≠ 0 by omega,
      show k - 3 ≠ 0 by omega, show k - 4 ≠ 0 by omega, show k - 5 ≠ 0 by omega, show k - 6 ≠ 0 by omega,
      show k - 7 ≠ 0 by omega, if_false]
    exact a_rec k (by omega)
  have hgf : gf = PowerSeries.mk f := by rw [hf]; rfl
  rw [hgf]
  clear hf hgf
  set F : PowerSeries ℤ := PowerSeries.mk f with hF
  have hD : F * ((1 - X) ^ 4 * (1 - 2 * X) ^ 2 * (1 - 4 * X)) = C (1 : ℤ) * (F * X ^ 0) - C (12 : ℤ) * (F * X ^ 1) +
      C (58 : ℤ) * (F * X ^ 2) - C (148 : ℤ) * (F * X ^ 3) + C (217 : ℤ) * (F * X ^ 4) - C (184 : ℤ) * (F * X ^ 5) +
      C (84 : ℤ) * (F * X ^ 6) - C (16 : ℤ) * (F * X ^ 7) := by
    simp only [map_ofNat, map_one]; ring
  have hN : (X * (4 - 13 * X + 258 * X ^ 2 - 1087 * X ^ 3 + 1318 * X ^ 4 + 444 * X ^ 5 -
        2040 * X ^ 6 + 1536 * X ^ 7 - 384 * X ^ 8) : PowerSeries ℤ) =
      C (4 : ℤ) * X ^ 1 - C (13 : ℤ) * X ^ 2 + C (258 : ℤ) * X ^ 3 - C (1087 : ℤ) * X ^ 4 + C (1318 : ℤ) * X ^ 5 +
      C (444 : ℤ) * X ^ 6 - C (2040 : ℤ) * X ^ 7 + C (1536 : ℤ) * X ^ 8 - C (384 : ℤ) * X ^ 9 := by
    simp only [map_ofNat]; ring
  rw [hD, hN]
  ext k
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', hF, coeff_mk, Nat.sub_zero]
  rcases Nat.lt_or_ge k 10 with h | h
  · interval_cases k <;> simp only [coeff_C, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9] <;> norm_num
  · simp only [show 0 ≤ k by omega, show 1 ≤ k by omega, show 2 ≤ k by omega, show 3 ≤ k by omega,
      show 4 ≤ k by omega, show 5 ≤ k by omega, show 6 ≤ k by omega, show 7 ≤ k by omega,
      show 8 ≤ k by omega, show 9 ≤ k by omega,
      coeff_C, show k - 1 ≠ 0 by omega, show k - 2 ≠ 0 by omega, show k - 3 ≠ 0 by omega,
      show k - 4 ≠ 0 by omega, show k - 5 ≠ 0 by omega, show k - 6 ≠ 0 by omega, show k - 7 ≠ 0 by omega,
      show k - 8 ≠ 0 by omega, show k - 9 ≠ 0 by omega, show k ≠ 0 by omega, show k ≠ 1 by omega,
      show k ≠ 2 by omega, show k ≠ 3 by omega, show k ≠ 4 by omega, show k ≠ 5 by omega, show k ≠ 6 by omega,
      show k ≠ 7 by omega, show k ≠ 8 by omega, show k ≠ 9 by omega, if_true, if_false]
    linear_combination grec k h

end OMA.Helpers_a183878

open OMA.Helpers_a183878 in
theorem OMA.solution : type_of% @OMA.S_oeis_a183878.main :=
  ⟨by have := vals.1; exact_mod_cast this, by have := vals.2.1; exact_mod_cast this, closed, a_rec, gf_eq⟩
