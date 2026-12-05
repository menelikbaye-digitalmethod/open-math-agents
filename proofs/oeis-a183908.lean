import OMAStatements.S_oeis_a183908
import Mathlib

/-!
Proof of the conjectures of OEIS A183908 (g.f. and recurrence of C. Barker).

Method: a nondecreasing word is good when each entry is the sum mod 6 of two others; this depends
only on how often each letter occurs, capped at 3 for the letter 0 and at 2 for the others. A word is
therefore tracked by its capped count vector, a state among 972; the nondecreasing words of each
length (a letter may follow only letters not above it) are counted by the corresponding transfer
matrix, the order-6 recurrence is checked on the row vectors by kernel evaluation (with a linear-time
list implementation of one step of the iteration), and the g.f. follows from it and the first values.
-/

namespace OMA.Helpers_a183908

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

theorem itF_lin (n : ℕ) (v : Fin K → ℤ) (j : Fin K) :
    itF M n v j = ∑ i, v i * itF M n (Pi.single i 1) j := by
  induction n generalizing j with
  | zero =>
    simp only [itF, Pi.single_apply]
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  | succ n ih =>
    simp only [itF, stepF]
    simp_rw [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    ring

def stepL (v : List ℤ) : List ℤ := (List.finRange K).map fun j => ∑ i : Fin K, M i j * v.getD i 0

def itL : ℕ → List ℤ → List ℤ
  | 0, v => v
  | n + 1, v => stepL M (itL n v)

theorem getD_map_finRange (g : Fin K → ℤ) (j : Fin K) :
    ((List.finRange K).map g).getD j 0 = g j := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

theorem itL_eq (n : ℕ) (v : List ℤ) (j : Fin K) :
    (itL M n v).getD j 0 = itF M n (fun i => v.getD i 0) j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [itL, itF, stepL, stepF]
    rw [getD_map_finRange]
    simp_rw [ih]

def basisL (i : Fin K) : List ℤ := (List.finRange K).map fun k => if k = i then 1 else 0

theorem basisL_getD (i k : Fin K) : (basisL i).getD k 0 = (Pi.single i (1 : ℤ) : Fin K → ℤ) k := by
  unfold basisL
  rw [getD_map_finRange, Pi.single_apply]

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
def cnt4 {m : ℕ} (w : Fin m → Fin 6) (u : Fin 6) : ℕ := (univ.filter fun i => w i = u).card

/-- the cap of the count of the letter u: 3 for the letter 0, 2 for the others -/
def cap (u : Fin 6) : ℕ := if u = 0 then 3 else 2

/-- the place value of the digit u in the mixed radix (4, 3, 3, 3, 3) -/
def pl (u : Fin 6) : ℕ := if u = 0 then 1 else 4 * 3 ^ ((u : ℕ) - 1)

/-- the digit u of a state -/
def dec (s : ℕ) (u : Fin 6) : ℕ := s / pl u % (cap u + 1)

theorem enc_lt (f : Fin 6 → ℕ) (hf : ∀ u, f u ≤ cap u) : ∑ u : Fin 6, pl u * f u < 972 := by
  have h0 := hf 0; have h1 := hf 1; have h2 := hf 2; have h3 := hf 3; have h4 := hf 4; have h5 := hf 5
  simp only [Fin.sum_univ_six, pl, cap] at *
  simp at *
  omega

/-- the state of a word: its letter counts capped, as mixed-radix digits -/
def st {m : ℕ} (w : Fin m → Fin 6) : Fin 972 :=
  ⟨∑ u : Fin 6, pl u * min (cnt4 w u) (cap u), enc_lt _ fun u => min_le_right _ _⟩

theorem digit (f : Fin 6 → ℕ) (hf : ∀ u, f u ≤ cap u) (u : Fin 6) :
    (∑ v : Fin 6, pl v * f v) / pl u % (cap u + 1) = f u := by
  have h0 := hf 0; have h1 := hf 1; have h2 := hf 2; have h3 := hf 3; have h4 := hf 4; have h5 := hf 5
  simp only [Fin.sum_univ_six, pl, cap] at *
  fin_cases u <;> simp at * <;> omega

theorem dec_st {m : ℕ} (w : Fin m → Fin 6) (u : Fin 6) : dec (st w) u = min (cnt4 w u) (cap u) := by
  unfold dec st
  exact digit (fun u => min (cnt4 w u) (cap u)) (fun u => min_le_right _ _) u

theorem cnt4_snoc {m : ℕ} (w : Fin m → Fin 6) (v u : Fin 6) :
    cnt4 (Fin.snoc (α := fun _ => Fin 6) w v) u = cnt4 w u + if u = v then 1 else 0 := by
  unfold cnt4
  rw [card_filter, card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  by_cases h : u = v
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]

/-- the successor state after appending the letter v -/
def succ (s : Fin 972) (v : Fin 6) : Fin 972 :=
  if h : dec s v < cap v ∧ (s : ℕ) + pl v < 972 then ⟨s + pl v, h.2⟩ else s

theorem st_snoc_val {m : ℕ} (w : Fin m → Fin 6) (v : Fin 6) :
    (st (Fin.snoc (α := fun _ => Fin 6) w v) : ℕ) = st w + (if dec (st w) v < cap v then pl v else 0) := by
  rw [dec_st]
  show ∑ u : Fin 6, pl u * min (cnt4 (Fin.snoc (α := fun _ => Fin 6) w v) u) (cap u) =
    ∑ u : Fin 6, pl u * min (cnt4 w u) (cap u) + _
  have e : ∀ u, pl u * min (cnt4 (Fin.snoc (α := fun _ => Fin 6) w v) u) (cap u) =
      pl u * min (cnt4 w u) (cap u) + (if u = v then (if min (cnt4 w v) (cap v) < cap v then pl v else 0) else 0) := by
    intro u
    rw [cnt4_snoc]
    by_cases huv : u = v
    · subst huv
      simp only [if_true]
      by_cases hc : min (cnt4 w u) (cap u) < cap u
      · rw [if_pos hc, show min (cnt4 w u + 1) (cap u) = min (cnt4 w u) (cap u) + 1 by omega]; ring
      · rw [if_neg hc, show min (cnt4 w u + 1) (cap u) = min (cnt4 w u) (cap u) by omega]; ring
    · simp only [huv, if_false, add_zero]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem st_snoc {m : ℕ} (w : Fin m → Fin 6) (v : Fin 6) :
    st (Fin.snoc (α := fun _ => Fin 6) w v) = succ (st w) v := by
  apply Fin.ext
  rw [st_snoc_val]
  unfold succ
  by_cases hd : dec (st w) v < cap v
  · have hb : (st w : ℕ) + pl v < 972 := by
      have := (st (Fin.snoc (α := fun _ => Fin 6) w v)).2
      rw [st_snoc_val, if_pos hd] at this; exact this
    rw [if_pos hd, dif_pos ⟨hd, hb⟩]
  · rw [if_neg hd, dif_neg (fun h => hd h.1), add_zero]

/-! validity in terms of counts -/

theorem one_iff {m : ℕ} (w : Fin m → Fin 6) (i : Fin m) (x : Fin 6) :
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

theorem two_iff {m : ℕ} (w : Fin m → Fin 6) (i : Fin m) (x : Fin 6) :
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
def Cnd (c : Fin 6 → ℕ) (v x : Fin 6) : Prop :=
  (x ≠ v - x ∧ 1 + (if x = v then 1 else 0) ≤ c x ∧ 1 + (if v - x = v then 1 else 0) ≤ c (v - x)) ∨
    (x = v - x ∧ 2 + (if x = v then 1 else 0) ≤ c x)

theorem pos_iff {m : ℕ} (w : Fin m → Fin 6) (i : Fin m) :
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
def acc (s : Fin 972) : Prop := ∀ v : Fin 6, 1 ≤ dec s v → ∃ x, Cnd (dec s) v x

instance : DecidablePred acc := fun s => by unfold acc Cnd; infer_instance

theorem two_le_cap (x : Fin 6) : 2 ≤ cap x := by unfold cap; split_ifs <;> omega

theorem cap_two (v x : Fin 6) (h : x = v - x) : 2 + (if x = v then 1 else 0) ≤ cap x := by
  revert h; revert v x; decide

/-- the words of the statement's condition, with addition in Z/5 -/
def Valid {m : ℕ} (w : Fin m → Fin 6) : Prop := ∀ i, ∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ w j + w k = w i

theorem valid_iff {m : ℕ} (w : Fin m → Fin 6) : Valid w ↔ acc (st w) := by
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
  unfold Valid acc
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

/-- nondecreasing words -/
def Mono {m : ℕ} (w : Fin m → Fin 6) : Prop := ∀ i j, i ≤ j → w i ≤ w j

instance {m : ℕ} : DecidablePred (@Mono m) := fun w => by unfold Mono; infer_instance

theorem good_iff {m : ℕ} (s : Fin m → Fin 6) : OMA.S_oeis_a183908.Good s ↔ Mono s ∧ acc (st s) := by
  rw [← valid_iff]
  unfold OMA.S_oeis_a183908.Good Valid Mono
  apply and_congr Iff.rfl
  have e : ∀ i j k : Fin m, ((s i : ℕ) = ((s j : ℕ) + (s k : ℕ)) % 6) ↔ s j + s k = s i := by
    intro i j k
    rw [Fin.ext_iff, Fin.val_add]
    exact eq_comm
  simp only [e]

/-- the letter v may be appended to a word of state s -/
def okvN (s : ℕ) (v : Fin 6) : Prop := ∀ u : Fin 6, 1 ≤ dec s u → u ≤ v

instance (s : ℕ) : DecidablePred (okvN s) := fun v => by unfold okvN; infer_instance

def okv (s : Fin 972) (v : Fin 6) : Prop := okvN s v

instance (s : Fin 972) : DecidablePred (okv s) := fun v => by unfold okv; infer_instance

theorem okv_iff {m : ℕ} (w : Fin m → Fin 6) (v : Fin 6) : (∀ i, w i ≤ v) ↔ okv (st w) v := by
  unfold okv okvN
  have hc : ∀ u, 1 ≤ dec (st w) u ↔ ∃ i, w i = u := by
    intro u
    rw [dec_st]
    have := two_le_cap u
    rw [show (1 ≤ min (cnt4 w u) (cap u)) ↔ 0 < cnt4 w u by omega, cnt4, card_pos]
    simp [Finset.Nonempty]
  simp only [hc]
  constructor
  · rintro h u ⟨i, rfl⟩; exact h i
  · intro h i; exact h _ ⟨i, rfl⟩

theorem mono_snoc {m : ℕ} (w : Fin m → Fin 6) (v : Fin 6) :
    Mono (Fin.snoc (α := fun _ => Fin 6) w v) ↔ Mono w ∧ ∀ i, w i ≤ v := by
  unfold Mono
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have := h i.castSucc j.castSucc (Fin.castSucc_le_castSucc_iff.mpr hij)
      simpa only [Fin.snoc_castSucc] using this
    · have := h i.castSucc (Fin.last m) (Fin.le_last _)
      simpa only [Fin.snoc_castSucc, Fin.snoc_last] using this
  · rintro ⟨h1, h2⟩ i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact le_rfl
      | cast i => rw [Fin.snoc_castSucc, Fin.snoc_last]; exact h2 i
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_le.mpr (Fin.castSucc_lt_last j))
      | cast i =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact h1 i j (Fin.castSucc_le_castSucc_iff.mp hij)

/-! counting nondecreasing words by state -/

def cntW (m : ℕ) (s : Fin 972) : ℕ := (univ.filter fun w : Fin m → Fin 6 => Mono w ∧ st w = s).card

theorem sum_fiber {m : ℕ} (g : Fin 972 → ℕ) :
    ∑ w : Fin m → Fin 6, (if Mono w then g (st w) else 0) = ∑ s, cntW m s * g s := by
  rw [← Finset.sum_fiberwise (s := univ) (g := st) (f := fun w => if Mono w then g (st w) else 0)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [cntW, card_eq_sum_ones, Finset.sum_mul, one_mul, ← Finset.sum_filter]
  rw [show (univ.filter fun w : Fin m → Fin 6 => Mono w ∧ st w = s) =
      ((univ.filter fun w : Fin m → Fin 6 => st w = s).filter fun w => Mono w) by
    ext w; simp [and_comm]]
  refine Finset.sum_congr rfl fun w hw => ?_
  simp only [mem_filter] at hw
  rw [hw.1.2]

def MZ (s s' : Fin 972) : ℤ := ((univ.filter fun v : Fin 6 => okv s v ∧ succ s v = s').card : ℤ)

theorem cntW_succ (m : ℕ) (s' : Fin 972) : (cntW (m + 1) s' : ℤ) = ∑ s, MZ s s' * cntW m s := by
  have h1 : cntW (m + 1) s' = ∑ w : Fin m → Fin 6,
      (if Mono w then (univ.filter fun v : Fin 6 => okv (st w) v ∧ succ (st w) v = s').card else 0) := by
    unfold cntW
    rw [card_filter, ← Fintype.sum_equiv (Fin.snocEquiv fun _ => Fin 6) _ _ (fun _ => rfl),
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs with hm
    · rw [card_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      show (if Mono (Fin.snoc (α := fun _ => Fin 6) w v) ∧ st (Fin.snoc (α := fun _ => Fin 6) w v) = s' then 1 else 0) = _
      simp only [st_snoc, mono_snoc, okv_iff, hm, true_and]
    · refine Finset.sum_eq_zero fun v _ => ?_
      show (if Mono (Fin.snoc (α := fun _ => Fin 6) w v) ∧ st (Fin.snoc (α := fun _ => Fin 6) w v) = s' then 1 else 0) = 0
      simp only [mono_snoc, hm, false_and, if_false]
  rw [h1, sum_fiber (fun s => (univ.filter fun v : Fin 6 => okv s v ∧ succ s v = s').card)]
  push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [MZ]; ring

theorem cntW_zero (s : Fin 972) : cntW 0 s = if s = 0 then 1 else 0 := by
  have h : ∀ w : Fin 0 → Fin 6, st w = 0 := fun w => by
    apply Fin.ext; simp [st, cnt4]
  have hm : ∀ w : Fin 0 → Fin 6, Mono w := fun w i => i.elim0
  unfold cntW
  split_ifs with hs
  · subst hs; rw [card_eq_one]
    refine ⟨Fin.elim0, ?_⟩
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_singleton, h, hm]
    constructor <;> intro _ <;> first | exact funext fun i => i.elim0 | simp [hm]
  · rw [card_eq_zero, filter_eq_empty_iff]; intro w _ hw; rw [h] at hw; exact hs hw.2.symm

def e0 : Fin 972 → ℤ := fun s => if s = 0 then 1 else 0

theorem cnt_itF (m : ℕ) (s : Fin 972) : (cntW m s : ℤ) = itF MZ m e0 s := by
  induction m generalizing s with
  | zero => rw [cntW_zero, itF, e0]; split_ifs <;> simp
  | succ m ih => rw [cntW_succ, itF, stepF]; exact Finset.sum_congr rfl fun i _ => by rw [ih]

def wF : Fin 972 → ℤ := fun s => if acc s then 1 else 0

theorem a_eq (n : ℕ) : (OMA.S_oeis_a183908.a n : ℤ) = itR MZ (n + 2) wF 0 := by
  have h1 : OMA.S_oeis_a183908.a n = ∑ w : Fin (n + 2) → Fin 6, (if Mono w then (if acc (st w) then 1 else 0) else 0) := by
    unfold OMA.S_oeis_a183908.a
    rw [card_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [good_iff]
    by_cases h1 : Mono w <;> by_cases h2 : acc (st w) <;> simp [h1, h2]
  rw [h1, sum_fiber (fun s => if acc s then 1 else 0)]
  push_cast
  have := adj MZ (n + 2) wF e0
  have e : ∑ i, itR MZ (n + 2) wF i * e0 i = itR MZ (n + 2) wF 0 := by
    rw [Finset.sum_eq_single (0 : Fin 972)]
    · simp [e0]
    · intro b _ hb; simp [e0, hb]
    · simp
  rw [← e, ← this]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [cnt_itF, wF]
  split_ifs <;> simp [mul_comm]

/-! linear-time list evaluation of the row iteration -/

def zipStep (f : ℕ → ℤ → ℤ → ℤ) : ℕ → List ℤ → List ℤ → List ℤ
  | _, [], _ => []
  | s, a :: as, bs => f s a (bs.headD 0) :: zipStep f (s + 1) as bs.tail

theorem zipStep_length (f : ℕ → ℤ → ℤ → ℤ) : ∀ (s : ℕ) (as bs : List ℤ), (zipStep f s as bs).length = as.length
  | _, [], _ => rfl
  | s, a :: as, bs => by simp [zipStep, zipStep_length f (s + 1) as bs.tail]

theorem zipStep_getD (f : ℕ → ℤ → ℤ → ℤ) : ∀ (s : ℕ) (as bs : List ℤ) (i : ℕ), i < as.length →
    (zipStep f s as bs).getD i 0 = f (s + i) (as.getD i 0) (bs.getD i 0)
  | _, [], _, i, h => absurd h (by simp)
  | s, a :: as, bs, 0, _ => by cases bs <;> simp [zipStep]
  | s, a :: as, bs, i + 1, h => by
      simp only [zipStep, List.getD_cons_succ]
      rw [zipStep_getD f (s + 1) as bs.tail i (by simp at h; omega)]
      cases bs <;> simp [show s + 1 + i = s + (i + 1) by omega]

theorem rep_getD : ∀ (n i : ℕ), (List.replicate n (0 : ℤ)).getD i 0 = 0
  | 0, i => by rw [List.replicate_zero, List.getD_nil]
  | n + 1, 0 => rfl
  | n + 1, i + 1 => by rw [List.replicate_succ, List.getD_cons_succ]; exact rep_getD n i

theorem drop_getD : ∀ (p : ℕ) (l : List ℤ) (i : ℕ), (l.drop p).getD i 0 = l.getD (p + i) 0
  | 0, l, i => by simp
  | p + 1, [], i => by simp
  | p + 1, a :: l, i => by
      rw [List.drop_succ_cons, drop_getD p l i, show p + 1 + i = (p + i) + 1 by omega, List.getD_cons_succ]

def termL (v : Fin 6) (g : List ℤ) : List ℤ :=
  zipStep (fun s a b => if okvN s v then (if dec s v < cap v ∧ s + pl v < 972 then b else a) else 0) 0 g
    (g.drop (pl v))

def addL (as bs : List ℤ) : List ℤ := zipStep (fun _ a b => a + b) 0 as bs

theorem addL_length (as bs : List ℤ) : (addL as bs).length = as.length := zipStep_length _ _ _ _

theorem addL_getD (as bs : List ℤ) (i : ℕ) (h : i < as.length) :
    (addL as bs).getD i 0 = as.getD i 0 + bs.getD i 0 := by
  unfold addL; rw [zipStep_getD _ 0 _ _ i h]

def stepZ (g : List ℤ) : List ℤ :=
  (List.finRange 6).foldr (fun v acc => addL (termL v g) acc) (List.replicate 972 0)

theorem termL_length (v : Fin 6) (g : List ℤ) : (termL v g).length = g.length := zipStep_length _ _ _ _

theorem termL_getD (v : Fin 6) (g : List ℤ) (i : ℕ) (hi : i < g.length) :
    (termL v g).getD i 0 =
      if okvN i v then (if dec i v < cap v ∧ i + pl v < 972 then g.getD (i + pl v) 0 else g.getD i 0) else 0 := by
  unfold termL
  rw [zipStep_getD _ 0 _ _ i hi, drop_getD, zero_add, add_comm (pl v) i]

theorem foldr_length (g : List ℤ) (hg : g.length = 972) : ∀ L : List (Fin 6),
    (L.foldr (fun v acc => addL (termL v g) acc) (List.replicate 972 0)).length = 972
  | [] => by rw [List.foldr_nil, List.length_replicate]
  | v :: L => by rw [List.foldr_cons, addL_length, termL_length, hg]

theorem foldr_getD (g : List ℤ) (hg : g.length = 972) (i : ℕ) (hi : i < 972) : ∀ L : List (Fin 6),
    (L.foldr (fun v acc => addL (termL v g) acc) (List.replicate 972 0)).getD i 0 =
      (L.map fun v => (termL v g).getD i 0).sum
  | [] => by rw [List.foldr_nil, List.map_nil, List.sum_nil, rep_getD]
  | v :: L => by
      rw [List.foldr_cons, addL_getD _ _ i (by rw [termL_length, hg]; exact hi), foldr_getD g hg i hi L,
        List.map_cons, List.sum_cons]

theorem stepZ_length (g : List ℤ) (hg : g.length = 972) : (stepZ g).length = 972 := foldr_length g hg _

theorem stepRL_eq (g : List ℤ) (hg : g.length = 972) : stepRL MZ g = stepZ g := by
  apply List.ext_getElem
  · rw [stepZ_length g hg]; unfold stepRL; rw [List.length_map, List.length_finRange]
  · intro n h1 h2
    rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2]
    have hn : n < 972 := by unfold stepRL at h1; rwa [List.length_map, List.length_finRange] at h1
    unfold stepZ
    rw [foldr_getD g hg n hn, ← Fin.sum_univ_def]
    unfold stepRL
    rw [show n = ((⟨n, hn⟩ : Fin 972) : ℕ) from rfl, getD_map_finRange]
    unfold MZ
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [termL_getD v g n (by rw [hg]; exact hn)]
    by_cases hv : okv ⟨n, hn⟩ v
    · simp only [hv, true_and]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
      have hv' : okvN n v := hv
      rw [if_pos hv']
      unfold succ
      split_ifs <;> rfl
    · have hv' : ¬ okvN n v := hv
      simp [hv, hv']

def itZ : ℕ → List ℤ → List ℤ
  | 0, g => g
  | t + 1, g => itZ t (stepZ g)

theorem itZ_length (t : ℕ) : ∀ g : List ℤ, g.length = 972 → (itZ t g).length = 972 := by
  induction t with
  | zero => intro g hg; exact hg
  | succ t ih => intro g hg; exact ih _ (stepZ_length g hg)

theorem itRL_eqZ (t : ℕ) : ∀ g : List ℤ, g.length = 972 → itRL MZ t g = itZ t g := by
  induction t with
  | zero => intro g _; rfl
  | succ t ih =>
    intro g hg
    rw [show itRL MZ (t + 1) g = itRL MZ t (stepRL MZ g) from rfl, stepRL_eq g hg, ih _ (stepZ_length g hg)]
    rfl

def wL : List ℤ := (List.finRange 972).map wF

theorem wL_length : wL.length = 972 := by unfold wL; rw [List.length_map, List.length_finRange]

theorem itRL_wL (t : ℕ) : itRL MZ t wL = itZ t wL := itRL_eqZ t wL wL_length

def scaleL (c : ℤ) (l : List ℤ) : List ℤ := l.map (c * ·)

theorem scaleL_getD (c : ℤ) : ∀ (l : List ℤ) (i : ℕ), (scaleL c l).getD i 0 = c * l.getD i 0
  | [], i => by simp [scaleL]
  | a :: l, 0 => by simp [scaleL]
  | a :: l, i + 1 => by simp only [scaleL, List.map_cons, List.getD_cons_succ]; exact scaleL_getD c l i

def combL : List ℤ → ℕ → List ℤ
  | [], _ => List.replicate 972 0
  | c :: cs, t => addL (scaleL c (itZ t wL)) (combL cs (t + 1))

theorem combL_getD : ∀ (cs : List ℤ) (t i : ℕ), i < 972 →
    (combL cs t).getD i 0 = ∑ l ∈ Finset.range cs.length, cs.getD l 0 * (itZ (t + l) wL).getD i 0
  | [], t, i, h => by rw [combL, rep_getD, List.length_nil, Finset.sum_range_zero]
  | c :: cs, t, i, h => by
      rw [combL, addL_getD _ _ i (by rw [scaleL, List.length_map, itZ_length t wL wL_length]; exact h), scaleL_getD,
        combL_getD cs (t + 1) i h, List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero, zero_add]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show t + 1 + l = t + (l + 1) by omega]

theorem combZ : combL [1, -6, 15, -20, 15, -6, 1] 5 = List.replicate 972 0 := by decide +kernel

theorem chk : chkL MZ [1, -6, 15, -20, 15, -6, 1] wL 5 = true := by
  unfold chkL
  rw [List.all_eq_true]
  intro i _
  rw [beq_iff_eq]
  simp only [itRL_wL]
  rw [← combL_getD [1, -6, 15, -20, 15, -6, 1] 5 i i.2, combZ]
  exact rep_getD _ _

def U (t : ℕ) : ℤ := ∑ j : Fin 972, wF j * itF MZ t e0 j

theorem U_eq (t : ℕ) : U t = (itZ t wL).getD 0 0 := by
  unfold U
  rw [adj, Finset.sum_eq_single (0 : Fin 972) (fun b _ hb => by simp [e0, hb]) (by simp)]
  simp only [e0, if_true, mul_one]
  rw [← itRL_wL]
  have := itRL_eq MZ t wL 0
  rw [show ((0 : Fin 972) : ℕ) = 0 from rfl] at this
  rw [this]
  have hw : (fun j : Fin 972 => wL.getD (j : ℕ) 0) = wF := funext fun j => by rw [wL, getD_map_finRange]
  rw [hw]

theorem a_U (n : ℕ) : (OMA.S_oeis_a183908.a n : ℤ) = U (n + 2) := by
  rw [a_eq]
  unfold U
  rw [adj, Finset.sum_eq_single (0 : Fin 972) (fun b _ hb => by simp [e0, hb]) (by simp)]
  simp [e0]

theorem U_rec (k : ℕ) : U (k + 5) - 6 * U (k + 6) + 15 * U (k + 7) - 20 * U (k + 8) + 15 * U (k + 9) - 6 * U (k + 10) + U (k + 11) = 0 := by
  have := rec_of_check MZ _ _ 5 chk e0 k
  simp only [List.length, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, List.getD_cons_succ,
    List.getD_cons_zero] at this
  have hw : ∀ j : Fin 972, wL.getD (j : ℕ) 0 = wF j := fun j => by rw [wL, getD_map_finRange]
  simp only [hw] at this
  unfold U
  linear_combination this

theorem U_vals : U 2 = 0 ∧ U 3 = 2 ∧ U 4 = 8 ∧ U 5 = 37 ∧ U 6 = 124 ∧ U 7 = 309 ∧ U 8 = 637 ∧ U 9 = 1163 ∧ U 10 = 1953 := by
  simp only [U_eq]
  decide +kernel

open OMA.S_oeis_a183908

theorem a_rec (n : ℕ) (hn : 8 < n) : (a n : ℤ) = 6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) - 15 * a (n - 4) + 6 * a (n - 5) - a (n - 6) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
  simp only [show k + 9 - 1 = k + 8 by omega, show k + 9 - 2 = k + 7 by omega, show k + 9 - 3 = k + 6 by omega, show k + 9 - 4 = k + 5 by omega, show k + 9 - 5 = k + 4 by omega, show k + 9 - 6 = k + 3 by omega, a_U]
  linear_combination U_rec k

theorem vals : (a 0 : ℤ) = 0 ∧ (a 1 : ℤ) = 2 ∧ (a 2 : ℤ) = 8 ∧ (a 3 : ℤ) = 37 ∧ (a 4 : ℤ) = 124 ∧ (a 5 : ℤ) = 309 ∧ (a 6 : ℤ) = 637 ∧ (a 7 : ℤ) = 1163 ∧ (a 8 : ℤ) = 1953 := by
  simp only [a_U]; exact U_vals

open PowerSeries in
theorem gf_eq : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 6 : PowerSeries ℤ) =
      X * (2 - 4 * X + 19 * X ^ 2 - 18 * X ^ 3 - 10 * X ^ 4 + 11 * X ^ 5 + 5 * X ^ 6 - 4 * X ^ 7) := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := vals
  set F : PowerSeries ℤ := PowerSeries.mk (fun n => (a n : ℤ)) with hF
  have hD : F * ((1 - X) ^ 6 : PowerSeries ℤ) = C (1 : ℤ) * (F * X ^ 0) - C (6 : ℤ) * (F * X ^ 1) + C (15 : ℤ) * (F * X ^ 2) - C (20 : ℤ) * (F * X ^ 3) + C (15 : ℤ) * (F * X ^ 4) - C (6 : ℤ) * (F * X ^ 5) + C (1 : ℤ) * (F * X ^ 6) := by
    simp only [map_ofNat, map_one]; ring
  have hN : (X * (2 - 4 * X + 19 * X ^ 2 - 18 * X ^ 3 - 10 * X ^ 4 + 11 * X ^ 5 + 5 * X ^ 6 - 4 * X ^ 7) : PowerSeries ℤ) = C (2 : ℤ) * X ^ 1 - C (4 : ℤ) * X ^ 2 + C (19 : ℤ) * X ^ 3 - C (18 : ℤ) * X ^ 4 - C (10 : ℤ) * X ^ 5 + C (11 : ℤ) * X ^ 6 + C (5 : ℤ) * X ^ 7 - C (4 : ℤ) * X ^ 8 := by
    simp only [map_ofNat, map_one]; ring
  rw [hD, hN]
  ext k
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', hF, coeff_mk, Nat.sub_zero]
  rcases Nat.lt_or_ge k 9 with h | h
  · interval_cases k <;> simp only [coeff_C, g0, g1, g2, g3, g4, g5, g6, g7, g8] <;> norm_num
  · simp only [show 0 ≤ k by omega, show 1 ≤ k by omega, show 2 ≤ k by omega, show 3 ≤ k by omega, show 4 ≤ k by omega, show 5 ≤ k by omega, show 6 ≤ k by omega, show 7 ≤ k by omega, show 8 ≤ k by omega, show k - 1 ≠ 0 by omega, show k - 2 ≠ 0 by omega, show k - 3 ≠ 0 by omega, show k - 4 ≠ 0 by omega, show k - 5 ≠ 0 by omega, show k - 6 ≠ 0 by omega, show k - 7 ≠ 0 by omega, show k - 8 ≠ 0 by omega, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, show k ≠ 4 by omega, show k ≠ 5 by omega, show k ≠ 6 by omega, show k ≠ 7 by omega, show k ≠ 8 by omega, coeff_C, if_true, if_false]
    linear_combination a_rec k (by omega)

end OMA.Helpers_a183908

open OMA.Helpers_a183908 in
theorem OMA.solution : type_of% @OMA.S_oeis_a183908.main :=
  ⟨gf_eq, a_rec⟩
