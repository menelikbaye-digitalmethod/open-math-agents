import OMAStatements.S_oeis_a183907
import Mathlib

/-!
Proof of the conjectures of OEIS A183907 (g.f. and recurrence of C. Barker).

Method: a nondecreasing word is good when each entry is the sum mod 5 of two others; this depends
only on how often each letter occurs, capped at 3 for the letter 0 and at 2 for the others. A word is
therefore tracked by its capped count vector, a state among 324; the nondecreasing words of each
length (a letter may follow only letters not above it) are counted by the corresponding transfer
matrix, the order-5 recurrence is checked on the row vectors by kernel evaluation, and the g.f.
follows from it and the first values.
-/

namespace OMA.Helpers_a183907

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
def cnt4 {m : ℕ} (w : Fin m → Fin 5) (u : Fin 5) : ℕ := (univ.filter fun i => w i = u).card

/-- the cap of the count of the letter u: 3 for the letter 0, 2 for the others -/
def cap (u : Fin 5) : ℕ := if u = 0 then 3 else 2

/-- the place value of the digit u in the mixed radix (4, 3, 3, 3, 3) -/
def pl (u : Fin 5) : ℕ := if u = 0 then 1 else 4 * 3 ^ ((u : ℕ) - 1)

/-- the digit u of a state -/
def dec (s : Fin 324) (u : Fin 5) : ℕ := (s : ℕ) / pl u % (cap u + 1)

theorem enc_lt (f : Fin 5 → ℕ) (hf : ∀ u, f u ≤ cap u) : ∑ u : Fin 5, pl u * f u < 324 := by
  have h0 := hf 0; have h1 := hf 1; have h2 := hf 2; have h3 := hf 3; have h4 := hf 4
  simp only [Fin.sum_univ_five, pl, cap] at *
  simp at *
  omega

/-- the state of a word: its letter counts capped, as mixed-radix digits -/
def st {m : ℕ} (w : Fin m → Fin 5) : Fin 324 :=
  ⟨∑ u : Fin 5, pl u * min (cnt4 w u) (cap u), enc_lt _ fun u => min_le_right _ _⟩

theorem digit (f : Fin 5 → ℕ) (hf : ∀ u, f u ≤ cap u) (u : Fin 5) :
    (∑ v : Fin 5, pl v * f v) / pl u % (cap u + 1) = f u := by
  have h0 := hf 0; have h1 := hf 1; have h2 := hf 2; have h3 := hf 3; have h4 := hf 4
  simp only [Fin.sum_univ_five, pl, cap] at *
  fin_cases u <;> simp at * <;> omega

theorem dec_st {m : ℕ} (w : Fin m → Fin 5) (u : Fin 5) : dec (st w) u = min (cnt4 w u) (cap u) := by
  unfold dec st
  exact digit (fun u => min (cnt4 w u) (cap u)) (fun u => min_le_right _ _) u

/-- the successor state after appending the letter v -/
def succ (s : Fin 324) (v : Fin 5) : Fin 324 :=
  ⟨∑ u : Fin 5, pl u * min (dec s u + if u = v then 1 else 0) (cap u), enc_lt _ fun u => min_le_right _ _⟩

theorem cnt4_snoc {m : ℕ} (w : Fin m → Fin 5) (v u : Fin 5) :
    cnt4 (Fin.snoc (α := fun _ => Fin 5) w v) u = cnt4 w u + if u = v then 1 else 0 := by
  unfold cnt4
  rw [card_filter, card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  by_cases h : u = v
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]

theorem st_snoc {m : ℕ} (w : Fin m → Fin 5) (v : Fin 5) :
    st (Fin.snoc (α := fun _ => Fin 5) w v) = succ (st w) v := by
  apply Fin.ext
  show ∑ u : Fin 5, pl u * min (cnt4 (Fin.snoc (α := fun _ => Fin 5) w v) u) (cap u) =
    ∑ u : Fin 5, pl u * min (dec (st w) u + if u = v then 1 else 0) (cap u)
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [cnt4_snoc, dec_st]
  congr 1
  have : cap u ≤ 3 := by unfold cap; split_ifs <;> omega
  split_ifs <;> omega

/-! validity in terms of counts -/

theorem one_iff {m : ℕ} (w : Fin m → Fin 5) (i : Fin m) (x : Fin 5) :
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

theorem two_iff {m : ℕ} (w : Fin m → Fin 5) (i : Fin m) (x : Fin 5) :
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
def Cnd (c : Fin 5 → ℕ) (v x : Fin 5) : Prop :=
  (x ≠ v - x ∧ 1 + (if x = v then 1 else 0) ≤ c x ∧ 1 + (if v - x = v then 1 else 0) ≤ c (v - x)) ∨
    (x = v - x ∧ 2 + (if x = v then 1 else 0) ≤ c x)

theorem pos_iff {m : ℕ} (w : Fin m → Fin 5) (i : Fin m) :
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
def acc (s : Fin 324) : Prop := ∀ v : Fin 5, 1 ≤ dec s v → ∃ x, Cnd (dec s) v x

instance : DecidablePred acc := fun s => by unfold acc Cnd; infer_instance

theorem two_le_cap (x : Fin 5) : 2 ≤ cap x := by unfold cap; split_ifs <;> omega

theorem cap_two (v x : Fin 5) (h : x = v - x) : 2 + (if x = v then 1 else 0) ≤ cap x := by
  revert h; revert v x; decide

/-- the words of the statement's condition, with addition in Z/5 -/
def Valid {m : ℕ} (w : Fin m → Fin 5) : Prop := ∀ i, ∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ w j + w k = w i

theorem valid_iff {m : ℕ} (w : Fin m → Fin 5) : Valid w ↔ acc (st w) := by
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
def Mono {m : ℕ} (w : Fin m → Fin 5) : Prop := ∀ i j, i ≤ j → w i ≤ w j

instance {m : ℕ} : DecidablePred (@Mono m) := fun w => by unfold Mono; infer_instance

theorem good_iff {m : ℕ} (s : Fin m → Fin 5) : OMA.S_oeis_a183907.Good s ↔ Mono s ∧ acc (st s) := by
  rw [← valid_iff]
  unfold OMA.S_oeis_a183907.Good Valid Mono
  apply and_congr Iff.rfl
  have e : ∀ i j k : Fin m, ((s i : ℕ) = ((s j : ℕ) + (s k : ℕ)) % 5) ↔ s j + s k = s i := by
    intro i j k
    rw [Fin.ext_iff, Fin.val_add]
    exact eq_comm
  simp only [e]

/-- the letter v may be appended to a word of state s -/
def okv (s : Fin 324) (v : Fin 5) : Prop := ∀ u : Fin 5, 1 ≤ dec s u → u ≤ v

instance (s : Fin 324) : DecidablePred (okv s) := fun v => by unfold okv; infer_instance

theorem okv_iff {m : ℕ} (w : Fin m → Fin 5) (v : Fin 5) : (∀ i, w i ≤ v) ↔ okv (st w) v := by
  unfold okv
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

theorem mono_snoc {m : ℕ} (w : Fin m → Fin 5) (v : Fin 5) :
    Mono (Fin.snoc (α := fun _ => Fin 5) w v) ↔ Mono w ∧ ∀ i, w i ≤ v := by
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

def cntW (m : ℕ) (s : Fin 324) : ℕ := (univ.filter fun w : Fin m → Fin 5 => Mono w ∧ st w = s).card

theorem sum_fiber {m : ℕ} (g : Fin 324 → ℕ) :
    ∑ w : Fin m → Fin 5, (if Mono w then g (st w) else 0) = ∑ s, cntW m s * g s := by
  rw [← Finset.sum_fiberwise (s := univ) (g := st) (f := fun w => if Mono w then g (st w) else 0)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [cntW, card_eq_sum_ones, Finset.sum_mul, one_mul, ← Finset.sum_filter]
  rw [show (univ.filter fun w : Fin m → Fin 5 => Mono w ∧ st w = s) =
      ((univ.filter fun w : Fin m → Fin 5 => st w = s).filter fun w => Mono w) by
    ext w; simp [and_comm]]
  refine Finset.sum_congr rfl fun w hw => ?_
  simp only [mem_filter] at hw
  rw [hw.1.2]

def MZ (s s' : Fin 324) : ℤ := ((univ.filter fun v : Fin 5 => okv s v ∧ succ s v = s').card : ℤ)

theorem cntW_succ (m : ℕ) (s' : Fin 324) : (cntW (m + 1) s' : ℤ) = ∑ s, MZ s s' * cntW m s := by
  have h1 : cntW (m + 1) s' = ∑ w : Fin m → Fin 5,
      (if Mono w then (univ.filter fun v : Fin 5 => okv (st w) v ∧ succ (st w) v = s').card else 0) := by
    unfold cntW
    rw [card_filter, ← Fintype.sum_equiv (Fin.snocEquiv fun _ => Fin 5) _ _ (fun _ => rfl),
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs with hm
    · rw [card_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      show (if Mono (Fin.snoc (α := fun _ => Fin 5) w v) ∧ st (Fin.snoc (α := fun _ => Fin 5) w v) = s' then 1 else 0) = _
      simp only [st_snoc, mono_snoc, okv_iff, hm, true_and]
    · refine Finset.sum_eq_zero fun v _ => ?_
      show (if Mono (Fin.snoc (α := fun _ => Fin 5) w v) ∧ st (Fin.snoc (α := fun _ => Fin 5) w v) = s' then 1 else 0) = 0
      simp only [mono_snoc, hm, false_and, if_false]
  rw [h1, sum_fiber (fun s => (univ.filter fun v : Fin 5 => okv s v ∧ succ s v = s').card)]
  push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [MZ]; ring

theorem cntW_zero (s : Fin 324) : cntW 0 s = if s = 0 then 1 else 0 := by
  have h : ∀ w : Fin 0 → Fin 5, st w = 0 := fun w => by
    apply Fin.ext; simp [st, cnt4]
  have hm : ∀ w : Fin 0 → Fin 5, Mono w := fun w i => i.elim0
  unfold cntW
  split_ifs with hs
  · subst hs; rw [card_eq_one]
    refine ⟨Fin.elim0, ?_⟩
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_singleton, h, hm]
    constructor <;> intro _ <;> first | exact funext fun i => i.elim0 | simp [hm]
  · rw [card_eq_zero, filter_eq_empty_iff]; intro w _ hw; rw [h] at hw; exact hs hw.2.symm

def e0 : Fin 324 → ℤ := fun s => if s = 0 then 1 else 0

theorem cnt_itF (m : ℕ) (s : Fin 324) : (cntW m s : ℤ) = itF MZ m e0 s := by
  induction m generalizing s with
  | zero => rw [cntW_zero, itF, e0]; split_ifs <;> simp
  | succ m ih => rw [cntW_succ, itF, stepF]; exact Finset.sum_congr rfl fun i _ => by rw [ih]

def wF : Fin 324 → ℤ := fun s => if acc s then 1 else 0

theorem a_eq (n : ℕ) : (OMA.S_oeis_a183907.a n : ℤ) = itR MZ (n + 2) wF 0 := by
  have h1 : OMA.S_oeis_a183907.a n = ∑ w : Fin (n + 2) → Fin 5, (if Mono w then (if acc (st w) then 1 else 0) else 0) := by
    unfold OMA.S_oeis_a183907.a
    rw [card_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [good_iff]
    by_cases h1 : Mono w <;> by_cases h2 : acc (st w) <;> simp [h1, h2]
  rw [h1, sum_fiber (fun s => if acc s then 1 else 0)]
  push_cast
  have := adj MZ (n + 2) wF e0
  have e : ∑ i, itR MZ (n + 2) wF i * e0 i = itR MZ (n + 2) wF 0 := by
    rw [Finset.sum_eq_single (0 : Fin 324)]
    · simp [e0]
    · intro b _ hb; simp [e0, hb]
    · simp
  rw [← e, ← this]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [cnt_itF, wF]
  split_ifs <;> simp [mul_comm]

/-! sparse row iteration -/

def stepS (g : List ℤ) : List ℤ :=
  (List.finRange 324).map fun s => ∑ v : Fin 5, if okv s v then g.getD (succ s v : ℕ) 0 else 0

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
  by_cases hv : okv s v
  · simp only [hv, true_and, if_true]
    rw [Finset.sum_ite_eq]
    simp
  · simp [hv]

theorem itRL_eq' (t : ℕ) : ∀ g : List ℤ, itRL MZ t g = itS t g := by
  induction t with
  | zero => intro g; rfl
  | succ t ih => intro g; rw [show itRL MZ (t + 1) g = itRL MZ t (stepRL MZ g) from rfl, ih, stepRL_eq]; rfl

def wL : List ℤ := (List.finRange 324).map wF

def L1 : List ℤ := [0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 2, 0, 0, 0, 2, 0, 1, 1, 1, 1, 2, 2, 3, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 1, 0, 1, 1, 2, 0, 1, 1, 2, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 0, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

def L2 : List ℤ := [0, 1, 1, 5, 0, 0, 0, 3, 0, 2, 2, 6, 0, 0, 0, 2, 1, 2, 2, 2, 3, 5, 5, 6, 0, 1, 1, 4, 1, 4, 4, 4, 4, 5, 5, 6, 0, 0, 0, 2, 0, 1, 1, 2, 0, 2, 2, 3, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 1, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 2, 1, 2, 2, 3, 1, 2, 2, 3, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 1, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

def L3 : List ℤ := [1, 1, 5, 13, 1, 5, 5, 10, 3, 10, 10, 16, 0, 2, 2, 5, 3, 6, 6, 6, 7, 9, 9, 10, 1, 4, 4, 8, 3, 8, 8, 8, 8, 9, 9, 10, 0, 0, 0, 3, 1, 2, 2, 3, 1, 3, 3, 4, 0, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 2, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 3, 2, 3, 3, 4, 2, 3, 3, 4, 0, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 2, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

def L4 : List ℤ := [2, 12, 20, 32, 7, 18, 18, 25, 11, 23, 23, 31, 1, 6, 6, 10, 6, 11, 11, 11, 12, 14, 14, 15, 3, 8, 8, 13, 6, 13, 13, 13, 13, 14, 14, 15, 0, 0, 0, 4, 2, 3, 3, 4, 2, 4, 4, 5, 0, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 3, 5, 5, 5, 4, 5, 5, 5, 5, 5, 5, 5, 0, 0, 0, 4, 3, 4, 4, 5, 3, 4, 4, 5, 0, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 3, 5, 5, 5, 4, 5, 5, 5, 5, 5, 5, 5, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

def L5 : List ℤ := [20, 44, 56, 72, 19, 37, 37, 46, 25, 42, 42, 52, 3, 11, 11, 16, 10, 17, 17, 17, 18, 20, 20, 21, 6, 13, 13, 19, 10, 19, 19, 19, 19, 20, 20, 21, 0, 0, 0, 5, 3, 4, 4, 5, 3, 5, 5, 6, 0, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 4, 6, 6, 6, 5, 6, 6, 6, 6, 6, 6, 6, 0, 0, 0, 5, 4, 5, 5, 6, 4, 5, 5, 6, 0, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 4, 6, 6, 6, 5, 6, 6, 6, 6, 6, 6, 6, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

def L6 : List ℤ := [66, 104, 120, 140, 38, 63, 63, 74, 46, 68, 68, 80, 6, 17, 17, 23, 15, 24, 24, 24, 25, 27, 27, 28, 10, 19, 19, 26, 15, 26, 26, 26, 26, 27, 27, 28, 0, 0, 0, 6, 4, 5, 5, 6, 4, 6, 6, 7, 0, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 5, 7, 7, 7, 6, 7, 7, 7, 7, 7, 7, 7, 0, 0, 0, 6, 5, 6, 6, 7, 5, 6, 6, 7, 0, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 5, 7, 7, 7, 6, 7, 7, 7, 7, 7, 7, 7, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

def L7 : List ℤ := [148, 200, 220, 244, 65, 97, 97, 110, 75, 102, 102, 116, 10, 24, 24, 31, 21, 32, 32, 32, 33, 35, 35, 36, 15, 26, 26, 34, 21, 34, 34, 34, 34, 35, 35, 36, 0, 0, 0, 7, 5, 6, 6, 7, 5, 7, 7, 8, 0, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 6, 8, 8, 8, 7, 8, 8, 8, 8, 8, 8, 8, 0, 0, 0, 7, 6, 7, 7, 8, 6, 7, 7, 8, 0, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 6, 8, 8, 8, 7, 8, 8, 8, 8, 8, 8, 8, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

def L8 : List ℤ := [275, 341, 365, 393, 101, 140, 140, 155, 113, 145, 145, 161, 15, 32, 32, 40, 28, 41, 41, 41, 42, 44, 44, 45, 21, 34, 34, 43, 28, 43, 43, 43, 43, 44, 44, 45, 0, 0, 0, 8, 6, 7, 7, 8, 6, 8, 8, 9, 0, 7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 7, 9, 9, 9, 8, 9, 9, 9, 9, 9, 9, 9, 0, 0, 0, 8, 7, 8, 8, 9, 7, 8, 8, 9, 0, 7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 7, 9, 9, 9, 8, 9, 9, 9, 9, 9, 9, 9, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

def L9 : List ℤ := [457, 537, 565, 597, 147, 193, 193, 210, 161, 198, 198, 216, 21, 41, 41, 50, 36, 51, 51, 51, 52, 54, 54, 55, 28, 43, 43, 53, 36, 53, 53, 53, 53, 54, 54, 55, 0, 0, 0, 9, 7, 8, 8, 9, 7, 9, 9, 10, 0, 8, 8, 8, 9, 9, 9, 9, 10, 10, 10, 10, 8, 10, 10, 10, 9, 10, 10, 10, 10, 10, 10, 10, 0, 0, 0, 9, 8, 9, 9, 10, 8, 9, 9, 10, 0, 8, 8, 8, 9, 9, 9, 9, 10, 10, 10, 10, 8, 10, 10, 10, 9, 10, 10, 10, 10, 10, 10, 10, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

theorem itS_succ' (t : ℕ) : ∀ g : List ℤ, itS (t + 1) g = stepS (itS t g) := by
  induction t with
  | zero => intro g; rfl
  | succ t ih => intro g; rw [show itS (t + 1 + 1) g = itS (t + 1) (stepS g) from rfl, ih]; rfl

theorem s0 : stepS wL = L1 := by decide +kernel
theorem s1 : stepS L1 = L2 := by decide +kernel
theorem s2 : stepS L2 = L3 := by decide +kernel
theorem s3 : stepS L3 = L4 := by decide +kernel
theorem s4 : stepS L4 = L5 := by decide +kernel
theorem s5 : stepS L5 = L6 := by decide +kernel
theorem s6 : stepS L6 = L7 := by decide +kernel
theorem s7 : stepS L7 = L8 := by decide +kernel
theorem s8 : stepS L8 = L9 := by decide +kernel

theorem i1 : itS 1 wL = L1 := by rw [itS_succ', show itS 0 wL = wL from rfl, s0]
theorem i2 : itS 2 wL = L2 := by rw [itS_succ', i1, s1]
theorem i3 : itS 3 wL = L3 := by rw [itS_succ', i2, s2]
theorem i4 : itS 4 wL = L4 := by rw [itS_succ', i3, s3]
theorem i5 : itS 5 wL = L5 := by rw [itS_succ', i4, s4]
theorem i6 : itS 6 wL = L6 := by rw [itS_succ', i5, s5]
theorem i7 : itS 7 wL = L7 := by rw [itS_succ', i6, s6]
theorem i8 : itS 8 wL = L8 := by rw [itS_succ', i7, s7]
theorem i9 : itS 9 wL = L9 := by rw [itS_succ', i8, s8]

theorem chkLit : (List.finRange 324).all (fun i => (-1 * L4.getD i 0 + 5 * L5.getD i 0 + -10 * L6.getD i 0 +
    10 * L7.getD i 0 + -5 * L8.getD i 0 + 1 * L9.getD i 0) == 0) = true := by decide +kernel

theorem chk : chkL MZ [-1, 5, -10, 10, -5, 1] wL 4 = true := by
  unfold chkL
  simp only [itRL_eq', List.length, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    List.getD_cons_succ, List.getD_cons_zero]
  rw [i4, i5, i6, i7, i8, i9]
  exact chkLit

def U (t : ℕ) : ℤ := ∑ j : Fin 324, wF j * itF MZ t e0 j

theorem U_eq (t : ℕ) : U t = (itS t wL).getD 0 0 := by
  unfold U
  rw [adj, Finset.sum_eq_single (0 : Fin 324) (fun b _ hb => by simp [e0, hb]) (by simp)]
  simp only [e0, if_true, mul_one]
  rw [← itRL_eq']
  have := itRL_eq MZ t wL 0
  rw [show ((0 : Fin 324) : ℕ) = 0 from rfl] at this
  rw [this]
  congr 1
  funext j
  rw [wL, getD_map_finRange]

theorem a_U (n : ℕ) : (OMA.S_oeis_a183907.a n : ℤ) = U (n + 2) := by
  rw [a_eq]
  unfold U
  rw [adj, Finset.sum_eq_single (0 : Fin 324) (fun b _ hb => by simp [e0, hb]) (by simp)]
  simp [e0]

theorem U_rec (k : ℕ) : -U (k + 4) + 5 * U (k + 5) - 10 * U (k + 6) + 10 * U (k + 7) - 5 * U (k + 8) + U (k + 9) = 0 := by
  have := rec_of_check MZ _ _ 4 chk e0 k
  simp only [List.length, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, List.getD_cons_succ,
    List.getD_cons_zero] at this
  have hw : ∀ j : Fin 324, wL.getD (j : ℕ) 0 = wF j := fun j => by rw [wL, getD_map_finRange]
  simp only [hw] at this
  unfold U
  linear_combination this

theorem U_vals : U 2 = 0 ∧ U 3 = 1 ∧ U 4 = 2 ∧ U 5 = 20 ∧ U 6 = 66 ∧ U 7 = 148 ∧ U 8 = 275 := by
  simp only [U_eq, i2, i3, i4, i5, i6, i7, i8]
  decide +kernel

open OMA.S_oeis_a183907

theorem a_rec (n : ℕ) (hn : 6 < n) :
    (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
  simp only [show k + 7 - 1 = k + 6 by omega, show k + 7 - 2 = k + 5 by omega, show k + 7 - 3 = k + 4 by omega,
    show k + 7 - 4 = k + 3 by omega, show k + 7 - 5 = k + 2 by omega, a_U]
  linear_combination U_rec k

theorem vals : (a 0 : ℤ) = 0 ∧ (a 1 : ℤ) = 1 ∧ (a 2 : ℤ) = 2 ∧ (a 3 : ℤ) = 20 ∧ (a 4 : ℤ) = 66 ∧
    (a 5 : ℤ) = 148 ∧ (a 6 : ℤ) = 275 := by
  simp only [a_U]; exact U_vals

open PowerSeries in
theorem gf_eq : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 5 : PowerSeries ℤ) =
      X * (1 - 3 * X + 20 * X ^ 2 - 24 * X ^ 3 + 3 * X ^ 4 + 4 * X ^ 5) := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6⟩ := vals
  set F : PowerSeries ℤ := PowerSeries.mk (fun n => (a n : ℤ)) with hF
  have hD : F * ((1 - X) ^ 5 : PowerSeries ℤ) = C (1 : ℤ) * (F * X ^ 0) - C (5 : ℤ) * (F * X ^ 1) +
      C (10 : ℤ) * (F * X ^ 2) - C (10 : ℤ) * (F * X ^ 3) + C (5 : ℤ) * (F * X ^ 4) - C (1 : ℤ) * (F * X ^ 5) := by
    simp only [map_ofNat, map_one]; ring
  have hN : (X * (1 - 3 * X + 20 * X ^ 2 - 24 * X ^ 3 + 3 * X ^ 4 + 4 * X ^ 5) : PowerSeries ℤ) =
      C (1 : ℤ) * X ^ 1 - C (3 : ℤ) * X ^ 2 + C (20 : ℤ) * X ^ 3 - C (24 : ℤ) * X ^ 4 + C (3 : ℤ) * X ^ 5 +
      C (4 : ℤ) * X ^ 6 := by
    simp only [map_ofNat, map_one]; ring
  rw [hD, hN]
  ext k
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', hF, coeff_mk, Nat.sub_zero]
  rcases Nat.lt_or_ge k 7 with h | h
  · interval_cases k <;> simp only [coeff_C, g0, g1, g2, g3, g4, g5, g6] <;> norm_num
  · simp only [show 0 ≤ k by omega, show 1 ≤ k by omega, show 2 ≤ k by omega, show 3 ≤ k by omega,
      show 4 ≤ k by omega, show 5 ≤ k by omega, show 6 ≤ k by omega,
      coeff_C, show k - 1 ≠ 0 by omega, show k - 2 ≠ 0 by omega, show k - 3 ≠ 0 by omega,
      show k - 4 ≠ 0 by omega, show k - 5 ≠ 0 by omega, show k - 6 ≠ 0 by omega, if_true, if_false]
    linear_combination a_rec k (by omega)

end OMA.Helpers_a183907

open OMA.Helpers_a183907 in
theorem OMA.solution : type_of% @OMA.S_oeis_a183907.main :=
  ⟨gf_eq, a_rec⟩
