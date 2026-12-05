import OMAStatements.S_oeis_a347600

-- Problem: oeis-a347600
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a347600.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A347600

noncomputable def cnt (N : ℕ) (R : ℕ → ℕ → Prop) : ℕ :=
  Nat.card {e : Equiv.Perm (Fin N) // ∀ i, R i.val (e i).val}

def skip (p i : ℕ) : ℕ := if i < p then i else i + 1

def seat {N : ℕ} (p : Fin (N+1)) (i : Fin N) : Fin (N+1) :=
  ⟨skip p.val i.val, by
    have := i.isLt
    simp only [skip]
    split <;> omega⟩

theorem seat_ne {N : ℕ} (p : Fin (N+1)) (i : Fin N) : seat p i ≠ p := by
  intro h
  have e := congrArg Fin.val h
  change (if i.val < p.val then i.val else i.val + 1) = p.val at e
  split at e <;> omega

theorem seat_inj {N : ℕ} (p : Fin (N+1)) : Function.Injective (seat p) := by
  intro i j h
  have e := congrArg Fin.val h
  apply Fin.ext
  change (if i.val < p.val then i.val else i.val + 1) =
    (if j.val < p.val then j.val else j.val + 1) at e
  split at e <;> split at e <;> omega

theorem seat_cover {N : ℕ} (p j : Fin (N+1)) (hj : j ≠ p) :
    ∃ i : Fin N, seat p i = j := by
  have h := p.isLt
  have l := j.isLt
  have ne : j.val ≠ p.val := fun e => hj (Fin.ext e)
  by_cases lt : j.val < p.val
  · refine ⟨⟨j.val, by omega⟩, Fin.ext ?_⟩
    exact if_pos lt
  · refine ⟨⟨j.val-1, by omega⟩, Fin.ext ?_⟩
    change (if j.val-1 < p.val then j.val-1 else j.val-1+1) = j.val
    split <;> omega

noncomputable def seats {N : ℕ} (p : Fin (N+1)) :
    Fin N ≃ {j : Fin (N+1) // j ≠ p} :=
  Equiv.ofBijective (fun i => ⟨seat p i, seat_ne p i⟩)
    ⟨fun _ _ h => seat_inj p (congrArg Subtype.val h), by
      intro j
      obtain ⟨i, hi⟩ := seat_cover p j.1 j.2
      exact ⟨i, Subtype.ext hi⟩⟩

def slotMap {N : ℕ} (p : Fin (N+1)) : Option (Fin N) → Fin (N+1)
  | none => p
  | some i => seat p i

noncomputable def slots {N : ℕ} (p : Fin (N+1)) : Option (Fin N) ≃ Fin (N+1) :=
  Equiv.ofBijective (slotMap p) ⟨by
    intro a b h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some j => exact False.elim (seat_ne p j h.symm)
    | some i =>
      cases b with
      | none => exact False.elim (seat_ne p i h)
      | some j => exact congrArg some (seat_inj p h)
  , by
    intro j
    by_cases h : j = p
    · exact ⟨none, h.symm⟩
    · obtain ⟨i, hi⟩ := seat_cover p j h
      exact ⟨some i, hi⟩⟩

noncomputable def grow {N : ℕ} (p k : Fin (N+1)) (e : Equiv.Perm (Fin N)) :
    Equiv.Perm (Fin (N+1)) :=
  (slots p).symm.trans ((Equiv.optionCongr e).trans (slots k))

theorem grow_center {N : ℕ} (p k : Fin (N+1)) (e : Equiv.Perm (Fin N)) :
    grow p k e p = k := by
  have h : (slots p).symm p = none := (slots p).symm_apply_apply none
  change (slots k) (Option.map e ((slots p).symm p)) = k
  rw [h]
  rfl

theorem grow_seat {N : ℕ} (p k : Fin (N+1)) (e : Equiv.Perm (Fin N)) (i : Fin N) :
    grow p k e (seat p i) = seat k (e i) := by
  have h : (slots p).symm (seat p i) = some i := (slots p).symm_apply_apply (some i)
  change (slots k) (Option.map e ((slots p).symm (seat p i))) = seat k (e i)
  rw [h]
  rfl

def restrictAway {N : ℕ} (p : Fin (N+1)) (e : Equiv.Perm (Fin (N+1))) :
    {i : Fin (N+1) // i ≠ p} ≃ {j : Fin (N+1) // j ≠ e p} where
  toFun i := ⟨e i.1, fun h => i.2 (e.injective h)⟩
  invFun j := ⟨e.symm j.1, fun h => j.2 (by simpa using congrArg e h)⟩
  left_inv i := Subtype.ext (e.symm_apply_apply _)
  right_inv j := Subtype.ext (e.apply_symm_apply _)

noncomputable def shrink {N : ℕ} (p : Fin (N+1)) (e : Equiv.Perm (Fin (N+1))) :
    Equiv.Perm (Fin N) :=
  (seats p).trans ((restrictAway p e).trans (seats (e p)).symm)

theorem shrink_seat {N : ℕ} (p : Fin (N+1)) (e : Equiv.Perm (Fin (N+1))) (i : Fin N) :
    seat (e p) (shrink p e i) = e (seat p i) := by
  have h : (seats (e p)) (shrink p e i) = restrictAway p e (seats p i) :=
    (seats (e p)).apply_symm_apply _
  exact congrArg Subtype.val h

abbrev BoardPerm (N : ℕ) (R : ℕ → ℕ → Prop) :=
  {e : Equiv.Perm (Fin N) // ∀ i, R i.val (e i).val}

abbrev FiberPerm (N : ℕ) (R : ℕ → ℕ → Prop) (p k : Fin (N+1)) :=
  {e : Equiv.Perm (Fin N) // R p.val k.val ∧
    ∀ i, R (skip p.val i.val) (skip k.val (e i).val)}

noncomputable def growAllowed {N : ℕ} {R : ℕ → ℕ → Prop} (p : Fin (N+1)) :
    (Σ k, FiberPerm N R p k) → BoardPerm (N+1) R := fun ⟨k, a⟩ =>
  ⟨grow p k a.1, by
    intro j
    by_cases h : j = p
    · subst j
      rw [grow_center]
      exact a.2.1
    · obtain ⟨i, rfl⟩ := seat_cover p j h
      rw [grow_seat]
      exact a.2.2 i⟩

theorem growAllowed_bij {N : ℕ} (R : ℕ → ℕ → Prop) (p : Fin (N+1)) :
    Function.Bijective (growAllowed (R := R) p) := by
  constructor
  · rintro ⟨k, a⟩ ⟨l, b⟩ h
    have hc := congrArg (fun z : BoardPerm (N+1) R => z.1 p) h
    change grow p k a.1 p = grow p l b.1 p at hc
    simp only [grow_center] at hc
    subst l
    apply congrArg (fun v : FiberPerm N R p k => Sigma.mk k v)
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have hi := congrArg (fun z : BoardPerm (N+1) R => z.1 (seat p i)) h
    change grow p k a.1 (seat p i) = grow p k b.1 (seat p i) at hi
    simp only [grow_seat] at hi
    exact seat_inj k hi
  · intro a
    let k := a.1 p
    let b : FiberPerm N R p k := ⟨shrink p a.1, a.2 p, by
      intro i
      change R (seat p i).val (seat (a.1 p) (shrink p a.1 i)).val
      rw [shrink_seat]
      exact a.2 _⟩
    refine ⟨⟨k, b⟩, Subtype.ext ?_⟩
    apply Equiv.ext
    intro j
    change grow p k (shrink p a.1) j = a.1 j
    by_cases h : j = p
    · subst j
      exact grow_center _ _ _
    · obtain ⟨i, rfl⟩ := seat_cover p j h
      rw [grow_seat]
      exact shrink_seat p a.1 i

open Classical in
theorem expand (N : ℕ) (R : ℕ → ℕ → Prop) (p : Fin (N+1)) :
    cnt (N+1) R = ∑ k : Fin (N+1),
      (if R p.val k.val then cnt N (fun i j => R (skip p.val i) (skip k.val j)) else 0) := by
  classical
  change Nat.card (BoardPerm (N+1) R) = _
  rw [Nat.card_congr (Equiv.ofBijective _ (growAllowed_bij R p)).symm]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : R p.val k.val
  · rw [if_pos h]
    unfold cnt
    rw [Nat.card_eq_fintype_card]
    apply Fintype.card_congr
    exact { toFun := fun t => ⟨t.1, t.2.2⟩
            invFun := fun t => ⟨t.1, h, t.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  · rw [if_neg h, Fintype.card_eq_zero_iff]
    exact ⟨fun t => h t.2.1⟩


open OMA.S_oeis_a347600
open scoped BigOperators

def board (x i j : ℕ) : Prop :=
  i < x ∨ (if (i-x) % 2 = 0 then j ≤ i else i ≤ j)

def middle (x i j : ℕ) : Prop :=
  board (x+1) i j ∧ (i = x → x ≤ j)

theorem top_minor {x k : ℕ} (h : k ≤ x) (i j : ℕ) :
    board x (skip x i) (skip k j) ↔ middle x i j := by
  unfold middle board skip
  split_ifs <;> omega

theorem lower_minor {x k : ℕ} (h : k < x) (i j : ℕ) :
    board (x+1) (skip x i) (skip k j) ↔ board x i j := by
  unfold board skip
  split_ifs <;> omega

theorem middle_minor (x k i j : ℕ) :
    middle x (skip x i) (skip k j) ↔ board (x+1) (skip x i) (skip k j) := by
  have h : skip x i ≠ x := by unfold skip; split <;> omega
  simp [middle, h]

theorem cnt_congr {N : ℕ} {R S : ℕ → ℕ → Prop}
    (h : ∀ i j, R i j ↔ S i j) : cnt N R = cnt N S := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun e => forall_congr' fun i => h i (e i)

theorem sum_first {N x : ℕ} (h : x ≤ N) (c : ℕ) :
    (∑ k : Fin N, if k.val < x then c else 0) = x*c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < x then c else 0)]
  rw [Finset.sum_range_add]
  have h₁ : (∑ i ∈ Finset.range x, if i < x then c else 0) = x*c := by
    calc
      _ = ∑ _i ∈ Finset.range x, c := Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.mp hi)
      _ = _ := by simp
  rw [h₁]
  simp

section
open Classical


theorem peel_top {N x : ℕ} (hx : x ≤ N) :
    cnt (N+1) (board x) = (x+1) * cnt N (middle x) := by
  rw [expand N (board x) ⟨x, by omega⟩, ← sum_first (N := N+1) (x := x+1) (by omega)]
  apply Finset.sum_congr rfl
  intro k _
  change (if board x x k.val then _ else _) = _
  by_cases h : k.val ≤ x
  · rw [if_pos (by simp [board, h]), if_pos (by omega)]
    exact cnt_congr (top_minor h)
  · rw [if_neg (by simp [board, h]), if_neg (by omega)]

theorem peel_middle {N x : ℕ} (hx : x ≤ N) :
    cnt (N+1) (board (x+1)) = cnt (N+1) (middle x) + x*cnt N (board x) := by
  rw [expand N (board (x+1)) ⟨x, by omega⟩, expand N (middle x) ⟨x, by omega⟩,
    ← sum_first (N := N+1) (x := x) (by omega), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hb : board (x+1) x k.val := Or.inl (by omega)
  change (if board (x+1) x k.val then _ else _) =
    (if middle x x k.val then _ else _) + _
  rw [if_pos hb]
  by_cases h : k.val < x
  · rw [if_pos h, if_neg (by simp [middle, hb]; omega), zero_add]
    exact cnt_congr (lower_minor h)
  · rw [if_neg h, if_pos (by simp [middle, hb]; omega), add_zero]
    exact cnt_congr fun i j => (middle_minor x k.val i j).symm

noncomputable def countBoard (n x : ℕ) : ℕ := cnt (x + 2*n) (board x)

theorem count_rec (n x : ℕ) : countBoard (n+1) x + (x+1)*x*countBoard n x =
    (x+1)*countBoard n (x+1) := by
  have t := peel_top (N := (x+2*n)+1) (x := x) (by omega)
  have b := peel_middle (N := x+2*n) (x := x) (by omega)
  unfold countBoard
  rw [show x + 2*(n+1) = x+2*n+1+1 by omega, show x+1+2*n = x+2*n+1 by omega, t, b]
  ring

theorem count_base (x : ℕ) : countBoard 0 x = x.factorial := by
  classical
  simp only [countBoard, Nat.mul_zero, Nat.add_zero, cnt]
  have e : {σ : Equiv.Perm (Fin x) // ∀ i, board x i.val (σ i).val} ≃ Equiv.Perm (Fin x) :=
    Equiv.subtypeUnivEquiv fun _ i => Or.inl i.isLt
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

theorem count_gen (n x : ℕ) : (countBoard n x : ℤ) = (x.factorial : ℤ) * genT n x := by
  induction n generalizing x with
  | zero => simp [count_base, genT]
  | succ n ih =>
    have h := congrArg (fun t : ℕ => (t : ℤ)) (count_rec n x)
    push_cast at h
    rw [ih x, ih (x+1), Nat.factorial_succ] at h
    push_cast at h
    simp only [genT]
    linear_combination h
end

def rowNumber (n r : ℕ) : ℕ :=
  if r < n then 2*(n-1-r) else 2*(2*n-1-r)+1

def sourceRow (n i : ℕ) : ℕ :=
  if i%2 = 0 then n-1-i/2 else 2*n-1-i/2

def rows (n : ℕ) : Equiv.Perm (Fin (2*n)) where
  toFun r := ⟨rowNumber n r, by have := r.isLt; unfold rowNumber; split <;> omega⟩
  invFun i := ⟨sourceRow n i, by have := i.isLt; unfold sourceRow; split <;> omega⟩
  left_inv r := by
    apply Fin.ext
    change sourceRow n (rowNumber n r) = r.val
    have := r.isLt
    unfold sourceRow rowNumber
    split_ifs <;> omega
  right_inv i := by
    apply Fin.ext
    change rowNumber n (sourceRow n i) = i.val
    have := i.isLt
    unfold rowNumber sourceRow
    split_ifs <;> omega

def cols (n : ℕ) : Equiv.Perm (Fin (2*n)) where
  toFun j := ⟨2*n-1-j.val, by have := j.isLt; omega⟩
  invFun j := ⟨2*n-1-j.val, by have := j.isLt; omega⟩
  left_inv j := by apply Fin.ext; change 2*n-1-(2*n-1-j.val) = j.val; have := j.isLt; omega
  right_inv j := by apply Fin.ext; change 2*n-1-(2*n-1-j.val) = j.val; have := j.isLt; omega

theorem entry {n : ℕ} (hn : 0 < n) (r k : ℕ) :
    M n (r+1) (k+1) ≠ 0 ↔ 2*r < k ∨ 2*n+k ≤ 2*r := by
  have hd : 0 < (2*n : ℚ) := by positivity
  have he : (((2*((r+1 : ℕ) : ℤ) - ((k+1 : ℕ) : ℤ) - 1 : ℤ) : ℚ)) =
      2*(r:ℚ)-k := by push_cast; ring
  have lo : (0 : ℚ) ≤ 2*(r:ℚ)-k ↔ k ≤ 2*r := by rw [sub_nonneg]; norm_cast
  have hi : 2*(r:ℚ)-k < 2*n ↔ 2*r < 2*n+k := by rw [sub_lt_iff_lt_add]; norm_cast
  simp only [M, he, ne_eq, Int.floor_eq_iff, Int.cast_zero, zero_add, le_div_iff₀ hd,
    div_lt_iff₀ hd, zero_mul, one_mul, lo, hi]
  omega

theorem entry_board {n : ℕ} (hn : 0 < n) (r k : Fin (2*n)) :
    M n (r.val+1) (k.val+1) ≠ 0 ↔ board 0 ((rows n) r).val ((cols n) k).val := by
  rw [entry hn]
  change _ ↔ board 0 (rowNumber n r.val) (2*n-1-k.val)
  have := r.isLt
  have := k.isLt
  simp only [board, Nat.not_lt_zero, false_or, Nat.sub_zero, rowNumber]
  split_ifs <;> omega

theorem original_count {n : ℕ} (hn : 0 < n) : P n = countBoard n 0 := by
  classical
  unfold countBoard
  rw [Nat.zero_add]
  unfold P cnt
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine ((rows n).equivCongr (cols n)).subtypeEquiv ?_
  intro σ
  simp only [IsSeidel, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const]
  constructor
  · intro h i
    obtain ⟨r, rfl⟩ := (rows n).surjective i
    simpa only [Equiv.equivCongr_apply_apply, Equiv.symm_apply_apply] using
      (entry_board hn r (σ r)).mp (h r)
  · intro h r
    apply (entry_board hn r (σ r)).mpr
    simpa only [Equiv.equivCongr_apply_apply, Equiv.symm_apply_apply] using h (rows n r)

end A347600

open OMA.S_oeis_a347600 in
theorem OMA.solution : type_of% @OMA.S_oeis_a347600.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [A347600.original_count (by omega), A347600.count_gen]
  simp [genocchiMedian, genT]

