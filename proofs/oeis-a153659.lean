import OMAStatements.S_oeis_a153659
import Mathlib

/-! Proof outline. Index rows and columns by their values `1..n`. A contributing permutation must
send row `1` to column `n`: column `n` is reachable only from row `1` (the moved corner) or from
row `n` (where the entry was removed). Every other row `r` goes to a column `c` with `c ∣ r`.

Reverse the indexing so that the value `N` sits at index `0`, and let `Q k m` count permutations of
`Fin (k + 1)` that send row value `1` to column value `m` and satisfy `c ∣ r` on all other rows.
Splitting off index `0` with `Equiv.Perm.decomposeFin` gives `Q (j+1) m = Q j m` for `m ≤ j + 1`
(column `j + 2` must be the image of row `j + 2`) and `Q (j+1) (j+2) = ∑ Q j d` over the proper
divisors `d` of `j + 2` (row `j + 2` goes to `d`, and the transposition merges it with row `1`).
This is the recursion of A074206. -/

namespace OMA.P_a153659
open OMA.S_oeis_a153659 Equiv

/-! ### A074206 -/

lemma A_one : A074206 1 = 1 := by rw [A074206]; simp

lemma A_eq (n : ℕ) (hn : n ≠ 1) : A074206 n = ∑ d ∈ n.properDivisors, A074206 d := by
  rw [A074206, if_neg hn]
  exact Finset.sum_attach n.properDivisors A074206

lemma A_pos : ∀ n : ℕ, 1 ≤ n → 0 < A074206 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h1 : n = 1
    · rw [h1, A_one]; norm_num
    · rw [A_eq n h1]
      have hmem : 1 ∈ n.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.mpr (by omega)
      exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, hmem, by rw [A_one]; norm_num⟩

lemma T_ne (r c : ℕ) (hr : 1 ≤ r) : T r c ≠ 0 ↔ c ∣ r := by
  unfold T
  split_ifs with h
  · refine ⟨fun _ => h, fun _ => (A_pos _ ?_).ne'⟩
    have hc : 0 < c := Nat.pos_of_dvd_of_pos h hr
    exact (Nat.le_div_iff_mul_le hc).mpr (by rw [one_mul]; exact Nat.le_of_dvd hr h)
  · simp [h]

/-! ### The reversed-index count -/

/-- Rows/columns of `Fin (k + 1)` carry the values `k + 1 - i`; row value `1` is `Fin.last k`. -/
def Good (k m : ℕ) (σ : Perm (Fin (k + 1))) : Prop :=
  k + 1 - (σ (Fin.last k) : ℕ) = m ∧
    ∀ i : Fin (k + 1), i ≠ Fin.last k → (k + 1 - (σ i : ℕ)) ∣ (k + 1 - (i : ℕ))

instance (k m : ℕ) : DecidablePred (Good k m) := by
  intro σ; unfold Good; infer_instance

noncomputable def Q (k m : ℕ) : ℕ := Fintype.card {σ : Perm (Fin (k + 1)) // Good k m σ}

lemma card_split (j : ℕ) (P : Perm (Fin (j + 2)) → Prop) [DecidablePred P] :
    Fintype.card {σ // P σ} =
      ∑ p : Fin (j + 2), Fintype.card {e : Perm (Fin (j + 1)) // P (Perm.decomposeFin.symm (p, e))} := by
  rw [Fintype.card_congr (Equiv.subtypeEquiv (p := P)
    (q := fun x : Fin (j + 2) × Perm (Fin (j + 1)) => P (Perm.decomposeFin.symm x))
    Perm.decomposeFin (fun σ => by simp))]
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.card_subtype, Finset.card_filter]

lemma dec_succ (j : ℕ) (p : Fin (j + 2)) (e : Perm (Fin (j + 1))) (x : Fin (j + 1)) :
    Perm.decomposeFin.symm (p, e) x.succ = swap 0 p (e x).succ :=
  Perm.decomposeFin_symm_apply_succ e p x

lemma dec_zero (j : ℕ) (p : Fin (j + 2)) (e : Perm (Fin (j + 1))) :
    Perm.decomposeFin.symm (p, e) 0 = p :=
  Perm.decomposeFin_symm_apply_zero p e

lemma last_ne_zero (j : ℕ) : Fin.last (j + 1) ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp at this

lemma Q1 (j m : ℕ) (hm : m ≤ j + 1) (p : Fin (j + 2)) (e : Perm (Fin (j + 1))) :
    Good (j + 1) m (Perm.decomposeFin.symm (p, e)) ↔ p = 0 ∧ Good j m e := by
  constructor
  · rintro ⟨hlast, hdiv⟩
    have hp : p = 0 := by
      by_contra hp
      obtain ⟨q, rfl⟩ := Fin.exists_succ_eq.mpr hp
      have hx : Perm.decomposeFin.symm (q.succ, e) (e.symm q).succ = 0 := by
        rw [dec_succ, Equiv.apply_symm_apply, swap_apply_right]
      by_cases hl : e.symm q = Fin.last j
      · rw [hl, Fin.succ_last] at hx
        rw [hx] at hlast
        simp at hlast
        omega
      · have hne : (e.symm q).succ ≠ Fin.last (j + 1) := by
          rw [← Fin.succ_last]; exact fun h => hl (Fin.succ_inj.mp h)
        have hd := hdiv _ hne
        rw [hx, Fin.val_succ] at hd
        simp only [Fin.val_zero, Nat.sub_zero] at hd
        have hlt : (e.symm q : ℕ) < j := by
          have h1 := (e.symm q).isLt
          have h2 : (e.symm q : ℕ) ≠ j := fun h => hl (Fin.ext (by simpa using h))
          omega
        have := Nat.le_of_dvd (by omega) hd
        omega
    subst hp
    refine ⟨rfl, ?_, fun x hx => ?_⟩
    · rw [← Fin.succ_last, dec_succ, swap_self, Equiv.refl_apply, Fin.val_succ] at hlast
      omega
    · have hne : x.succ ≠ Fin.last (j + 1) := by
        rw [← Fin.succ_last]; exact fun h => hx (Fin.succ_inj.mp h)
      have hd := hdiv _ hne
      rw [dec_succ, swap_self, Equiv.refl_apply, Fin.val_succ, Fin.val_succ] at hd
      have e1 : j + 1 + 1 - ((e x : ℕ) + 1) = j + 1 - (e x : ℕ) := by omega
      have e2 : j + 1 + 1 - ((x : ℕ) + 1) = j + 1 - (x : ℕ) := by omega
      rw [e1, e2] at hd
      exact hd
  · rintro ⟨rfl, hlast, hdiv⟩
    refine ⟨?_, fun i hi => ?_⟩
    · rw [← Fin.succ_last, dec_succ, swap_self, Equiv.refl_apply, Fin.val_succ]
      omega
    · refine Fin.cases ?_ (fun x hx => ?_) i hi
      · intro _; rw [dec_zero]
      · have hx' : x ≠ Fin.last j := fun h => hx (by rw [h, Fin.succ_last])
        have hd := hdiv x hx'
        rw [dec_succ, swap_self, Equiv.refl_apply, Fin.val_succ, Fin.val_succ]
        have e1 : j + 1 + 1 - ((e x : ℕ) + 1) = j + 1 - (e x : ℕ) := by omega
        have e2 : j + 1 + 1 - ((x : ℕ) + 1) = j + 1 - (x : ℕ) := by omega
        rw [e1, e2]
        exact hd

lemma Q2a (j : ℕ) (e : Perm (Fin (j + 1))) :
    ¬ Good (j + 1) (j + 2) (Perm.decomposeFin.symm (0, e)) := by
  rintro ⟨hlast, _⟩
  rw [← Fin.succ_last, dec_succ, swap_self, Equiv.refl_apply, Fin.val_succ] at hlast
  omega

lemma Q2b (j : ℕ) (q : Fin (j + 1)) (e : Perm (Fin (j + 1))) :
    Good (j + 1) (j + 2) (Perm.decomposeFin.symm (q.succ, e)) ↔
      (j + 1 - (q : ℕ)) ∣ (j + 2) ∧ Good j (j + 1 - (q : ℕ)) e := by
  have key : ∀ x : Fin (j + 1), e x ≠ q →
      Perm.decomposeFin.symm (q.succ, e) x.succ = (e x).succ := by
    intro x hx
    rw [dec_succ]
    exact swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h => hx (Fin.succ_inj.mp h))
  constructor
  · rintro ⟨hlast, hdiv⟩
    have h0 : Perm.decomposeFin.symm (q.succ, e) (Fin.last (j + 1)) = 0 := by
      have hlt := (Perm.decomposeFin.symm (q.succ, e) (Fin.last (j + 1))).isLt
      exact Fin.ext (by simp only [Fin.val_zero]; omega)
    have heq : e (Fin.last j) = q := by
      rw [← Fin.succ_last, dec_succ, swap_apply_eq_iff, swap_apply_left] at h0
      exact Fin.succ_inj.mp h0
    refine ⟨?_, ?_, fun x hx => ?_⟩
    · have hd := hdiv 0 (last_ne_zero j).symm
      rw [dec_zero, Fin.val_succ] at hd
      simp only [Fin.val_zero, Nat.sub_zero] at hd
      have e1 : j + 1 + 1 - ((q : ℕ) + 1) = j + 1 - (q : ℕ) := by omega
      rw [e1] at hd
      exact hd
    · rw [heq]
    · have hne : e x ≠ q := by rw [← heq]; exact fun h => hx (e.injective h)
      have hsne : x.succ ≠ Fin.last (j + 1) := by
        rw [← Fin.succ_last]; exact fun h => hx (Fin.succ_inj.mp h)
      have hd := hdiv _ hsne
      rw [key x hne, Fin.val_succ, Fin.val_succ] at hd
      have e1 : j + 1 + 1 - ((e x : ℕ) + 1) = j + 1 - (e x : ℕ) := by omega
      have e2 : j + 1 + 1 - ((x : ℕ) + 1) = j + 1 - (x : ℕ) := by omega
      rw [e1, e2] at hd
      exact hd
  · rintro ⟨hq, hlast, hdiv⟩
    have heq : e (Fin.last j) = q := by
      have h1 := (e (Fin.last j)).isLt
      have h2 := q.isLt
      exact Fin.ext (by omega)
    refine ⟨?_, fun i hi => ?_⟩
    · rw [← Fin.succ_last, dec_succ, heq, swap_apply_right]
      simp
    · refine Fin.cases ?_ (fun x hx => ?_) i hi
      · intro _
        rw [dec_zero, Fin.val_succ]
        simp only [Fin.val_zero, Nat.sub_zero]
        have e1 : j + 1 + 1 - ((q : ℕ) + 1) = j + 1 - (q : ℕ) := by omega
        rw [e1]
        exact hq
      · have hx' : x ≠ Fin.last j := fun h => hx (by rw [h, Fin.succ_last])
        have hne : e x ≠ q := by rw [← heq]; exact fun h => hx' (e.injective h)
        have hd := hdiv x hx'
        rw [key x hne, Fin.val_succ, Fin.val_succ]
        have e1 : j + 1 + 1 - ((e x : ℕ) + 1) = j + 1 - (e x : ℕ) := by omega
        have e2 : j + 1 + 1 - ((x : ℕ) + 1) = j + 1 - (x : ℕ) := by omega
        rw [e1, e2]
        exact hd

lemma Q_succ_lt (j m : ℕ) (hm : m ≤ j + 1) : Q (j + 1) m = Q j m := by
  unfold Q
  rw [card_split, Finset.sum_eq_single (0 : Fin (j + 2))]
  · exact Fintype.card_congr (Equiv.subtypeEquivRight (fun e => (Q1 j m hm 0 e).trans (by simp)))
  · intro p _ hp
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨e, he⟩ => hp ((Q1 j m hm p e).mp he).1⟩
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Q_succ_top (j : ℕ) :
    Q (j + 1) (j + 2) = ∑ q : Fin (j + 1),
      if (j + 1 - (q : ℕ)) ∣ (j + 2) then Q j (j + 1 - (q : ℕ)) else 0 := by
  unfold Q
  rw [card_split, Fin.sum_univ_succ]
  have h0 : Fintype.card {e : Perm (Fin (j + 1)) // Good (j + 1) (j + 2) (Perm.decomposeFin.symm (0, e))} = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨e, he⟩ => Q2a j e he⟩
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with hd
  · exact Fintype.card_congr (Equiv.subtypeEquivRight (fun e => (Q2b j q e).trans (and_iff_right hd)))
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨e, he⟩ => hd ((Q2b j q e).mp he).1⟩

lemma Q_iter : ∀ j d : ℕ, 1 ≤ d → d ≤ j + 1 → Q j d = Q (d - 1) d := by
  intro j
  induction j with
  | zero => intro d h1 h2; obtain rfl : d = 1 := by omega
            rfl
  | succ j ih =>
    intro d h1 h2
    rcases Nat.lt_or_ge d (j + 2) with h | h
    · rw [Q_succ_lt j d (by omega), ih d h1 (by omega)]
    · obtain rfl : d = j + 2 := by omega
      rfl

lemma Q_base : Q 0 1 = 1 := by
  unfold Q
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨1, by simp, fun i hi => absurd (Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)) hi⟩,
    fun ⟨σ, _⟩ => Subtype.ext (Equiv.ext fun x => Fin.ext (by have := (σ x).isLt; have := x.isLt; simp))⟩

lemma Q_top : ∀ N : ℕ, 1 ≤ N → Q (N - 1) N = A074206 N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    rcases Nat.lt_or_ge N 2 with h | h
    · obtain rfl : N = 1 := by omega
      rw [Q_base, A_one]
    · obtain ⟨j, rfl⟩ : ∃ j, N = j + 2 := ⟨N - 2, by omega⟩
      rw [show j + 2 - 1 = j + 1 by omega, Q_succ_top, A_eq (j + 2) (by omega)]
      have hterm : ∀ q : Fin (j + 1), (if (j + 1 - (q : ℕ)) ∣ (j + 2) then Q j (j + 1 - (q : ℕ)) else 0) =
          (fun d => if d ∣ (j + 2) then A074206 d else 0) (j + 1 - (q : ℕ)) := by
        intro q
        have hq := q.isLt
        simp only
        split_ifs with hd
        · rw [Q_iter j _ (by omega) (by omega), ih _ (by omega) (by omega)]
        · rfl
      rw [Finset.sum_congr rfl (fun q _ => hterm q), Fin.sum_univ_eq_sum_range
        (fun i => (fun d => if d ∣ (j + 2) then A074206 d else 0) (j + 1 - i)) (j + 1)]
      rw [show (∑ i ∈ Finset.range (j + 1), (fun d => if d ∣ (j + 2) then A074206 d else 0) (j + 1 - i)) =
          ∑ i ∈ Finset.range (j + 1), (fun d => if d ∣ (j + 2) then A074206 d else 0) ((j + 1 - 1 - i) + 1) from
        Finset.sum_congr rfl (fun i hi => by rw [Finset.mem_range] at hi; congr 1; omega)]
      rw [Finset.sum_range_reflect (fun x => (fun d => if d ∣ (j + 2) then A074206 d else 0) (x + 1)) (j + 1)]
      rw [Nat.properDivisors, Finset.sum_filter, Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr (by congr 1) (fun i _ => ?_)
      simp only [show 1 + i = i + 1 by omega]

/-! ### Back to the statement -/

lemma moved_iff (k : ℕ) (σ : Perm (Fin (k + 1))) :
    (∀ i, moved (k + 1) i (σ i) ≠ 0) ↔
      σ 0 = Fin.last k ∧ ∀ i : Fin (k + 1), i ≠ 0 → ((σ i : ℕ) + 1) ∣ ((i : ℕ) + 1) := by
  have hTT : T (k + 1) (k + 1) ≠ 0 := (T_ne _ _ (by omega)).mpr dvd_rfl
  constructor
  · intro h
    have h0 : σ 0 = Fin.last k := by
      by_contra hne
      set r := σ.symm (Fin.last k) with hr
      have hσr : σ r = Fin.last k := by rw [hr, Equiv.apply_symm_apply]
      have hr0 : r ≠ 0 := fun h' => hne (by rw [← h', hσr])
      have hm := h r
      rw [hσr] at hm
      unfold moved at hm
      have hrv : (r : ℕ) ≠ 0 := fun h' => hr0 (Fin.ext h')
      rw [if_neg (by simp only [Fin.val_last]; omega)] at hm
      by_cases hrl : (r : ℕ) + 1 = k + 1
      · rw [if_pos ⟨hrl, by simp⟩] at hm; exact hm rfl
      · rw [if_neg (by simp only [Fin.val_last]; omega)] at hm
        have hd := (T_ne _ _ (by omega)).mp hm
        simp only [Fin.val_last] at hd
        have := Nat.le_of_dvd (by omega) hd
        have := r.isLt
        omega
    refine ⟨h0, fun i hi => ?_⟩
    have hσi : σ i ≠ Fin.last k := fun h' => hi (σ.injective (h'.trans h0.symm))
    have hiv : (i : ℕ) ≠ 0 := fun h' => hi (Fin.ext h')
    have hσv : (σ i : ℕ) ≠ k := fun h' => hσi (Fin.ext (by simpa using h'))
    have hm := h i
    unfold moved at hm
    rw [if_neg (by omega), if_neg (by omega)] at hm
    exact (T_ne _ _ (by omega)).mp hm
  · rintro ⟨h0, hdiv⟩ i
    unfold moved
    by_cases hi : i = 0
    · subst hi
      rw [h0, if_pos ⟨by simp, by simp⟩]
      exact hTT
    · have hσi : σ i ≠ Fin.last k := fun h' => hi (σ.injective (h'.trans h0.symm))
      have hiv : (i : ℕ) ≠ 0 := fun h' => hi (Fin.ext h')
      have hσv : (σ i : ℕ) ≠ k := fun h' => hσi (Fin.ext (by simpa using h'))
      rw [if_neg (by omega), if_neg (by omega)]
      exact (T_ne _ _ (by omega)).mpr (hdiv i hi)

lemma good_conj (k : ℕ) (σ : Perm (Fin (k + 1))) :
    Good k (k + 1) (Fin.revPerm.permCongr σ) ↔
      σ 0 = Fin.last k ∧ ∀ i : Fin (k + 1), i ≠ 0 → ((σ i : ℕ) + 1) ∣ ((i : ℕ) + 1) := by
  have happ : ∀ x, Fin.revPerm.permCongr σ x = Fin.rev (σ (Fin.rev x)) := by
    intro x; rfl
  unfold Good
  simp only [happ, Fin.val_rev, Fin.rev_last]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨Fin.ext ?_, fun i hi => ?_⟩
    · have := (σ 0).isLt; simp only [Fin.val_last]; omega
    · have hri : Fin.rev i ≠ Fin.last k := by
        rw [← Fin.rev_zero]; exact fun h => hi (Fin.rev_injective h)
      have hd := h2 (Fin.rev i) hri
      rw [Fin.rev_rev, Fin.val_rev] at hd
      have := (σ i).isLt
      have := i.isLt
      have e1 : k + 1 - (k + 1 - ((σ i : ℕ) + 1)) = (σ i : ℕ) + 1 := by omega
      have e2 : k + 1 - (k + 1 - ((i : ℕ) + 1)) = (i : ℕ) + 1 := by omega
      rw [e1, e2] at hd
      exact hd
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun i hi => ?_⟩
    · rw [h1]; simp
    · have hri : Fin.rev i ≠ 0 := by
        rw [← Fin.rev_last]; exact fun h => hi (Fin.rev_injective h)
      have hd := h2 (Fin.rev i) hri
      rw [Fin.val_rev] at hd
      have := (σ (Fin.rev i)).isLt
      have := i.isLt
      have e1 : k + 1 - (k + 1 - ((σ (Fin.rev i) : ℕ) + 1)) = (σ (Fin.rev i) : ℕ) + 1 := by omega
      have e2 : k + 1 - ((i : ℕ)) = (k + 1 - ((i : ℕ) + 1)) + 1 := by omega
      rw [e1, e2]
      exact hd

theorem result : type_of% @OMA.S_oeis_a153659.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [← Q_top (k + 1) (by omega), show k + 1 - 1 = k by omega]
  unfold Q
  exact Fintype.card_congr (Equiv.subtypeEquiv (Fin.revPerm.permCongr)
    (fun σ => (moved_iff k σ).trans (good_conj k σ).symm))

end OMA.P_a153659

theorem OMA.solution : type_of% @OMA.S_oeis_a153659.main := OMA.P_a153659.result
