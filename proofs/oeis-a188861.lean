import OMAStatements.S_oeis_a188861
import Mathlib

-- The count-to-transfer recurrence is from @sntntHb's proof in #24601.
-- The nonzero terminal counts stabilize, and a zero terminal row accepts every predecessor.
namespace OMA.S_oeis_a188861

abbrev St := Fin 4 → Fin 2

def ok (r s : St) : Prop :=
  ∀ c d : Fin 4, (d.val = c.val ∨ d.val = c.val + 1 ∨ c.val = d.val + 1) → ¬ (r c = 0 ∧ s d = 1)

instance (r s : St) : Decidable (ok r s) := by unfold ok; infer_instance

def w : ℕ → St → ℕ
  | 0, _ => 1
  | k + 1, s => ∑ r : St, if ok r s then w k r else 0

def Gd (k : ℕ) (x : Fin (k + 1) → St) : Prop := ∀ i : Fin k, ok (x i.castSucc) (x i.succ)

instance (k : ℕ) : DecidablePred (Gd k) := fun x => by unfold Gd; infer_instance

lemma hp_iff (k : ℕ) (x : Fin (k + 1) → St) : ¬ HasPattern x ↔ Gd k x := by
  unfold HasPattern Gd ok
  constructor
  · intro h i c d hcd hx
    exact h ⟨i.castSucc, i.succ, by simp, c, d, hcd, hx.1, hx.2⟩
  · rintro h ⟨i, j, hij, c, d, hcd, h1, h2⟩
    have hi : i.val < k := by omega
    have e1 : (⟨i.val, hi⟩ : Fin k).castSucc = i := Fin.ext rfl
    have e2 : (⟨i.val, hi⟩ : Fin k).succ = j := Fin.ext (by simp [hij])
    have := h ⟨i.val, hi⟩ c d hcd
    rw [e1, e2] at this
    exact this ⟨h1, h2⟩

lemma gd_succ (k : ℕ) (x : Fin (k + 2) → St) :
    Gd (k + 1) x ↔ Gd k (Fin.init x) ∧ ok (x (Fin.last k).castSucc) (x (Fin.last (k + 1))) := by
  unfold Gd
  rw [Fin.forall_fin_succ']
  simp only [Fin.init, Fin.succ_castSucc, Fin.succ_last]

def cnt (k : ℕ) (s : St) : ℕ :=
  (Finset.univ.filter (fun x : Fin (k + 1) → St => x (Fin.last k) = s ∧ Gd k x)).card

lemma cnt_zero (s : St) : cnt 0 s = 1 := by
  unfold cnt
  rw [Finset.card_eq_one]
  refine ⟨fun _ => s, ?_⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨h, -⟩; funext i; rw [show i = Fin.last 0 from Fin.ext (by omega)]; exact h
  · rintro rfl; exact ⟨rfl, fun i => i.elim0⟩

lemma cnt_succ (k : ℕ) (s : St) :
    cnt (k + 1) s = ∑ r : St, if ok r s then cnt k r else 0 := by
  have e : cnt (k + 1) s = (Finset.univ.filter
      (fun g : Fin (k + 1) → St => Gd k g ∧ ok (g (Fin.last k)) s)).card := by
    unfold cnt
    apply Finset.card_nbij' (fun f => Fin.init f) (fun g => Fin.snoc g s)
    · intro f hf
      simp [gd_succ, Fin.init] at hf ⊢
      exact ⟨hf.2.1, hf.1 ▸ hf.2.2⟩
    · intro g hg
      simpa [gd_succ] using hg
    · intro f hf
      simp at hf
      rw [← hf.1]
      exact Fin.snoc_init_self f
    · intro g _; exact Fin.init_snoc _ _
  rw [e, Finset.card_eq_sum_card_fiberwise (f := fun g : Fin (k + 1) → St => g (Fin.last k))
    (t := Finset.univ) (fun g _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.filter_filter]
  split_ifs with h
  · unfold cnt; congr 1; apply Finset.filter_congr
    intro g _
    constructor
    · rintro ⟨⟨hg, -⟩, hx⟩; exact ⟨hx, hg⟩
    · rintro ⟨hx, hg⟩; exact ⟨⟨hg, hx ▸ h⟩, hx⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro g - ⟨⟨-, ha⟩, hx⟩; exact h (hx ▸ ha)

lemma cnt_eq (k : ℕ) (s : St) : cnt k s = w k s := by
  induction k generalizing s with
  | zero => rw [cnt_zero]; rfl
  | succ k ih =>
    rw [cnt_succ k s, w]
    apply Finset.sum_congr rfl
    intro r _
    rw [ih r]

lemma a_w (k : ℕ) : a (k + 1) = ∑ s : St, w k s := by
  unfold a
  rw [Finset.filter_congr (fun x _ => hp_iff k x)]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun g : Fin (k + 1) → St => g (Fin.last k))
    (t := Finset.univ) (fun g _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro s _
  rw [← cnt_eq, cnt, Finset.filter_filter]
  congr 1; apply Finset.filter_congr
  intro x _; exact and_comm

def zeroRow : St := fun _ => 0

set_option maxRecDepth 100000 in
private theorem transferChecks :
    (∀ s : St, s ≠ zeroRow → ¬ ok zeroRow s ∧ w 3 s = w 2 s) ∧
    (∑ s ∈ (Finset.univ : Finset St).erase zeroRow, w 2 s) = 27 ∧
    (∑ s : St, w 0 s) = 16 ∧ (∑ s : St, w 1 s) = 41 := by
  decide +kernel

private theorem stable (k : ℕ) (s : St) (hs : s ≠ zeroRow) :
    w (k + 2) s = w 2 s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [← (transferChecks.1 s hs).2]
    change (∑ r : St, if ok r s then w (k + 2) r else 0) =
      ∑ r : St, if ok r s then w 2 r else 0
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : ok r s
    · have hr : r ≠ zeroRow := fun hr => (transferChecks.1 s hs).1 (hr ▸ h)
      simp only [if_pos h, ih r hr]
    · simp [h]

private theorem increment (k : ℕ) : a (k + 3) = a (k + 2) + 27 := by
  rw [a_w (k + 2),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ zeroRow)]
  have hzero : w (k + 2) zeroRow = a (k + 2) := by
    rw [a_w (k + 1)]
    change (∑ r : St, if ok r zeroRow then w (k + 1) r else 0) = _
    exact Finset.sum_congr rfl fun r _ => by simp [ok, zeroRow]
  rw [hzero, ← transferChecks.2.1]
  exact congrArg (a (k + 2) + ·) <|
    Finset.sum_congr rfl fun s hs => stable k s (Finset.mem_erase.mp hs).1

end OMA.S_oeis_a188861

open OMA.S_oeis_a188861 in
theorem OMA.solution : type_of% @OMA.S_oeis_a188861.main := by
  refine ⟨(a_w 0).trans transferChecks.2.2.1, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  induction k with
  | zero => exact (a_w 1).trans transferChecks.2.2.2
  | succ k =>
    rw [increment k]
    omega
