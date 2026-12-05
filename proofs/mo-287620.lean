import OMAStatements.S_mo_287620
import Mathlib
open Finset
namespace OMA.S_mo_287620
variable {V : Type*} [Fintype V] [DecidableEq V] {C H : Finset V} {p q : ℕ}
private theorem wm {s : Finset V} {k : ℕ} {a : List V} : a ∈ words s k ↔ a.length = k ∧ ∀ x ∈ a, x ∈ s := by
  simp only [words, mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨f,rfl⟩,h⟩; exact ⟨List.length_ofFn,h⟩
  · rintro ⟨rfl,h⟩; exact ⟨⟨a.get, List.ofFn_get a⟩,h⟩
private theorem sound {n : ℕ} {w : List V} (h : w ∈ routes C H p q n) : Pattern C H p q w := by
  induction n generalizing w with
  | zero => simp [routes] at h
  | succ n ih =>
    simp only [routes, mem_union, mem_biUnion, mem_range, mem_filter, mem_image, wm] at h
    rcases h with ⟨i,hi,hl,hc⟩ | ⟨a,⟨ha,hc⟩,b,⟨⟨hb,hh⟩,hd⟩,t,ht,rfl⟩
    · apply Pattern.last _ _ (by omega) hc
      intro e; simp [e] at hl
    · exact .step _ _ _ ha hc hb hh hd (ih ht)
private theorem complete {w : List V} (h : Pattern C H p q w) (hp : 0 < p) : ∀ n, (w.filter (· ∈ C)).length ≤ n → w ∈ routes C H p q n := by
  induction h with
  | last a hn hl hc =>
    have he : a.filter (· ∈ C) = a := List.filter_eq_self.mpr (by simpa using hc)
    intro n h; rw [he] at h
    have ha : 0 < a.length := List.length_pos_iff.mpr hn
    cases n with
    | zero => omega
    | succ n =>
      apply mem_union_left
      exact mem_biUnion.mpr ⟨a.length-1, mem_range.mpr (by omega), wm.mpr ⟨by omega,hc⟩⟩
  | step a b t ha hc hb hh hd ht ih =>
    have he : a.filter (· ∈ C) = a := List.filter_eq_self.mpr (by simpa using hc)
    intro n h; simp only [List.filter_append, List.length_append,he,ha] at h
    cases n with
    | zero => omega
    | succ n =>
      apply mem_union_right
      exact mem_biUnion.mpr ⟨a,wm.mpr ⟨ha,hc⟩,mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨wm.mpr ⟨hb,hh⟩,hd⟩,mem_image.mpr ⟨t,ih n (by omega),rfl⟩⟩⟩
end OMA.S_mo_287620
open OMA.S_mo_287620 in
theorem OMA.solution : type_of% @OMA.S_mo_287620.main := by
  intro V _ _ G _ C H p q _ hp _ w
  change (w ∈ (routes C H p q C.card).filter _) ↔ _
  rw [mem_filter]
  constructor
  · rintro ⟨h,v⟩; exact ⟨sound h,v⟩
  · rintro ⟨h,v⟩
    refine ⟨complete h hp _ ?_,v⟩
    let l := w.filter (· ∈ C)
    have hd : l.Nodup := by
      apply List.nodup_iff_count_le_one.mpr
      intro x
      by_cases hx : x ∈ C
      · simp [l,List.count_filter,hx,v.2.2 x hx]
      · have hn : x ∉ l := by simp [l,hx]
        simp [List.count_eq_zero_of_not_mem hn]
    change l.length ≤ C.card
    rw [← List.toFinset_card_of_nodup hd]
    apply card_le_card
    intro x hx
    simpa [l] using (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
