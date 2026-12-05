import OMAStatements.S_mo_255507
import Mathlib
namespace OMA.S_mo_255507
private def near {n} (g : Fin n → Fin n → Bool) (x : Loc n) (i : Fin n) :=
  match x with
  | none => True
  | some (j,_) => g j i = true
private theorem aux {n} (g : Fin n → Fin n → Bool) (l : List (Fin n)) (hn : l.Nodup) (p : Fin n → Fin 3) (hp : ∀ i, p i = if i ∈ l then 0 else 1) (x : Loc n) (hx : ∀ j t, x = some (j,t) → j ∉ l) :
 (l.IsChain (fun i j => g i j = true) ∧ ∀ i ∈ l.head?, near g x i) → ∃ ms, run g p x ms = some (3*l.length) := by
  induction l generalizing p x with
  | nil => intro _; exact ⟨[], by simp [run,hp]⟩
  | cons i l ih =>
    intro ⟨hc, hh⟩
    have hi := hn.notMem
    have h0 : p i = 0 := by simp [hp]
    have hu : ∀ j, Function.update p i 1 j = if j ∈ l then 0 else 1 := by
      intro j; by_cases e : j = i
      · subst j; simp [hi]
      · simp [hp,e]
    obtain ⟨ms,hm⟩ := ih hn.tail _ hu (some (i,1)) (by intro j t h; cases h; exact hi) ⟨hc.tail, by simpa [near] using hc.rel_head?⟩
    have hd : dist g x (some (i,0)) = 1 := by
      cases x with
      | none => rfl
      | some v =>
        obtain ⟨j,t⟩ := v
        have hji : j ≠ i := by intro e; subst j; exact hx i t rfl (by simp)
        have h := hh i (by simp); simp [near] at h; simp [dist,hji,h]
    have hd' : dist g (some (i,0)) (some (i,1)) = 1 := by simp [dist]
    exact ⟨⟨i,1⟩::ms, by simp [run,h0,hd,hd',hm] <;> omega⟩
private theorem lower {n} (g : Fin n → Fin n → Bool) (ms : List (Move n)) (p : Fin n → Fin 3) (x : Loc n) (l : Finset (Fin n)) (hp : ∀ i, i ∈ l → p i = 0) (hx : ∀ j t, x = some (j,t) → j ∉ l) {k} (hr : run g p x ms = some k) :
  3*l.card ≤ k ∧ (k ≤ 3*l.card → ∃ a : List (Fin n), a.Nodup ∧ a.toFinset = l ∧ a.IsChain (fun i j => g i j = true) ∧ ∀ i ∈ a.head?, near g x i) := by
  induction ms generalizing p x l k with
  | nil =>
    simp only [run] at hr; split at hr
    · rename_i h
      have he : l = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by intro i hi; have := hp i hi; rw [h] at this; contradiction)
      subst l; constructor
      · simp
      · intro _; exact ⟨[],by simp⟩
    · contradiction
  | cons m ms ih =>
    simp only [run] at hr; split at hr
    · contradiction
    rename_i hd
    generalize he : run g (Function.update p m.item m.dest) (some (m.item,m.dest)) ms = z at hr
    cases z with
    | none => contradiction
    | some v =>
      simp only [Option.map_some, Option.some.injEq] at hr
      have H := ih _ _ (l.erase m.item) (by intro j hj; have h := Finset.mem_erase.mp hj; simpa [Function.update_of_ne h.1] using hp j h.2) (by intro j t e; cases e; simp) he
      have d : dist g (some (m.item,p m.item)) (some (m.item,m.dest)) = 1 := by simp [dist,hd]
      rw [d] at hr
      by_cases h : m.item ∈ l
      · have card := Finset.card_erase_add_one h
        have de : 1 ≤ dist g x (some (m.item,p m.item)) ∧ (dist g x (some (m.item,p m.item)) ≤ 1 → near g x m.item) := by
          cases x with
          | none => simp [dist,near]
          | some w =>
            obtain ⟨j,t⟩ := w
            have hj : j ≠ m.item := by rintro rfl; exact hx _ _ rfl h
            cases hg : g j m.item <;> simp [dist,near,hj,hg]
        constructor
        · omega
        · intro hk; obtain ⟨a,ha,hl,hc,hh⟩ := H.2 (by omega)
          refine ⟨m.item::a, List.nodup_cons.mpr ⟨?_,ha⟩, ?_, ?_, ?_⟩
          · intro hm; have : m.item ∈ a.toFinset := by simpa using hm
            simp [hl] at this
          · simp [hl,Finset.insert_erase h]
          · exact List.isChain_cons.mpr ⟨by simpa [near] using hh,hc⟩
          · simpa using de.2 (by omega)
      · rw [Finset.erase_eq_of_notMem h] at H; constructor <;> (try intro); all_goals omega
end OMA.S_mo_255507
open OMA.S_mo_255507
theorem OMA.solution : type_of% @OMA.S_mo_255507.main := by
  intro n hn g hg; constructor
  · rintro ⟨l,hl,hc⟩
    have hh : ∀ i : Fin n, i ∈ l := fun i => (hl.mem_iff).2 (by simp)
    obtain ⟨ms,hm⟩ := aux g l (hl.nodup_iff.mpr (List.nodup_finRange n)) (fun _ => 0) (by simp [hh]) none (by simp) ⟨hc,by simp [near]⟩
    exact ⟨ms,_,by simp [hl.length_eq],hm⟩
  · rintro ⟨ms,k,hk,hr⟩
    obtain ⟨a,ha,hl,hc,_⟩ := (lower g ms _ _ Finset.univ (by simp) (by simp) hr).2 (by simpa using hk)
    refine ⟨a,List.perm_ext_iff_of_nodup ha (List.nodup_finRange n) |>.2 ?_,hc⟩
    intro i
    have hm : i ∈ a.toFinset := by simp [hl]
    simp [List.mem_toFinset.mp hm]
