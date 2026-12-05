import OMAStatements.S_mo_242487
import Mathlib

namespace MO242487

private def scan (R : ℕ → ℕ → Bool) : ℕ → List ℕ
  | 0 => []
  | t+1 => let l := scan R t; let p := Nat.unpair t
           if R p.1 p.2 = true ∧ p.1 ∉ l then l ++ [p.1] else l

private theorem step (R : ℕ → ℕ → Bool) (t : ℕ) : scan R t <+: scan R (t+1) := by
  change scan R t <+: (let l := scan R t; let p := Nat.unpair t
    if R p.1 p.2 = true ∧ p.1 ∉ l then l ++ [p.1] else l)
  dsimp
  split <;> first | exact List.prefix_append _ _ | exact List.prefix_rfl

private theorem pref {R : ℕ → ℕ → Bool} {s t : ℕ} (h : s ≤ t) : scan R s <+: scan R t := by
  induction t, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ t _ ih => exact ih.trans (step R t)

private theorem good (R : ℕ → ℕ → Bool) (t : ℕ) : (scan R t).Nodup ∧ ∀ i ∈ scan R t, ∃ w, R i w = true := by
  induction t with
  | zero => simp [scan]
  | succ t ih =>
    simp only [scan]; split
    next h =>
      refine ⟨ih.1.append (by simp) (List.disjoint_singleton.mpr h.2), ?_⟩
      intro i hi; rcases List.mem_append.mp hi with hi | hi
      · exact ih.2 i hi
      · rw [List.mem_singleton.mp hi]; exact ⟨_, h.1⟩
    next => exact ih

private theorem seen {R : ℕ → ℕ → Bool} {i w : ℕ} (h : R i w = true) : i ∈ scan R (Nat.pair i w + 1) := by
  simp only [scan, Nat.unpair_pair, h, true_and]; split <;> simp_all

private def graph (R : ℕ → ℕ → Bool) (m i t : ℕ) := decide ((scan R t)[m]? = some i)

private theorem stable {R : ℕ → ℕ → Bool} {s t m i : ℕ} (hst : s ≤ t) (h : (scan R s)[m]? = some i) : (scan R t)[m]? = some i := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
  have p := pref (R := R) hst
  exact List.getElem?_eq_some_iff.mpr ⟨by have := p.length_le; omega, (p.getElem hi).symm.trans he⟩

end MO242487

open MO242487 in
theorem OMA.solution : type_of% @OMA.S_mo_242487.main := by
  intro R
  by_cases done : ∃ t, ∀ i w, R i w = true → i ∈ scan R t
  · obtain ⟨t, ht⟩ := done
    exact Or.inl ⟨_, (good R t).1, fun i => ⟨(good R t).2 i, fun ⟨w,h⟩ => ht i w h⟩⟩
  right
  have grows (k : ℕ) : ∃ t, k ≤ (scan R t).length := by
    induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨s, hs⟩ := ih
      have miss : ¬ ∀ i w, R i w = true → i ∈ scan R s := fun h => done ⟨s,h⟩
      push_neg at miss
      obtain ⟨i,w,hw,hm⟩ := miss
      let t := max s (Nat.pair i w + 1)
      have pt : scan R s <+: scan R t := pref (le_max_left ..)
      have hit : i ∈ scan R t := (pref (R := R) (le_max_right s _)).subset (seen hw)
      have ne : (scan R s).length ≠ (scan R t).length := fun e => hm ((pt.eq_of_length e) ▸ hit)
      exact ⟨t, by have := pt.length_le; omega⟩
  have long (m : ℕ) : ∃ t, m < (scan R t).length := grows (m+1)
  let stage (m : ℕ) := Nat.find (long m)
  have enough (m : ℕ) : m < (scan R (stage m)).length := Nat.find_spec (long m)
  let f (m : ℕ) := (scan R (stage m))[m]'(enough m)
  have atStage (m : ℕ) : (scan R (stage m))[m]? = some (f m) := List.getElem?_eq_getElem _
  have agree {t m i : ℕ} (h : (scan R t)[m]? = some i) : f m = i := by
    have a := stable (le_max_left (stage m) t) (atStage m)
    have b := stable (le_max_right (stage m) t) h
    exact Option.some.inj (a.symm.trans b)
  refine ⟨f, ?_, ?_, graph R, ?_⟩
  · intro m n he
    have a := stable (le_max_left (stage m) (stage n)) (atStage m)
    have b := stable (le_max_right (stage m) (stage n)) (atStage n)
    obtain ⟨ha, ea⟩ := List.getElem?_eq_some_iff.mp a
    obtain ⟨hb, eb⟩ := List.getElem?_eq_some_iff.mp b
    exact (good R _).1.getElem_inj_iff.mp (ea.trans (he.trans eb.symm))
  · intro i; constructor
    · rintro ⟨w,hw⟩; obtain ⟨m,hm,e⟩ := List.getElem_of_mem (seen hw)
      exact ⟨m, agree (List.getElem?_eq_some_iff.mpr ⟨hm,e⟩)⟩
    · rintro ⟨m,rfl⟩; exact (good R _).2 _ (List.getElem_mem (enough m))
  · intro m i; constructor
    · rintro rfl; exact ⟨stage m, by simpa [graph] using atStage m⟩
    · rintro ⟨t,h⟩; exact agree (t := t) (by simpa [graph] using h)
