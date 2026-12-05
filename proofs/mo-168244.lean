import OMAStatements.S_mo_168244
import Mathlib


namespace MO168244

open OMA.S_mo_168244

universe u

variable {W : Type u} (R : W → W → Prop) (w : W)

/-- Worlds seen by `w` from which `w` is reached in at most `n` steps inside the successors
of `w`. -/
def reach : ℕ → Set W
  | 0 => {w}
  | n + 1 => reach n ∪ {v | R w v ∧ ∃ u ∈ reach n, R v u}

lemma reach_succ_sub (n : ℕ) : reach R w n ⊆ reach R w (n + 1) := by
  intro x hx; exact Or.inl hx

lemma reach_mono {m n : ℕ} (h : m ≤ n) : reach R w m ⊆ reach R w n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (reach_succ_sub R w _)

lemma reach_sub (hw : R w w) (n : ℕ) : ∀ v ∈ reach R w n, R w v := by
  induction n with
  | zero => intro v hv; rw [show v = w from hv]; exact hw
  | succ n ih =>
    intro v hv
    rcases hv with hv | hv
    · exact ih v hv
    · exact hv.1

/-- The distance of `v` to `w`. -/
noncomputable def dist (v : W) : ℕ := sInf {n | v ∈ reach R w n}

lemma mem_reach_dist {v : W} (h : ∃ n, v ∈ reach R w n) : v ∈ reach R w (dist R w v) :=
  Nat.sInf_mem h

lemma not_mem_reach {v : W} {k : ℕ} (hk : k < dist R w v) : v ∉ reach R w k :=
  Nat.notMem_of_lt_sInf hk

lemma dist_le {v : W} {k : ℕ} (hk : v ∈ reach R w k) : dist R w v ≤ k :=
  Nat.sInf_le hk

lemma step_down (hw : R w w) {v : W} {n : ℕ} (hv : ∃ k, v ∈ reach R w k) (hd : dist R w v = n + 1) :
    ∃ u, R w u ∧ R v u ∧ dist R w u = n ∧ ∃ k, u ∈ reach R w k := by
  have hm := mem_reach_dist R w hv
  rw [hd] at hm
  rcases hm with hm | ⟨hwv, u, hu, hvu⟩
  · exact absurd hm (not_mem_reach R w (by omega))
  · refine ⟨u, ?_, hvu, ?_, ⟨n, hu⟩⟩
    · exact reach_sub R w hw n u hu
    · have h1 : dist R w u ≤ n := dist_le R w hu
      by_contra hne
      have h2 : dist R w u < n := lt_of_le_of_ne h1 hne
      have hu2 := mem_reach_dist R w ⟨n, hu⟩
      have hv2 : v ∈ reach R w (dist R w u + 1) := Or.inr ⟨hwv, u, hu2, hvu⟩
      exact not_mem_reach R w (v := v) (k := n) (by omega) (reach_mono R w (by omega) hv2)

lemma dist_zero {v : W} (hv : ∃ k, v ∈ reach R w k) (hd : dist R w v = 0) : v = w := by
  have hm := mem_reach_dist R w hv
  rw [hd] at hm
  exact hm

lemma descend (hw : R w w) (n : ℕ) : ∀ v, (∃ k, v ∈ reach R w k) → R w v → dist R w v = n + 1 →
    ∃ u, R w u ∧ dist R w u = 1 ∧ ∃ k, u ∈ reach R w k := by
  induction n with
  | zero => intro v hv hwv hd; exact ⟨v, hwv, hd, hv⟩
  | succ n ih =>
    intro v hv _ hd
    obtain ⟨u, hwu, _, hdu, hu⟩ := step_down R w hw hv hd
    exact ih u hu hwu hdu

theorem frame_triv (hT : ValidT R) (hSB : ValidSB R) (hM : ValidM R) :
    ∀ v, R w v → v = w := by
  have refl : ∀ x, R x x := fun x => hT {u | R x u} x (fun v h => h)
  -- every successor of w reaches w
  have hall : ∀ v, R w v → ∃ k, v ∈ reach R w k := by
    refine hSB {v | ∃ k, v ∈ reach R w k} w ?_ ⟨0, rfl⟩
    rintro v hwv ⟨u, hvu, k, hk⟩
    exact ⟨k + 1, Or.inr ⟨hwv, u, hk, hvu⟩⟩
  intro w' hww'
  by_contra hne
  have hw' := hall w' hww'
  have hd' : dist R w w' ≠ 0 := fun h => hne (dist_zero R w hw' h)
  obtain ⟨x, hwx, hdx, hx⟩ := descend R w (refl w) (dist R w w' - 1) w' hw' hww' (by omega)
  let P : Set W := {u | R w u ∧ Even (dist R w u)}
  obtain ⟨v, hwv, hv⟩ := hM P w (by
    intro v hwv
    have hvr := hall v hwv
    rcases Nat.even_or_odd (dist R w v) with he | ho
    · exact ⟨v, refl v, hwv, he⟩
    · obtain ⟨n, hn⟩ := ho
      obtain ⟨u, hwu, hvu, hdu, _⟩ := step_down R w (refl w) hvr (n := 2 * n) (by omega)
      exact ⟨u, hvu, hwu, by rw [hdu]; exact even_two_mul n⟩)
  have hvr := hall v hwv
  rcases Nat.even_or_odd (dist R w v) with he | ho
  · rcases Nat.eq_zero_or_pos (dist R w v) with h0 | hpos
    · have hvw := dist_zero R w hvr h0
      subst hvw
      have := (hv x hwx).2
      rw [hdx] at this
      exact absurd this (by decide)
    · obtain ⟨u, _, hvu, hdu, _⟩ := step_down R w (refl w) hvr (n := dist R w v - 1) (by omega)
      have h1 := (hv u hvu).2
      rw [hdu] at h1
      have h2 : Even (dist R w v - 1 + 1) := by rw [Nat.sub_add_cancel hpos]; exact he
      exact (Nat.not_even_iff_odd.mpr (Even.add_one h1)) h2
  · have := (hv v (refl v)).2
    exact (Nat.not_even_iff_odd.mpr ho) this

end MO168244

theorem OMA.solution : type_of% @OMA.S_mo_168244.main := by
  intro W R
  constructor
  · rintro ⟨hT, hSB, hM⟩ w v
    have hrefl : R w w := hT {u | R w u} w (fun v h => h)
    constructor
    · exact MO168244.frame_triv R w hT hSB hM v
    · rintro rfl; exact hrefl
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro P w hw; exact hw w ((h w w).2 rfl)
    · intro P w _ hwP v hwv
      rw [(h w v).1 hwv]; exact hwP
    · intro P w hw
      refine ⟨w, (h w w).2 rfl, ?_⟩
      intro u hwu
      obtain ⟨x, hwx, hx⟩ := hw w ((h w w).2 rfl)
      rw [(h w u).1 hwu]
      rw [(h w x).1 hwx] at hx
      exact hx
