import OMAStatements.S_mo_287774
import Mathlib

-- Exact answer ceil(log2(n - 1)): the answers encode a position below n - 1 holding a most
-- frequent value (one always exists); conversely the outputs of any strategy meet every pair
-- {a, b}, since an array whose only repeated value sits at a and b has modes exactly a and b.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_287774
open OMA.S_mo_287774

/-- Frequency read off an arbitrary pattern. -/
def pfreq {n : ℕ} (P : Fin n → Fin n → Bool) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun k => P k i = true)).card

lemma pfreq_eq {n : ℕ} (A : Fin n → ℕ) (i : Fin n) : pfreq (eqPattern A) i = freq A i := by
  unfold pfreq freq eqPattern
  congr 1
  ext k
  simp

lemma exists_low_mode {n : ℕ} (hn : 2 ≤ n) (A : Fin n → ℕ) :
    ∃ i : Fin n, i.val < n - 1 ∧ IsMode A i := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (freq A) hne
  by_cases hlt : m.val < n - 1
  · exact ⟨m, hlt, fun j => hm j (Finset.mem_univ j)⟩
  · by_cases h2 : 2 ≤ freq A m
    · have hs : 1 < (Finset.univ.filter (fun k => A k = A m)).card := by
        unfold freq at h2; omega
      obtain ⟨k, hk, hkm⟩ := Finset.exists_mem_ne hs m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hfk : freq A k = freq A m := by unfold freq; rw [hk]
      refine ⟨k, ?_, fun j => hfk ▸ hm j (Finset.mem_univ j)⟩
      have : k.val ≠ m.val := fun h => hkm (Fin.ext h)
      have := k.isLt
      omega
    · have h0 : 1 ≤ freq A ⟨0, by omega⟩ := by
        unfold freq
        apply Finset.card_pos.mpr
        exact ⟨⟨0, by omega⟩, by simp⟩
      refine ⟨⟨0, by omega⟩, show 0 < n - 1 by omega, fun j => ?_⟩
      have := hm j (Finset.mem_univ j)
      omega

/-- A position below `n - 1` holding a most frequent value, chosen from the pattern alone. -/
noncomputable def pick {n : ℕ} (hn : 2 ≤ n) (P : Fin n → Fin n → Bool) : Fin n := by
  classical
  exact if h : ∃ i : Fin n, i.val < n - 1 ∧ ∀ j, pfreq P j ≤ pfreq P i
    then Classical.choose h else ⟨0, by omega⟩

lemma pick_lt {n : ℕ} (hn : 2 ≤ n) (P : Fin n → Fin n → Bool) : (pick hn P).val < n - 1 := by
  unfold pick
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · show 0 < n - 1
    omega

lemma pick_mode {n : ℕ} (hn : 2 ≤ n) (A : Fin n → ℕ) : IsMode A (pick hn (eqPattern A)) := by
  have h : ∃ i : Fin n, i.val < n - 1 ∧ ∀ j, pfreq (eqPattern A) j ≤ pfreq (eqPattern A) i := by
    obtain ⟨i, hi, hm⟩ := exists_low_mode hn A
    exact ⟨i, hi, fun j => by rw [pfreq_eq, pfreq_eq]; exact hm j⟩
  unfold pick
  rw [dif_pos h]
  intro j
  have := (Classical.choose_spec h).2 j
  rwa [pfreq_eq, pfreq_eq] at this

lemma solvable_clog {n : ℕ} (hn : 2 ≤ n) : Solvable n (Nat.clog 2 (n - 1)) := by
  set q := Nat.clog 2 (n - 1) with hq
  have hcard : Fintype.card (Fin q → Bool) = 2 ^ q := by simp
  let e : (Fin q → Bool) ≃ Fin (2 ^ q) := Fintype.equivFinOfCardEq hcard
  have hpow : n - 1 ≤ 2 ^ q := Nat.le_pow_clog (by norm_num) _
  let code : (Fin n → Fin n → Bool) → Fin (2 ^ q) := fun P =>
    ⟨(pick hn P).val, lt_of_lt_of_le (pick_lt hn P) hpow⟩
  let g : (Fin q → Bool) → Fin n := fun b =>
    if hv : (e b).val < n then ⟨(e b).val, hv⟩ else ⟨0, by omega⟩
  refine ⟨fun t P => e.symm (code P) t, g, fun A => ?_⟩
  have hg : g (e.symm (code (eqPattern A))) = pick hn (eqPattern A) := by
    simp only [g, Equiv.apply_symm_apply]
    split_ifs with hv
    · exact Fin.ext rfl
    · exact absurd (pick hn (eqPattern A)).isLt hv
  show IsMode A (g (e.symm (code (eqPattern A))))
  rw [hg]
  exact pick_mode hn A

lemma pair_mode {n : ℕ} {a b o : Fin n} (hab : a ≠ b)
    (ho : IsMode (fun k => if k = a ∨ k = b then 0 else k.val + 1) o) : o = a ∨ o = b := by
  by_contra hcon
  obtain ⟨hoa, hob⟩ := not_or.mp hcon
  set A : Fin n → ℕ := fun k => if k = a ∨ k = b then 0 else k.val + 1 with hA
  have h2 : 2 ≤ freq A a := by
    have hsub : ({a, b} : Finset (Fin n)) ⊆ Finset.univ.filter (fun k => A k = A a) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [hA]
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hab] at this
    exact this
  have h1 : freq A o ≤ 1 := by
    have hsub : Finset.univ.filter (fun k => A k = A o) ⊆ {o} := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Finset.mem_singleton]
      by_cases hx2 : x = a ∨ x = b
      · simp [hA, hx2, hoa, hob] at hx
      · simp only [hA, hx2, hoa, hob, or_self, if_false] at hx
        exact Fin.ext (by omega)
    have := Finset.card_le_card hsub
    rwa [Finset.card_singleton] at this
  have := ho a
  omega

lemma clog_le_of_solvable {n q : ℕ} (h : Solvable n q) : Nat.clog 2 (n - 1) ≤ q := by
  obtain ⟨Q, g, hg⟩ := h
  classical
  set S : Finset (Fin n) := Finset.univ.image g with hS
  have hmemS : ∀ x, g x ∈ S := fun x => Finset.mem_image_of_mem g (Finset.mem_univ x)
  have hSc : Sᶜ.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    have hm := hg (fun k => if k = a ∨ k = b then 0 else k.val + 1)
    rcases pair_mode hab hm with h1 | h1
    · exact Finset.mem_compl.mp ha (by rw [← h1]; exact hmemS _)
    · exact Finset.mem_compl.mp hb (by rw [← h1]; exact hmemS _)
  have hS2 : S.card ≤ 2 ^ q := by
    calc S.card ≤ (Finset.univ : Finset (Fin q → Bool)).card := Finset.card_image_le
      _ = 2 ^ q := by simp
  have htot : S.card + Sᶜ.card = n := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  apply Nat.clog_le_of_le_pow
  omega

theorem solution : ∀ n : ℕ, 2 ≤ n → IsLeast {q | Solvable n q} (Nat.clog 2 (n - 1)) :=
  fun _ hn => ⟨solvable_clog hn, fun _ hq => clog_le_of_solvable hq⟩

end OMA.P_mo_287774

theorem OMA.solution : type_of% @OMA.S_mo_287774.main := OMA.P_mo_287774.solution
