import OMAReductions.R_Erdos1056_erdos_1056_variants_noll_simmons_R1
import Mathlib

namespace OMA.Aux_Erdos1056_erdos_1056_variants_noll_simmons_R1_H1

/-- Telescoping: `(a - 1)! * ∏ x ∈ [a, c), x = (c - 1)!` for `1 ≤ a ≤ c`. -/
lemma tele (a c : ℕ) (ha : 1 ≤ a) (hac : a ≤ c) :
    (a - 1).factorial * ∏ x ∈ Finset.Ico a c, x = (c - 1).factorial := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [← Finset.prod_Ico_id_eq_factorial a', ← Finset.prod_Ico_id_eq_factorial c']
  exact Finset.prod_Ico_consecutive (fun x => x) (by omega) (by omega)

end OMA.Aux_Erdos1056_erdos_1056_variants_noll_simmons_R1_H1

theorem OMA.solution : OMA.R_Erdos1056_erdos_1056_variants_noll_simmons_R1.H1 := by
  intro h
  rw [Filter.eventually_atTop]
  refine ⟨2, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨p, hp, b, hb, hb0, hbk, hall⟩ := h m (by omega)
  have hpos : ∀ i : Fin (m + 1), 1 ≤ b i := fun i =>
    le_trans hb0 (hb.monotone (Fin.le_def.mpr (Nat.zero_le _)))
  have hle : ∀ i : Fin (m + 1), b i ≤ p := fun i =>
    le_trans (hb.monotone (Fin.le_def.mpr (Nat.lt_succ_iff.mp i.isLt))) hbk
  have key : ∀ n (hn : n < m + 1),
      (b ⟨n, hn⟩ - 1).factorial ≡ (b ⟨0, Nat.zero_lt_succ m⟩ - 1).factorial [MOD p] := by
    intro n
    induction n with
    | zero => intro hn; exact Nat.ModEq.refl _
    | succ n ih =>
      intro hn
      have hn' : n < m := by omega
      have hn2 : n < m + 1 := by omega
      have ih' := ih hn2
      have hprod := hall ⟨n, hn'⟩
      have e : (⟨n, hn'⟩ : Fin m).castSucc + 1 = ⟨n + 1, hn⟩ := by
        rw [Fin.coeSucc_eq_succ]; rfl
      rw [e] at hprod
      have hprod' : (∏ x ∈ Finset.Ico (b ⟨n, hn2⟩) (b ⟨n + 1, hn⟩), x) ≡ 1 [MOD p] := hprod
      have hmono : b ⟨n, hn2⟩ ≤ b ⟨n + 1, hn⟩ :=
        hb.monotone (Fin.le_def.mpr (Nat.le_succ n))
      have t := OMA.Aux_Erdos1056_erdos_1056_variants_noll_simmons_R1_H1.tele
        (b ⟨n, hn2⟩) (b ⟨n + 1, hn⟩) (hpos _) hmono
      have h2 := hprod'.mul_left ((b ⟨n, hn2⟩ - 1).factorial)
      rw [t, mul_one] at h2
      exact h2.trans ih'
  refine ⟨p, hp, fun i => b i - 1, ?_, ?_, ?_⟩
  · intro i j hij
    have h1 := hb hij
    have h3 := hpos i
    show b i - 1 < b j - 1
    omega
  · intro i
    have h1 := hpos i
    have h3 := hle i
    show b i - 1 < p
    omega
  · intro i j
    exact (key i.val i.isLt).trans (key j.val j.isLt).symm
