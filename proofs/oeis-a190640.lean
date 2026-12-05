import OMAStatements.S_oeis_a190640

open OMA.S_oeis_a190640

namespace OMA.P_oeis_a190640

def ok (q : ℕ) : Prop := ∀ d ∈ Nat.digits 3 q, d = 0 ∨ d = 2

lemma d2 (p : ℕ) : Nat.digits 3 (3 * p + 2) = 2 :: Nat.digits 3 p := by
  rw [show 3 * p + 2 = 2 + 3 * p by omega]
  exact Nat.digits_add 3 (by norm_num) 2 p (by norm_num) (Or.inl (by norm_num))

lemma dg {p : ℕ} (h : CantorParent p) : ok p := by
  induction h with
  | root => simp [ok]
  | @left p hp ih =>
    intro d hd
    rcases Nat.eq_zero_or_pos p with rfl | hpos
    · simp at hd
    · rw [Nat.digits_base_mul (by norm_num) hpos, List.mem_cons] at hd
      exact hd.elim Or.inl (fun h => ih d h)
  | @right p hp ih =>
    intro d hd
    rw [d2, List.mem_cons] at hd
    exact hd.elim Or.inr (fun h => ih d h)

lemma pd (q : ℕ) : ok q → CantorParent q := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact fun _ => CantorParent.root
    · intro h
      have e : Nat.digits 3 q = q % 3 :: Nat.digits 3 (q / 3) := Nat.digits_def' (by norm_num) hq
      simp only [ok] at h
      rw [e, List.forall_mem_cons] at h
      have hp : CantorParent (q / 3) := ih _ (by omega) h.2
      rcases h.1 with h1 | h1
      · rw [show q = 3 * (q / 3) by omega]; exact CantorParent.left hp
      · rw [show q = 3 * (q / 3) + 2 by omega]; exact CantorParent.right hp

lemma key (m : ℕ) : digitTerm (m + 1) ↔ gapNumerator m := by
  constructor
  · rintro ⟨hm, hd⟩
    refine ⟨(m + 1) / 3, pd _ ?_, by omega⟩
    have e : Nat.digits 3 (m + 1) = (m + 1) % 3 :: Nat.digits 3 ((m + 1) / 3) :=
      Nat.digits_def' (by norm_num) (by omega)
    simp only [ok]
    rw [e, List.forall_mem_cons] at hd
    exact hd.2
  · rintro ⟨p, hp, rfl⟩
    refine ⟨by omega, ?_⟩
    rw [show 3 * p + 1 + 1 = 3 * p + 2 by omega, d2, List.forall_mem_cons]
    exact ⟨Or.inr rfl, dg hp⟩

lemma p2 (N : ℕ) : CantorParent (2 * 3 ^ N) := by
  induction N with
  | zero => simpa using CantorParent.right CantorParent.root
  | succ N ih =>
    rw [pow_succ, show 2 * (3 ^ N * 3) = 3 * (2 * 3 ^ N) by ring]
    exact .left ih

lemma dti : (setOf digitTerm).Infinite :=
  Set.infinite_of_forall_exists_gt fun a =>
    ⟨3 * (2 * 3 ^ a) + 2, (key _).2 ⟨2 * 3 ^ a, p2 a, by ring⟩,
      by have := Nat.lt_pow_self (n := a) (by norm_num : 1 < 3); omega⟩

end OMA.P_oeis_a190640

open OMA.P_oeis_a190640 in
theorem OMA.solution : type_of% @OMA.S_oeis_a190640.main := by
  intro i
  have h0 : ¬ digitTerm 0 := by intro h; have := h.1; omega
  have hi : Nat.nth digitTerm i ≠ 0 := by
    have := (Nat.nth_mem_of_infinite dti i).1
    omega
  have h := Nat.nth_add_one (p := digitTerm) (n := i) h0 hi
  simp only [key] at h
  exact h.symm
