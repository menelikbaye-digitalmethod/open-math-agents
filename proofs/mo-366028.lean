import OMAStatements.S_mo_366028
import Mathlib

private def g : (n : ℕ) → Fin n → ℕ
  | 0, i => i.elim0
  | n + 1, i => Fin.cases (∏ k, g n k) (fun j => (∏ k, g n k) + g n j) i

theorem OMA.solution : type_of% @OMA.S_mo_366028.main := by
  have hg (n : ℕ) : (∀ i, 0 < g n i) ∧ StrictMono (g n) ∧ ∀ i j, i < j → g n j - g n i ∣ g n i := by
    induction n with
    | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ n ih =>
      obtain ⟨hp, hsm, hdv⟩ := ih
      let L := ∏ k, g n k
      have hL : 0 < L := Finset.prod_pos fun k _ => hp k
      refine ⟨Fin.cases hL fun j => Nat.add_pos_left hL _, fun i j hij => ?_, fun i j hij => ?_⟩
      · refine Fin.cases (motive := fun i => ∀ j, i < j → g (n + 1) i < g (n + 1) j) (fun j hj => ?_) (fun a j hj => ?_) i j hij
        · cases j using Fin.cases with
          | zero => omega
          | succ b => simp [g, hp b]
        · cases j using Fin.cases with
          | zero => exact (Nat.not_lt_zero _ hj).elim
          | succ b => simp only [g]; exact Nat.add_lt_add_left (hsm (Fin.succ_lt_succ_iff.1 hj)) _
      · refine Fin.cases (motive := fun i => ∀ j, i < j → g (n + 1) j - g (n + 1) i ∣ g (n + 1) i) (fun j hj => ?_) (fun a j hj => ?_) i j hij
        · cases j using Fin.cases with
          | zero => omega
          | succ b => simpa [g] using Finset.dvd_prod_of_mem _ (Finset.mem_univ b)
        · cases j using Fin.cases with
          | zero => exact (Nat.not_lt_zero _ hj).elim
          | succ b =>
            have hd := hdv a b (Fin.succ_lt_succ_iff.1 hj)
            simpa [g, Nat.add_sub_add_left] using dvd_add (hd.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ a))) hd
  obtain ⟨hp, hsm, hdv⟩ := hg 9
  refine ⟨fun i => g 9 i, fun i j h => hsm.injective (Nat.cast_injective h), fun i => Nat.cast_pos.2 (hp i), fun i j hij t _ ⟨k, hk⟩ => ?_⟩
  have hd : ((g 9 i : ℤ) - g 9 j) ∣ g 9 i := by
    rcases lt_trichotomy i j with h | rfl | h
    · have h1 : ((g 9 j - g 9 i : ℕ) : ℤ) ∣ g 9 i := mod_cast hdv i j h
      rwa [Nat.cast_sub (hsm h).le, ← neg_dvd, neg_sub] at h1
    · exact (hij rfl).elim
    · have h1 : ((g 9 i - g 9 j : ℕ) : ℤ) ∣ g 9 j := mod_cast hdv j i h
      rw [Nat.cast_sub (hsm h).le] at h1
      simpa using dvd_add dvd_rfl h1
  obtain ⟨c, hcd⟩ := hd
  refine ⟨c * k, ?_⟩
  have hc' : (g 9 i : ℝ) = ((g 9 i : ℝ) - g 9 j) * c := by exact_mod_cast hcd
  dsimp only at hk ⊢
  rw [hc']; push_cast; linear_combination c * hk
