import OMAReductions.R_Andrica_andrica_conjecture_R1_H2_R1

namespace OMA.PAndrica

def pl : ℕ → ℕ → ℕ → Bool
  | 0, x, d => Nat.blt x (d * d)
  | f + 1, x, d => Nat.blt x (d * d) || (Nat.blt 0 (x % d) && pl f x (d + 2))

theorem pl_sound : ∀ f x d, pl f x d = true → ∀ m, d ≤ m → m * m ≤ x → m % 2 = d % 2 → x % m ≠ 0 := by
  intro f
  induction f with
  | zero =>
    intro x d h m hm hmx _
    simp only [pl, Nat.blt_eq] at h
    nlinarith [Nat.mul_le_mul hm hm]
  | succ f ih =>
    intro x d h m hm hmx hpar
    simp only [pl, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · nlinarith [Nat.mul_le_mul hm hm]
    · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · omega
      · exact ih x (d + 2) h2 m (by omega) hmx (by omega)

def pB (x : ℕ) : Bool := Nat.beq x 2 || (Nat.blt 2 x && Nat.blt 0 (x % 2) && pl 2000 x 3)

theorem pB_sound {x : ℕ} (h : pB x = true) : x.Prime := by
  simp only [pB, Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true, Nat.blt_eq] at h
  rcases h with rfl | ⟨⟨h1, h2⟩, h3⟩
  · exact Nat.prime_two
  · by_contra hp
    have h4 := Nat.minFac_prime (show x ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (show 0 < x by omega) hp
    have hd := Nat.minFac_dvd x
    have hodd : x.minFac % 2 = 1 := by
      rcases h4.eq_two_or_odd with h5 | h5
      · rw [h5] at hd; omega
      · exact h5
    rcases Nat.eq_or_lt_of_le h4.two_le with h5 | h5
    · omega
    · exact pl_sound _ _ _ h3 _ (by omega) (by nlinarith) (by omega) (Nat.mod_eq_zero_of_dvd hd)

def srch (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, p => P p || srch P f (p + 1)

theorem srchS (P : ℕ → Bool) : ∀ f p, srch P f p = true → ∃ q, p ≤ q ∧ P q = true := by
  intro f
  induction f with
  | zero => intro p h; simp [srch] at h
  | succ f ih =>
    intro p h
    simp only [srch, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨p, le_rfl, h⟩
    · obtain ⟨q, hq, h⟩ := ih _ h; exact ⟨q, by omega, h⟩

def go (Q : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, n => Q n && go Q c (n + 1)

theorem goS (Q : ℕ → Bool) : ∀ c n, go Q c n = true → ∀ i < c, Q (n + i) = true := by
  intro c
  induction c with
  | zero => intro _ _ i hi; omega
  | succ c ih =>
    intro n h i hi
    simp only [go, Bool.and_eq_true] at h
    rcases i with _ | i
    · exact h.1
    · rw [show n + (i + 1) = n + 1 + i by omega]; exact ih _ h.2 i (by omega)

def Q (x : ℕ) : Bool :=
  srch (fun p => pB p && Nat.blt (x ^ 2) p && Nat.blt p (x * (x + 1))) x (x ^ 2 + 1)

set_option maxRecDepth 100000 in
theorem hgo : go Q 999 2 = true := by decide +kernel

end OMA.PAndrica

open OMA.PAndrica in
theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R1_H2_R1.H1 := by
  intro x h1 h2
  have := goS _ _ _ hgo (x - 2) (by omega)
  rw [show 2 + (x - 2) = x by omega] at this
  obtain ⟨p, -, hp⟩ := srchS _ _ _ this
  simp only [Bool.and_eq_true, Nat.blt_eq] at hp
  exact ⟨p, Finset.mem_Ioo.2 ⟨hp.1.2, hp.2⟩, pB_sound hp.1.1⟩
