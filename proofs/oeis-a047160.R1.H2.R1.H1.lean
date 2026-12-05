import OMAReductions.R_oeis_a047160_R1_H2_R1

namespace OMA.A160

def pl : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, x, d => Nat.blt x (d * d) || (Nat.blt 0 (x % d) && pl f x (d + 2))

theorem pl_sound : ∀ f x d, pl f x d = true → ∀ m, d ≤ m → m * m ≤ x → m % 2 = d % 2 → x % m ≠ 0 := by
  intro f
  induction f with
  | zero => intro x d h; simp [pl] at h
  | succ f ih =>
    intro x d h m hm hmx hpar
    simp only [pl, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · nlinarith [Nat.mul_le_mul hm hm]
    · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · omega
      · exact ih x (d + 2) h2 m (by omega) hmx (by omega)

def pB (x : ℕ) : Bool := Nat.blt 2 x && Nat.blt 0 (x % 2) && pl 1000 x 3

theorem pB_sound {x : ℕ} (h : pB x = true) : x.Prime := by
  simp only [pB, Bool.and_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
  by_contra hp
  have h2 := Nat.minFac_prime (show x ≠ 1 by omega)
  have hs := Nat.minFac_sq_le_self (show 0 < x by omega) hp
  have hd := Nat.minFac_dvd x
  have hodd : x.minFac % 2 = 1 := by
    rcases h2.eq_two_or_odd with h3 | h3
    · rw [h3] at hd; omega
    · exact h3
  rcases Nat.eq_or_lt_of_le h2.two_le with h3 | h3
  · omega
  · exact pl_sound _ _ _ h.2 _ (by omega) (by nlinarith) (by omega) (Nat.mod_eq_zero_of_dvd hd)

def srch : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, n, m => (pB (n - m) && pB (n + m)) || srch f n (m + 1)

theorem srchS : ∀ f n m, srch f n m = true → ∃ j, m ≤ j ∧ j ≤ n ∧ (n - j).Prime ∧ (n + j).Prime := by
  intro f
  induction f with
  | zero => intro n m h; simp [srch] at h
  | succ f ih =>
    intro n m h
    simp only [srch, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | h
    · have p1 := pB_sound h1
      exact ⟨m, le_rfl, by have := p1.two_le; omega, p1, pB_sound h2⟩
    · obtain ⟨j, h1, h2⟩ := ih n (m + 1) h
      exact ⟨j, by omega, h2⟩

def go : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, n => srch 200 n 0 && go c (n + 1)

theorem goS : ∀ c n, go c n = true → ∀ i < c, srch 200 (n + i) 0 = true := by
  intro c
  induction c with
  | zero => intro _ _ i hi; omega
  | succ c ih =>
    intro n h i hi
    simp only [go, Bool.and_eq_true] at h
    rcases i with _ | i
    · exact h.1
    · rw [show n + (i + 1) = n + 1 + i by omega]; exact ih _ h.2 i (by omega)

set_option maxRecDepth 100000 in
theorem hgo : go 1999 1002 = true := by decide +kernel

end OMA.A160

theorem OMA.solution : OMA.R_oeis_a047160_R1_H2_R1.H1 := by
  intro n _ h1 h2
  have := OMA.A160.goS _ _ OMA.A160.hgo (n - 1002) (by omega)
  rw [show 1002 + (n - 1002) = n by omega] at this
  obtain ⟨j, -, h⟩ := OMA.A160.srchS _ _ _ this
  exact ⟨j, h⟩
