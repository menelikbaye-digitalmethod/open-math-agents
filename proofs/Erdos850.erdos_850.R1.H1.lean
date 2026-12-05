import OMAReductions.R_Erdos850_erdos_850_R1
lemma L {a b d k : ℕ} (ha : 0 < a) (e : b = a + d) (h : a * b ∣ d ^ k) : a.primeFactors = b.primeFactors := by
  subst e; ext p; simp [Nat.mem_primeFactors, ha.ne']
  intro hp
  have f (g : p ∣ a * (a + d)) : p ∣ d := hp.dvd_of_dvd_pow (g.trans h)
  exact ⟨fun g => (Nat.dvd_add_left (f (g.mul_right _))).2 g, fun g => (Nat.dvd_add_left (f (g.mul_left _))).1 g⟩
theorem OMA.solution : OMA.R_Erdos850_erdos_850_R1.H1 := by
  rintro ⟨x, d, k, hx, hd, h⟩
  exact ⟨x, x + d, by omega, L (by omega) rfl (.trans ⟨(x+1)*(x+2)*(x+d+1)*(x+d+2), by ring⟩ h), L (by omega) (by omega) (.trans ⟨x*(x+2)*(x+d)*(x+d+2), by ring⟩ h), L (by omega) (by omega) (.trans ⟨x*(x+1)*(x+d)*(x+d+1), by ring⟩ h)⟩
