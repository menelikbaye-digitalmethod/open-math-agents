import OMAReductions.R_oeis_a024206_R1

theorem OMA.solution : OMA.R_oeis_a024206_R1.H1 := by
  intro n p _ hp h
  have := hp.two_le.trans le_primorial_self
  change _/4-1+1 = _ at h
  rcases Nat.even_or_odd (n+1) with ⟨s, hs⟩ | ⟨s, hs⟩
  · have e : (n+1)^2 = 4*(s*s) := by rw [hs]; ring
    have := Nat.isUnit_iff.1 (squarefree_primorial p s (dvd_of_eq (by omega)))
    subst this; omega
  · have e : (n+1)^2 = 4*(s*s+s)+1 := by rw [hs]; ring
    exact ⟨⟨s, hs⟩, by omega, fun r hr hrq => not_le.1 fun hle => hr.not_dvd_one ((Nat.dvd_add_right ((hr.dvd_primorial_iff.2 hle).mul_left 4)).1 ((show (n+1)^2 = 4*primorial p+1 by omega) ▸ hrq.pow two_ne_zero))⟩
