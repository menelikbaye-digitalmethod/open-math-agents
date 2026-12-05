import OMAReductions.R_oeis_a400795_R1

open Nat

theorem OMA.solution : OMA.R_oeis_a400795_R1.H1 := by
  intro p a b y P _ M S R A B h
  obtain ⟨g, u, v, G, C, rfl, rfl⟩ := exists_coprime' (gcd_pos_of_pos_left b (pos_of_gt A))
  have H (k) := @eq_one_of_dvd_coprimes u v k C
  have := H 2
  change (_-_)/2=_ at h
  rw [gcd_mul_right, C, one_mul] at *
  rw [show u*g*(v*g) + u*g + v*g - g = g*(g*(u*v)+(u+v-1)) by apply Nat.sub_eq_of_eq_add; cases u <;> grind] at h
  have e : 2*(2*p-1) = _ := h ▸ two_mul_div_two_of_even (by grind)
  refine ⟨?_, u, v, by grind, by grind, by grind⟩
  by_contra
  have := le_of_dvd two_pos ((coprime_of_dvd fun k K x => R k K.one_lt (by have := le_of_dvd G x; omega)).dvd_of_dvd_mul_right ⟨_, e⟩)
  interval_cases g
  · have := H 3
    have h : (u+1)*(v+1) = p*4 := by grind
    rcases P.dvd_mul.1 ⟨4, h⟩ with h|h <;> have := le_of_dvd (by omega) h
    · have : v ≤ 3 := by nlinarith
      interval_cases v <;> omega
    · have : u ≤ 3 := by nlinarith
      interval_cases u <;> omega
  · have h : (2*u+1)*(2*v+1) = 4*p+1 := by grind
    grind [S _ ⟨_, h.symm⟩, S _ (Dvd.intro_left _ h)]
