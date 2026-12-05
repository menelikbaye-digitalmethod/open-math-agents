import OMAReductions.R_oeis_a030173_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a030173_R1.H1 := by
  rintro d ⟨hd, p, q, hp, hq, hpq⟩
  refine ⟨hd, ?_⟩
  rcases Nat.even_or_odd d with he | ho
  · exact Or.inl he
  · right
    have hq2 : q = 2 := by
      rcases hq.eq_two_or_odd' with h | h
      · exact h
      · exfalso
        rcases hp.eq_two_or_odd' with h' | h'
        · have := hq.two_le
          omega
        · obtain ⟨a, ha⟩ := h
          obtain ⟨b, hb⟩ := h'
          obtain ⟨c, hc⟩ := ho
          omega
    subst hq2
    obtain ⟨c, hc⟩ := ho
    exact ⟨p, hp, ⟨c + 1, by omega⟩, hpq⟩
