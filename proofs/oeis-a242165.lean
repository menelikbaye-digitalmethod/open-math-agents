import OMAStatements.S_oeis_a242165
import Mathlib

-- Problem: A242165, existence of a(n) iff Goldbach in Fermi-Dirac arithmetic, and Goldbach implies it.
-- n-k, n+k sum to 2n; conversely use the smaller summand x with k = n - x; p = p^(2^0).

open OMA.S_oeis_a242165 in
theorem OMA.solution : type_of% @OMA.S_oeis_a242165.main := by
  refine ⟨⟨fun h m hm ⟨n, e⟩ => ?_, fun h n hn => ?_⟩, fun h m hm he => ?_⟩
  · obtain ⟨k, _, h1, h2⟩ := h n (by omega)
    exact ⟨n - k, n + k, h1, h2, by omega⟩
  · obtain ⟨x, y, hx, hy, e⟩ := h (n + n) (by omega) ⟨n, rfl⟩
    rcases le_total x y with l | l
    · exact ⟨n - x, by omega, by convert hx using 2; omega, by convert hy using 2; omega⟩
    · exact ⟨n - y, by omega, by convert hy using 2; omega, by convert hx using 2; omega⟩
  · obtain ⟨x, y, hx, hy, e⟩ := h m hm he
    exact ⟨x, y, ⟨x, 0, hx, by simp⟩, ⟨y, 0, hy, by simp⟩, e⟩
