import OMAReductions.R_oeis_a022552_R1
import Mathlib

/-!
# oeis-a022552.R1.H1: the finite range n ≤ 500

Every n ≤ 500 is x^2 + y^2 + z^3 or x^2 + y^2 + z^3 + 2 with x, y < 23 and z < 8: a Boolean search
checked by the kernel.
-/

namespace A022552F

def ok (n : ℕ) : Bool :=
  (List.range 23).any fun x => (List.range 23).any fun y => (List.range 8).any fun z =>
    n == x ^ 2 + y ^ 2 + z ^ 3 || n == x ^ 2 + y ^ 2 + z ^ 3 + 2

def allok : Bool := (List.range 501).all ok

set_option maxRecDepth 100000 in
lemma allok_true : allok = true := by decide +kernel

end A022552F

theorem OMA.solution : OMA.R_oeis_a022552_R1.H1 := by
  intro n hn
  have h := A022552F.allok_true
  simp only [A022552F.allok, List.all_eq_true, List.mem_range] at h
  have h1 := h n (by omega)
  simp only [A022552F.ok, List.any_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h1
  obtain ⟨x, -, y, -, z, -, hxyz⟩ := h1
  exact ⟨x, y, z, hxyz⟩
