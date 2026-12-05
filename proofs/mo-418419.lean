import OMAStatements.S_mo_418419
import Mathlib

-- Z is integrally closed in Q and (2) is prime, but 2 is a unit of Q. Shortens @cclyles's proof.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418419.main) := fun h =>
  (h ℤ ℚ (algebraMap ℤ ℚ).injective_int ((isIntegrallyClosed_iff_isIntegrallyClosedIn ℚ).1 inferInstance) _
    ((Ideal.span_singleton_prime two_ne_zero).2 Int.prime_two)).ne_top
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self 2)) (by simp))
