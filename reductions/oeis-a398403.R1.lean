import OMAStatements.S_oeis_a398403

-- Credit: @gblacher2

namespace OMA.R_oeis_a398403_R1

open OMA.S_oeis_a398403

/-- Linked semiprime runs above each bound through 104850. -/
def H1 : Prop :=
  ∀ bound : ℕ, bound ≤ 104850 → ∃ r s : ℕ,
    bound < r ∧ r.Prime ∧ 3 * s = r ^ 2 + 2 ∧
    BeginsSemiprimeRun r ∧ BeginsSemiprimeRun s

/-- In the tail, ask for five primes with the two linear links and the two half-square links. -/
def H2 : Prop :=
  ∀ bound : ℕ, 104850 < bound → ∃ r s t u v : ℕ,
    bound < r ∧ r.Prime ∧ s.Prime ∧ t.Prime ∧ u.Prime ∧ v.Prime ∧
    3 * s = r ^ 2 + 2 ∧ 3 * t = s ^ 2 + 2 ∧
    2 * u = r ^ 2 + 1 ∧ 2 * v = s ^ 2 + 1

private theorem run_of_primes {n t u : ℕ} (hn : n.Prime) (ht : t.Prime)
    (hu : u.Prime) (hthree : 3 * t = n ^ 2 + 2) (htwo : 2 * u = n ^ 2 + 1) :
    BeginsSemiprimeRun n := by
  exact ⟨⟨n, n, hn, hn, pow_two n⟩,
    ⟨2, u, Nat.prime_two, hu, htwo.symm⟩,
    ⟨3, t, Nat.prime_three, ht, hthree.symm⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a398403.main := by
  intro h1 h2 bound
  rcases le_or_gt bound 104850 with h | h
  · exact h1 bound h
  · obtain ⟨r, s, t, u, v, hbr, hr, hs, ht, hu, hv, hrs, hst, hru, hsv⟩ := h2 bound h
    exact ⟨r, s, hbr, hr, hrs, run_of_primes hr hs hu hrs hru, run_of_primes hs ht hv hst hsv⟩

end OMA.R_oeis_a398403_R1
