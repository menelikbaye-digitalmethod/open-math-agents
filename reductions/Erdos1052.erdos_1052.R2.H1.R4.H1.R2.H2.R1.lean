import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R2

/-! Gaussian descent reduces the height bound to finitely many binary cubics. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R2_H2_R1

/-- In the Gaussian factorization of Y + di, primes outside 2d occur
to exponents divisible by three, leaving finitely many possible twists. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ twists : Finset (ℤ × ℤ), ∀ X Y : ℕ,
    Y ^ 2 + d ^ 2 = X ^ 3 → ∃ t ∈ twists, ∃ u v : ℤ,
      (Y : ℤ) = t.1 * (u ^ 3 - 3*u*v^2) - t.2 * (3*u^2*v - v^3) ∧
      (d : ℤ) = t.2 * (u ^ 3 - 3*u*v^2) + t.1 * (3*u^2*v - v^3)

/-- Thue finiteness for the imaginary part of a twisted Gaussian cube.
For a nonzero twist the binary cubic has three distinct projective roots. -/
def H2 : Prop :=
  ∀ a b k : ℤ, k ≠ 0 → ∃ roots : Finset (ℤ × ℤ), ∀ u v : ℤ,
    k = b * (u ^ 3 - 3*u*v^2) + a * (3*u^2*v - v^3) → (u,v) ∈ roots

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R2.H2 := by
  classical
  intro descent thue
  have per (d : ℕ) (hd : 0 < d) : ∃ B : ℕ, ∀ X Y : ℕ, Y^2 + d^2 = X^3 → Y ≤ B := by
    obtain ⟨twists, ht⟩ := descent d hd
    have hk : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    let roots (t : ℤ × ℤ) := (thue t.1 t.2 d hk).choose
    let val (t z : ℤ × ℤ) :=
      (t.1 * (z.1^3 - 3*z.1*z.2^2) - t.2 * (3*z.1^2*z.2 - z.2^3)).natAbs
    refine ⟨twists.sup (fun t => (roots t).sup (val t)), ?_⟩
    intro X Y h
    obtain ⟨t, hmem, u, v, hy, he⟩ := ht X Y h
    have hm : (u,v) ∈ roots t := (thue t.1 t.2 d hk).choose_spec u v he
    have hv : Y = val t (u,v) := congrArg Int.natAbs hy
    rw [hv]
    exact (Finset.le_sup (f := val t) hm).trans
      (Finset.le_sup (f := fun s => (roots s).sup (val s)) hmem)
  refine ⟨fun d => if hd : 0 < d then (per d hd).choose else 0, ?_⟩
  intro d hd
  simpa only [dif_pos hd] using (per d hd).choose_spec

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R2_H2_R1
