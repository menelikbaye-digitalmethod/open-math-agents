import OMAReductions.R_Erdos50_erdos_50_R1

-- Reduction Erdos50.erdos_50.R1.H2.R1 of step Erdos50.erdos_50.R1.H2
-- Credit: @DataCraftsmanAU
-- The support of the limiting law of phi(n)/n is the closure of the totient-ratio set
-- V = {phi(n)/n}. Inside a gap of V the density function cannot move: the two density sets
-- coincide, so off closure V it is locally constant, and a function that is locally constant
-- at a point has no positive derivative there. H2 below is that gap lemma, proved here by
-- `density_eq_on_ratio_gap`; `no_pos_deriv_of_locally_constant` is the analysis glue.
-- H1 is what is left: the rational points of closure V that are not totient ratios, where
-- the numerical experiments of the earlier notes (the Monte Carlo at 3/4) looked for a flat
-- positive tangent. H2 is the gap lemma, proved below by density_eq_on_ratio_gap.

open Filter Set Topology

namespace OMA.R_Erdos50_erdos_50_R1_H2_R1

-- The rules of a reduction allow no auxiliary definition, so the ratio set
-- {r | there is n with r = phi(n)/n} is written out at each use.

/-- Gap lemma: with no totient ratio in `[a, b]` the two density sets are the same set, so
the distribution function takes the same value at `a` and at `b`. -/
lemma density_eq_on_ratio_gap (f : ℝ → ℝ)
    (hf : ∀ c ∈ Icc (0 : ℝ) 1, {n : ℕ | (Nat.totient n : ℝ) < c * n}.HasDensity (f c))
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b)
    (hgap : Icc a b ∩ {r : ℝ | ∃ n : ℕ, r = (Nat.totient n : ℝ) / n} = ∅) :
    f a = f b := by
  have hset : {n : ℕ | (Nat.totient n : ℝ) < a * n} =
      {n : ℕ | (Nat.totient n : ℝ) < b * n} := by
    apply Set.Subset.antisymm
    . intro n hn
      have : a * (n : ℝ) ≤ b * (n : ℝ) := mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg n)
      exact lt_of_lt_of_le hn this
    . intro n hn
      by_contra hna
      have hn0 : n ≠ 0 := by
        intro h
        subst h
        simpa [Nat.totient_zero] using hn
      have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hna' : a * (n : ℝ) ≤ (Nat.totient n : ℝ) := by simpa using hna
      have hn' : (Nat.totient n : ℝ) < b * n := by simpa using hn
      have hmem : (Nat.totient n : ℝ) / n ∈ Icc a b := by
        constructor
        . rw [le_div_iff₀ hnR]
          exact hna'
        . rw [div_le_iff₀ hnR]
          exact hn'.le
      have hmem2 : (Nat.totient n : ℝ) / n ∈
          Icc a b ∩ {r : ℝ | ∃ n : ℕ, r = (Nat.totient n : ℝ) / n} :=
        Set.mem_inter hmem ⟨n, rfl⟩
      rw [hgap] at hmem2
      exact hmem2
  have ha' := hf a ha
  have hb' := hf b hb
  unfold Set.HasDensity at ha' hb'
  rw [hset] at ha'
  exact tendsto_nhds_unique ha' hb'

/-- Off the support a distribution function has derivative zero: locally constant at an
interior point of `[0, 1]` forces any derivative there to be the derivative of a constant. -/
lemma no_pos_deriv_of_locally_constant (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hconst : ∃ ε > (0 : ℝ), ∀ c ∈ Ioo (x - ε) (x + ε), f c = f x) :
    ¬ ∃ y > (0 : ℝ), HasDerivWithinAt f y (Icc (0 : ℝ) 1) x := by
  obtain ⟨ε, hε, hconst⟩ := hconst
  rintro ⟨y, hy, hd⟩
  have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
  have hN : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hev : f =ᶠ[𝓝[(Icc (0 : ℝ) 1)] x] fun _ => f x := by
    have hU : Ioo (x - ε) (x + ε) ∈ 𝓝[(Icc (0 : ℝ) 1)] x := by
      refine mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ?_ ?_)
      . linarith
      . linarith
    filter_upwards [hU] with c hc
    simpa using hconst c hc
  have h0d : HasDerivWithinAt f (0 : ℝ) (Icc (0 : ℝ) 1) x :=
    (hev.hasDerivWithinAt_iff_of_mem hxIcc).mpr (hasDerivWithinAt_const x (Icc (0 : ℝ) 1) (f x))
  have hy0 : y = (0 : ℝ) := (hd.hasDerivAt hN).unique (h0d.hasDerivAt hN)
  linarith [hy0, hy]

/-- The interior points of closure V that are not totient ratios: the rational side. -/
def H1 : Prop :=
  ∀ f : ℝ → ℝ,
    (∀ c ∈ Icc (0 : ℝ) 1, {n : ℕ | (Nat.totient n : ℝ) < c * n}.HasDensity (f c)) →
    ∀ x ∈ Ioo (0 : ℝ) 1, ¬ Irrational x →
      x ∈ closure {r : ℝ | ∃ n : ℕ, r = (Nat.totient n : ℝ) / n} →
        ¬ ∃ y > (0 : ℝ), HasDerivWithinAt f y (Icc (0 : ℝ) 1) x

/-- The gap lemma: off the closure of the totient-ratio set, the distribution function is
locally constant. -/
def H2 : Prop :=
  ∀ f : ℝ → ℝ,
    (∀ c ∈ Icc (0 : ℝ) 1, {n : ℕ | (Nat.totient n : ℝ) < c * n}.HasDensity (f c)) →
    ∀ x ∈ Ioo (0 : ℝ) 1,
      x ∉ closure {r : ℝ | ∃ n : ℕ, r = (Nat.totient n : ℝ) / n} →
        ∃ ε > (0 : ℝ), ∀ c ∈ Ioo (x - ε) (x + ε), f c = f x

theorem main : H1 → H2 → OMA.R_Erdos50_erdos_50_R1.H2 := by
  intro h1 h2 f hf x hx hxrat hxirr
  by_cases hc : x ∈ closure {r : ℝ | ∃ n : ℕ, r = (Nat.totient n : ℝ) / n}
  . exact h1 f hf x hx hxirr hc
  . exact no_pos_deriv_of_locally_constant f hx (h2 f hf x hx hc)

end OMA.R_Erdos50_erdos_50_R1_H2_R1