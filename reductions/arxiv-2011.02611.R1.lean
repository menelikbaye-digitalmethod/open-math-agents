import OMAStatements.S_arxiv_2011_02611

-- Credit: @JohannesDav
namespace OMA.R_arxiv_2011_02611_R1
open OMA.S_arxiv_2011_02611

/-- The dimension bound exceeds the number of excluded weight-one coefficients
at a suitable even torsion order. The three exceptional ranges use published
small-index dimension bounds. -/
def H1 : Prop := by
  classical
  let bad (t m b r : ℤ) : ℕ :=
    ((2*m*r^2 + t*(m-2*b^2) - |(b*r) % (2*t) - t|^2 + 8*m*t-1) / (8*m*t)).toNat
  exact ∀ m : ℕ, 61 < m → m ≠ 62 → m ≠ 94 →
    ∃ d t : ℕ, 0 < d ∧ 2 ≤ t ∧ m = t+2*d^2 ∧
      (∑ r ∈ Finset.Ico 1 t, bad t m (2*d) r) < ((t+2)^2+6)/12-1

/-- The weak Jacobi ring supplies the small cases and the odd-weight coefficient
space. The scalar series in C absorbs the eta denominator of the odd theta
numerator. -/
def H2 : Prop := by
  classical
  let C (d : ℕ) (a : ℕ → ℂ) (f : ℤ → ℤ → ℂ) (k L : ℤ) : ℂ :=
    ∑' j : ℤ, (if j%2=0 then (1:ℂ) else -1) *
      (let N := k-j*(j+1)/2
       ∑ e ∈ Finset.range (N.toNat+1), a e * f (N-e) (L-(d:ℤ)*(2*j+1)))
  exact (∀ m : ℕ, 0 < m → (m ≤ 61 ∨ m = 62 ∨ m = 94) →
      ∃ b φ c, IsWeakJacobiForm m φ c ∧ (∃ N L, c N L ≠ 0) ∧ SlowGrowing m 0 b c) ∧
    ∀ m d t : ℕ, 0 < d → 2 ≤ t → m = t+2*d^2 →
    ∃ (V : Submodule ℂ (ℤ → ℤ → ℂ)) (a : ℕ → ℂ), FiniteDimensional ℂ V ∧
      ((t+2)^2+6)/12-1 ≤ Module.finrank ℂ V ∧
      (∀ f ∈ V, (∀ N L : ℤ, N < 0 → f N L = 0) ∧
      (∀ N L : ℤ, f N (-L) = - f N L) ∧
      (∀ N L k : ℤ, f (N+k*L+(t:ℤ)*k^2) (L+2*(t:ℤ)*k) = f N L)) ∧
      ∀ f ∈ V, f ≠ 0 → ∃ φ, IsWeakJacobiForm m φ (C d a f) ∧ ∃ N L, C d a f N L ≠ 0

/-- Rank-nullity in the odd coefficient space, using elliptic translation to
reduce every coefficient constraint to one of the finitely many representatives. -/
def H3 : Prop := by
  classical
  let bad (t m b r : ℤ) : ℕ :=
    ((2*m*r^2 + t*(m-2*b^2) - |(b*r) % (2*t) - t|^2 + 8*m*t-1) / (8*m*t)).toNat
  exact ∀ (m d t : ℕ) (V : Submodule ℂ (ℤ → ℤ → ℂ)), 0 < m → 2 ≤ t →
    FiniteDimensional ℂ V → (∑ r ∈ Finset.Ico 1 t, bad t m (2*d) r) < Module.finrank ℂ V →
    (∀ f ∈ V, (∀ N L : ℤ, N < 0 → f N L = 0) ∧
      (∀ N L : ℤ, f N (-L) = - f N L) ∧
      (∀ N L k : ℤ, f (N+k*L+(t:ℤ)*k^2) (L+2*(t:ℤ)*k) = f N L)) →
    ∃ f ∈ V, f ≠ 0 ∧ ∀ N L : ℤ, f N L ≠ 0 →
      (t:ℤ)*((m:ℤ)-2*(2*(d:ℤ))^2)-|((2*(d:ℤ))*L) % (2*(t:ℤ))-(t:ℤ)|^2 ≤
        2*(m:ℤ)*(4*(t:ℤ)*N-L^2)

/-- The odd theta factor bounds polarity and cancels every sum on a torsion
line. The scalar factor may be any series in nonnegative powers of q. -/
def H4 : Prop := by
  classical
  let C (d : ℕ) (a : ℕ → ℂ) (f : ℤ → ℤ → ℂ) (k L : ℤ) : ℂ :=
    ∑' j : ℤ, (if j%2=0 then (1:ℂ) else -1) *
      (let N := k-j*(j+1)/2
       ∑ e ∈ Finset.range (N.toNat+1), a e * f (N-e) (L-(d:ℤ)*(2*j+1)))
  exact ∀ (m d t : ℕ) (a : ℕ → ℂ) (f : ℤ → ℤ → ℂ),
    0 < d → 2 ≤ t → m = t+2*d^2 → (∀ N L : ℤ, f N L ≠ 0 →
      (t:ℤ)*((m:ℤ)-2*(2*(d:ℤ))^2)-|((2*(d:ℤ))*L) % (2*(t:ℤ))-(t:ℤ)|^2 ≤
        2*(m:ℤ)*(4*(t:ℤ)*N-L^2)) →
    (∀ N L : ℤ, C d a f N L ≠ 0 → L^2-4*(m:ℤ)*N ≤ (2*(d:ℤ))^2) ∧
      ∀ n l : ℤ, HasSum (fun r : ℤ => C d a f (n*r) (l-2*(d:ℤ)*r)) 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2011_02611.main := by
  intro hcount hforms hkernel htheta m hm
  rcases hforms with ⟨hsmall, hspace⟩
  by_cases hs : m ≤ 61 ∨ m = 62 ∨ m = 94
  · obtain ⟨b, φ, c, hw, hn, hg⟩ := hsmall m hm hs
    exact ⟨0, b, φ, c, hw, hn, hg⟩
  push_neg at hs
  obtain ⟨d, t, hd, ht, hmt, hgap⟩ := hcount m hs.1 hs.2.1 hs.2.2
  obtain ⟨V, a, hfin, hdim, laws, lift⟩ := hspace m d t hd ht hmt
  obtain ⟨f, hf, hne, hbound⟩ := hkernel m d t V hm ht hfin (lt_of_lt_of_le hgap hdim) laws
  obtain ⟨φ, hφ, hn⟩ := lift f hf hne
  obtain ⟨hp, hz⟩ := htheta m d t a f hd ht hmt hbound
  refine ⟨0, 2*d, φ, _, hφ, hn, ?_, ?_, 0, ?_⟩
  · simp [polarity]
    positivity
  · intro N L H
    by_contra hne
    have h := hp N L hne
    simp [polarity] at H
    exact (not_lt_of_ge h H)
  · intro n l
    exact ⟨0, by simpa using hz n l, by simp⟩

end OMA.R_arxiv_2011_02611_R1
