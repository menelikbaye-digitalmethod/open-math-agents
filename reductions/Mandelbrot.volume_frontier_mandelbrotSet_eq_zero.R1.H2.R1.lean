import OMAReductions.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1

namespace OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1

open Set Metric

/-- Uniform short disks for the portion of a bounded horizontal strip near the real axis. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ∃ z : Fin (4*n+1) → ℂ,
    {x : ℂ | |x.re| ≤ 2 ∧ |x.im| ≤ 1/(n:ℝ)} ⊆ ⋃ i, closedBall (z i) (2/(n:ℝ))

/-- The upper boundary at every fixed strictly positive height has arbitrarily
small finite covers in squared-radius cost. -/
def H2 : Prop := ∀ δ : ℝ, 0 < δ → ∀ m : ℕ,
    (∃ (N : ℕ) (z : Fin N → ℂ) (r : Fin N → ℝ), (∀ i, 0 ≤ r i) ∧ ((frontier Mandelbrot.mandelbrotSet ∩ {z | δ ≤ z.im}) ⊆ ⋃ i, closedBall (z i) (r i)) ∧ (∑ i, (r i)^2) ≤ (1/((m:ℝ)+1)))

theorem mono {s t : Set ℂ} {e : ℝ} (h : (∃ (N : ℕ) (z : Fin N → ℂ) (r : Fin N → ℝ), (∀ i, 0 ≤ r i) ∧ (t ⊆ ⋃ i, closedBall (z i) (r i)) ∧ (∑ i, (r i)^2) ≤ e)) (incl : s ⊆ t) : (∃ (N : ℕ) (z : Fin N → ℂ) (r : Fin N → ℝ), (∀ i, 0 ≤ r i) ∧ (s ⊆ ⋃ i, closedBall (z i) (r i)) ∧ (∑ i, (r i)^2) ≤ e) := by
  obtain ⟨N,z,r,hr,ht,hb⟩ := h
  exact ⟨N,z,r,hr,incl.trans ht,hb⟩

theorem join {s t : Set ℂ} {e f : ℝ} (hs : (∃ (N : ℕ) (z : Fin N → ℂ) (r : Fin N → ℝ), (∀ i, 0 ≤ r i) ∧ (s ⊆ ⋃ i, closedBall (z i) (r i)) ∧ (∑ i, (r i)^2) ≤ e)) (ht : (∃ (N : ℕ) (z : Fin N → ℂ) (r : Fin N → ℝ), (∀ i, 0 ≤ r i) ∧ (t ⊆ ⋃ i, closedBall (z i) (r i)) ∧ (∑ i, (r i)^2) ≤ f)) :
    (∃ (N : ℕ) (z : Fin N → ℂ) (r : Fin N → ℝ), (∀ i, 0 ≤ r i) ∧ ((s ∪ t) ⊆ ⋃ i, closedBall (z i) (r i)) ∧ (∑ i, (r i)^2) ≤ (e+f)) := by
  obtain ⟨M,z,r,hr,hs,hb⟩ := hs
  obtain ⟨N,w,q,hq,ht,hc⟩ := ht
  refine ⟨M+N, Fin.addCases z w, Fin.addCases r q, ?_, ?_, ?_⟩
  · intro i
    exact Fin.addCases (fun j => by simpa using hr j) (fun j => by simpa using hq j) i
  · intro x hx
    rcases hx with hx|hx
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hx)
      exact mem_iUnion.mpr ⟨Fin.castAdd N i,by simpa using hi⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp (ht hx)
      exact mem_iUnion.mpr ⟨Fin.natAdd M j,by simpa using hj⟩
  · simpa [Fin.sum_univ_add] using add_le_add hb hc

theorem boundary_bound {x : ℂ} (hx : x ∈ frontier Mandelbrot.mandelbrotSet) : |x.re| ≤ 2 := by
  have sub : Mandelbrot.mandelbrotSet ⊆ {z : ℂ | ‖z‖ ≤ 2} := by
    intro z hz
    rw [Mandelbrot.mandelbrotSet_eq] at hz
    simpa using hz 1
  have closed : IsClosed {z : ℂ | ‖z‖ ≤ 2} := isClosed_le continuous_norm continuous_const
  exact (Complex.abs_re_le_norm x).trans ((closure_minimal sub closed) (frontier_subset_closure hx))

theorem cost {n : ℕ} (hn : 0 < n) :
    (∑ _j : Fin (4*n+1), (2/(n:ℝ))^2) ≤ 20/(n:ℝ) := by
  have nr : (0:ℝ) < n := by exact_mod_cast hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  field_simp
  nlinarith

theorem main : H1 → H2 → OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1.H2 := by
  intro hstrip h m
  let n := 40*(m+1)
  have hn : 0<n := by dsimp [n]; omega
  let δ : ℝ := 1/(n:ℝ)
  have hd : 0 < δ := by dsimp [δ]; positivity
  let low : Set ℂ := {x | |x.re| ≤ 2 ∧ |x.im| ≤ δ}
  obtain ⟨centers, hc⟩ := hstrip n hn
  have row : (∃ (N : ℕ) (z : Fin N → ℂ) (r : Fin N → ℝ), (∀ i, 0 ≤ r i) ∧ (low ⊆ ⋃ i, closedBall (z i) (r i)) ∧ (∑ i, (r i)^2) ≤ (20/(n:ℝ))) := by
    exact ⟨4*n+1,centers,fun _ => 2/(n:ℝ),fun _ => by positivity,
      hc, cost hn⟩
  have both := join row (h δ hd (2*m+1))
  have total : 20/(n:ℝ) + 1/(((2*m+1:ℕ):ℝ)+1) = 1/((m:ℝ)+1) := by
    dsimp [n]; push_cast; field_simp; ring
  rw [total] at both
  apply mono both
  intro x hx
  by_cases hnear : x.im ≤ δ
  · exact Or.inl ⟨boundary_bound hx.1, by rw [abs_of_nonneg hx.2]; exact hnear⟩
  · exact Or.inr ⟨hx.1,(not_le.mp hnear).le⟩

end OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1
