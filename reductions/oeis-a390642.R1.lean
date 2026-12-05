import OMAStatements.S_oeis_a390642

/-! The greedy rule makes the cumulative unordered pair count meet the identity
at every chosen term. The order-of-growth problem separates into relative
gaps and an ordinary Tauberian theorem for square roots of convolution measures. -/

namespace OMA.R_oeis_a390642_R1

open OMA.S_oeis_a390642 Filter
open scoped Topology

/-- Exact contact at all support points and strict increase, derived from the registered list recursion. -/
theorem greedy_invariants : StrictMono a ∧ ∀ m : ℕ,
    ((Finset.range m ×ˢ Finset.range m).filter (fun ij : ℕ × ℕ => ij.1 ≤ ij.2 ∧ a (ij.1+1) + a (ij.2+1) ≤ a (m+1))).card + (m+1) = a (m+1) := by
  let pairs (u : ℕ → ℕ) (m x : ℕ) : ℕ :=
    ((Finset.range m ×ˢ Finset.range m).filter
      (fun ij : ℕ × ℕ => ij.1 ≤ ij.2 ∧ u ij.1 + u ij.2 ≤ x)).card
  let term (m : ℕ) : ℕ := a (m+1)
  have len (m : ℕ) : (L m).length = m := by
    induction m with
    | zero => rfl
    | succ m ih => simp [L, ih]

  have prefix_get {i m : ℕ} (h : i < m) : (L m).getD i 0 = a (i+1) := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm : i < m
      · rw [L, List.getD_append _ _ _ _ (by simpa [len] using hm), ih hm]
      · obtain rfl : i=m := by omega
        simp [a]



  have next (m : ℕ) :
      term m = sInf {x : ℕ | pairs term m x + (m+1) ≤ x} := by
    change (L (m+1)).getD ((m+1)-1) 0 = _
    rw [Nat.add_sub_cancel, L, List.getD_append_right _ _ _ _ (show (L m).length ≤ m by rw [len]), len, Nat.sub_self, List.getD_cons_zero]
    apply congrArg sInf
    ext x
    simp only [Set.mem_setOf_eq, pairs, term]
    suffices hh : ((Finset.range m ×ˢ Finset.range m).filter
          (fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ (L m).getD p.1 0 + (L m).getD p.2 0 ≤ x)) =
        ((Finset.range m ×ˢ Finset.range m).filter
          (fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ a (p.1+1) + a (p.2+1) ≤ x)) by
      exact Iff.of_eq (congrArg (fun s : Finset (ℕ × ℕ) => s.card + (m+1) ≤ x) hh)
    apply Finset.filter_congr
    intro p hp
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hp
    rw [prefix_get (Finset.mem_range.mp h₁), prefix_get (Finset.mem_range.mp h₂)]

  have pair_bound (u : ℕ → ℕ) (m x : ℕ) : pairs u m x ≤ m*m := by
    simpa [pairs] using (Finset.card_filter_le (s:=Finset.range m ×ˢ Finset.range m)
      (fun ij : ℕ × ℕ => ij.1 ≤ ij.2 ∧ u ij.1 + u ij.2 ≤ x))

  have pair_mono {u : ℕ → ℕ} {m m' x x' : ℕ} (hm : m ≤ m') (hx : x ≤ x') :
      pairs u m x ≤ pairs u m' x' := by
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hp,hz₁,hz₂⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.range_mono hm (Finset.mem_product.mp hp).1,
      Finset.range_mono hm (Finset.mem_product.mp hp).2⟩,hz₁,hz₂.trans hx⟩

  have contact (m : ℕ) : pairs term m (term m) + (m+1) = term m := by
    have he : ({x : ℕ | pairs term m x + (m+1) ≤ x}).Nonempty :=
      ⟨m*m+(m+1),Nat.add_le_add_right (pair_bound term m _) _⟩
    have hs : pairs term m (term m) + (m+1) ≤ term m := by
      simpa only [Set.mem_setOf_eq, ← next m] using Nat.sInf_mem he
    apply Nat.le_antisymm hs
    by_contra! h
    have hm := pair_mono (u:=term) (m:=m) (m':=m) (x:=term m-1) (x':=term m)
      le_rfl (Nat.sub_le _ _)
    have good : term m-1 ∈ {x : ℕ | pairs term m x+(m+1)≤x} := by
      simp only [Set.mem_setOf_eq]
      omega
    have bad := Nat.sInf_le good
    rw [← next m] at bad
    omega

  have term_strict : StrictMono term := by
    apply strictMono_nat_of_lt_succ
    intro m
    by_contra! h
    have h₁ := contact (m+1)
    have h₂ := pair_mono (u:=term) (m:=m) (m':=m+1) (x:=term (m+1)) (x':=term (m+1))
      (by omega) le_rfl
    have good : term (m+1) ∈ {x : ℕ | pairs term m x + (m+1) ≤ x} := by
      simp only [Set.mem_setOf_eq]
      omega
    have e := Nat.sInf_le good
    rw [← next m] at e
    have eq := Nat.le_antisymm h e
    rw [eq] at h₁ h₂
    have h₃ := contact m
    omega

  have all_strict : StrictMono a := by
    apply strictMono_nat_of_lt_succ
    intro n
    cases n with
    | zero =>
      have h := contact 0
      change 0 < term 0
      omega
    | succ m => exact term_strict (Nat.lt_succ_self m)
  exact ⟨all_strict,contact⟩

/-- Relative gaps between consecutive selected integers vanish. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ => (a (n+2) : ℝ) / (a (n+1) : ℝ)) atTop (𝓝 1)

/-- The discrete square-root Tauberian implication for a strictly increasing sequence
starting at zero, when its cumulative unordered pair count is asymptotically the
identity along its positive support and successive support ratios tend to one. -/
def H2 : Prop :=
  let pairs (u : ℕ → ℕ) (m x : ℕ) : ℕ :=
    ((Finset.range m ×ˢ Finset.range m).filter
      (fun ij : ℕ × ℕ => ij.1 ≤ ij.2 ∧ u ij.1 + u ij.2 ≤ x)).card
  ∀ u : ℕ → ℕ, u 0 = 0 → StrictMono u →
  Tendsto (fun n : ℕ => (u (n+2) : ℝ) / (u (n+1) : ℝ)) atTop (𝓝 1) →
  Tendsto (fun n : ℕ => ((pairs (fun j => u (j+1)) n (u (n+1)) + (n+1) : ℕ) : ℝ) /
    (u (n+1) : ℝ)) atTop (𝓝 1) →
  Asymptotics.IsEquivalent atTop (fun n : ℕ => (u n : ℝ))
    (fun n : ℕ => Real.pi / 8 * (n : ℝ)^2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a390642.main := by
  intro h₁ h₂
  obtain ⟨all_strict,hc⟩ := greedy_invariants
  let pairs (u : ℕ → ℕ) (m x : ℕ) : ℕ :=
    ((Finset.range m ×ˢ Finset.range m).filter
      (fun ij : ℕ × ℕ => ij.1 ≤ ij.2 ∧ u ij.1 + u ij.2 ≤ x)).card
  let term (m : ℕ) : ℕ := a (m+1)
  have contact (m : ℕ) : pairs term m (term m) + (m+1) = term m := hc m
  apply h₂ a rfl all_strict h₁
  have e (n : ℕ) : ((pairs (fun j => a (j+1)) n (a (n+1)) + (n+1) : ℕ) : ℝ) /
      (a (n+1) : ℝ) = 1 := by
    change ((pairs term n (term n) + (n+1) : ℕ) : ℝ) / (term n : ℝ) = 1
    rw [contact, div_self]
    have h := contact n
    exact_mod_cast (show term n ≠ 0 by omega)
  change Tendsto (fun n : ℕ => ((pairs (fun j => a (j+1)) n (a (n+1)) + (n+1) : ℕ) : ℝ) / (a (n+1) : ℝ)) atTop (𝓝 1)
  simpa only [e] using (tendsto_const_nhds (x:= (1:ℝ)) (f:=atTop (α:=ℕ)))

end OMA.R_oeis_a390642_R1
