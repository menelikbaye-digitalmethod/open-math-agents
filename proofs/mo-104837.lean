import OMAStatements.S_mo_104837

-- Problem: mo-104837 (statement written in this run, statements/mo-104837.lean)
-- Credit: @julianibarz

open Filter Topology

namespace OMA.Mo104837

private def entry (k n : ℕ) : ℝ :=
  if n ≤ k then (n : ℝ) else 0

private theorem tendsto_atTop_of_no_frequent_value (a : ℕ → ℕ)
    (h : ∀ k, ¬ ∃ᶠ n in atTop, a n = k) : Tendsto a atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro k
  induction k with
  | zero => exact Eventually.of_forall (fun _ => Nat.zero_le _)
  | succ k ih =>
    filter_upwards [ih, not_frequently.mp (h k)] with n hn hne
    omega

private theorem iterated_eq_of_frequent_column (F : ℕ → ℕ → ℝ)
    {L R : ℕ → ℝ} {δ γ : ℝ}
    (hL : ∀ m, Tendsto (F m) atTop (𝓝 (L m))) (hδ : Tendsto L atTop (𝓝 δ))
    (hR : ∀ n, Tendsto (fun m => F m n) atTop (𝓝 (R n))) (hγ : Tendsto R atTop (𝓝 γ))
    {c : ℕ → ℝ} (hc : ∃ᶠ n in atTop, ∀ m, F m n = c m) : δ = γ := by
  have hLc : L = c := by
    funext m
    exact tendsto_nhds_unique_of_frequently_eq (hL m) tendsto_const_nhds
      (hc.mono (fun _ hn => hn m))
  have hRδ : ∃ᶠ n in atTop, R n = δ := by
    refine hc.mono (fun n hn => ?_)
    exact tendsto_nhds_unique_of_eventuallyEq (hR n) (hLc ▸ hδ) (Eventually.of_forall hn)
  exact (tendsto_nhds_unique_of_frequently_eq hγ tendsto_const_nhds hRδ).symm

private theorem entry_double_limit (k j : ℕ → ℕ) {L R : ℕ → ℝ} {δ γ : ℝ}
    (hL : ∀ m, Tendsto (fun n => entry (k m) (j n)) atTop (𝓝 (L m)))
    (hδ : Tendsto L atTop (𝓝 δ))
    (hR : ∀ n, Tendsto (fun m => entry (k m) (j n)) atTop (𝓝 (R n)))
    (hγ : Tendsto R atTop (𝓝 γ)) : δ = γ := by
  classical
  by_cases hj : ∃ a, ∃ᶠ n in atTop, j n = a
  · obtain ⟨a, ha⟩ := hj
    refine iterated_eq_of_frequent_column (fun m n => entry (k m) (j n))
      hL hδ hR hγ (c := fun m => entry (k m) a) ?_
    exact ha.mono (fun n hn m => by rw [hn])
  by_cases hk : ∃ a, ∃ᶠ m in atTop, k m = a
  · obtain ⟨a, ha⟩ := hk
    symm
    refine iterated_eq_of_frequent_column (fun n m => entry (k m) (j n))
      hR hγ hL hδ (c := fun n => entry a (j n)) ?_
    exact ha.mono (fun m hm n => by rw [hm])
  -- With no repeated index along a subsequence, both index sequences diverge.
  -- The column limits then diverge as well.
  have hkt : Tendsto k atTop atTop :=
    tendsto_atTop_of_no_frequent_value k (fun a ha => hk ⟨a, ha⟩)
  have hjt : Tendsto j atTop atTop :=
    tendsto_atTop_of_no_frequent_value j (fun a ha => hj ⟨a, ha⟩)
  have hRj : R = fun n => (j n : ℝ) := by
    funext n
    apply tendsto_nhds_unique_of_eventuallyEq (hR n) tendsto_const_nhds
    filter_upwards [tendsto_atTop.mp hkt (j n)] with m hm
    exact if_pos hm
  exact False.elim (not_tendsto_atTop_of_tendsto_nhds hγ
    (hRj ▸ ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hjt)))

private def truncation (k : ℕ) (x : OnePoint ℕ) : ℝ :=
  x.elim 0 (entry k)

private def unboundedLimit (x : OnePoint ℕ) : ℝ :=
  x.elim 0 (fun n => (n : ℝ))

private theorem continuous_truncation (k : ℕ) : Continuous (truncation k) := by
  apply (OnePoint.continuous_iff_from_nat _).2
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop k] with n hn
  simp [truncation, entry, not_le.mpr hn]

private theorem unboundedLimit_mem_closure :
    unboundedLimit ∈ closure (Set.range truncation) := by
  refine mem_closure_of_tendsto (f := truncation) (b := atTop) (tendsto_pi_nhds.2 ?_)
    (Eventually.of_forall (fun k => ⟨k, rfl⟩))
  rw [OnePoint.forall]
  refine ⟨tendsto_const_nhds, fun n => ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with k hk
  simp [truncation, unboundedLimit, entry, hk]

private theorem truncation_pointwise_bounded (x : OnePoint ℕ) :
    ∃ C : ℝ, ∀ f ∈ Set.range truncation, ‖f x‖ ≤ C := by
  refine OnePoint.rec ?_ ?_ x
  · refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    simp [truncation]
  · intro n
    refine ⟨(n : ℝ), ?_⟩
    rintro _ ⟨k, rfl⟩
    by_cases h : n ≤ k <;> simp [truncation, entry, h]

end OMA.Mo104837

open OMA.Mo104837

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_104837.main) := by
  intro h
  have bounded := h ℝ (OnePoint ℕ) (Set.range (OnePoint.some : ℕ → OnePoint ℕ))
    (Set.range truncation) OnePoint.denseRange_coe
    ⟨truncation 0, ⟨0, rfl⟩⟩
    (by rintro _ ⟨k, rfl⟩; exact continuous_truncation k)
    truncation_pointwise_bounded
  obtain ⟨C, hC⟩ := bounded (by
    intro f x hf hx L R δ γ hL hδ hR hγ
    have hf' (m : ℕ) : ∃ k, truncation k = f m := hf m
    have hx' (n : ℕ) : ∃ j : ℕ, OnePoint.some j = x n := hx n
    choose k hk using hf'
    choose j hj using hx'
    have he (m n : ℕ) : f m (x n) = entry (k m) (j n) := by
      rw [← hk m, ← hj n]
      rfl
    refine entry_double_limit k j ?_ hδ ?_ hγ
    · intro m
      simpa only [he] using hL m
    · intro n
      simpa only [he] using hR n)
    unboundedLimit unboundedLimit_mem_closure
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hle := hC (OnePoint.some n)
  exact (not_le_of_gt hn) (by simpa [unboundedLimit, Real.norm_eq_abs] using hle)
