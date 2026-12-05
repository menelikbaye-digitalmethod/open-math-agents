import OMAReductions.R_mo_268719_R1
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic

/-!
Two different embeddings are separated by some z. The two coordinates of
the elements r+s*z, with r,s rational, are a dense subset of the p-adic
plane: the corresponding two-by-two linear map over Q_p is invertible.
Adding a high power of p then tends to zero at p and to infinity at each
real embedding. This proves the approximation input without invoking a
general weak approximation theorem.
-/

open Filter Topology
open scoped Padic

private theorem pair_dense {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    (σ τ : K →ₐ[ℚ] ℚ_[p]) (hne : σ ≠ τ) :
    DenseRange (fun x : K => (σ x, τ x)) := by
  classical
  obtain ⟨z,hz⟩ : ∃ z : K, σ z ≠ τ z := by
    by_contra! h
    exact hne (AlgHom.ext h)
  let f (w : ℚ_[p] × ℚ_[p]) : ℚ_[p] × ℚ_[p] :=
    (w.1 + w.2*σ z, w.1 + w.2*τ z)
  have hden : τ z-σ z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hf : Function.Surjective f := by
    rintro ⟨u,v⟩
    let s := (v-u)/(τ z-σ z)
    refine ⟨(u-s*σ z,s),?_⟩
    apply Prod.ext
    · dsimp [f]; ring
    · dsimp [f,s]; field_simp; ring
  let g : ℚ × ℚ → ℚ_[p] × ℚ_[p] := Prod.map ((↑) : ℚ → ℚ_[p]) ((↑) : ℚ → ℚ_[p])
  have hg : DenseRange g := (Padic.denseRange_ratCast p).prodMap (Padic.denseRange_ratCast p)
  have hh : DenseRange (f ∘ g) := hf.denseRange.comp hg (by dsimp [f]; fun_prop)
  refine Dense.mono ?_ hh
  rintro _ ⟨⟨r,s⟩,rfl⟩
  refine ⟨(r:K)+(s:K)*z,?_⟩
  simp [f,g]

theorem OMA.solution : OMA.R_mo_268719_R1.H2 := by
  intro p hp K _ _ σ τ hne a U hopen hnon
  obtain ⟨b,hb⟩ := (pair_dense σ τ hne).exists_mem_open hopen hnon
  have hpReal : Tendsto (fun n : ℕ => (p:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp.out.one_lt)
  have hp₀ : Tendsto (fun n : ℕ => (p:ℚ_[p])^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
  have hσ : Tendsto (fun n : ℕ => σ (b+(p:K)^n)) atTop (𝓝 (σ b)) := by
    simpa only [map_add,map_pow,map_natCast,add_zero] using
      (tendsto_const_nhds (x := σ b)).add hp₀
  have hτ : Tendsto (fun n : ℕ => τ (b+(p:K)^n)) atTop (𝓝 (τ b)) := by
    simpa only [map_add,map_pow,map_natCast,add_zero] using
      (tendsto_const_nhds (x := τ b)).add hp₀
  have hfin : ∀ᶠ n : ℕ in atTop, (σ (b+(p:K)^n),τ (b+(p:K)^n)) ∈ U :=
    (hσ.prodMk_nhds hτ) (hopen.mem_nhds hb)
  have hinf : ∀ᶠ n : ℕ in atTop, ∀ e : K →+* ℝ, e a < (e (b+(p:K)^n))^2 := by
    apply eventually_all.mpr
    intro e
    have ht := tendsto_atTop_add_const_left atTop (e b) hpReal
    filter_upwards [ht.eventually_gt_atTop (|e a|+1)] with n hn
    simp only [map_add,map_pow,map_natCast]
    have hlarge : 1 < e b+(p:ℝ)^n := by
      have := abs_nonneg (e a)
      linarith
    have hsq : e b+(p:ℝ)^n ≤ (e b+(p:ℝ)^n)^2 := by nlinarith
    exact (le_abs_self (e a)).trans_lt (lt_of_lt_of_le (by linarith) hsq)
  obtain ⟨n,hU,hpos⟩ := (hfin.and hinf).exists
  exact ⟨b+(p:K)^n,hU,hpos⟩
