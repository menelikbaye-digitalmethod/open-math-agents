import OMAStatements.S_mse_1795112
import Mathlib

open Filter
open scoped BigOperators Topology
open OMA.S_mse_1795112

private theorem endpoint_le {a : ℕ → ℝ} {r : ℝ}
    (hm : Monotone a) (hl : Tendsto a atTop (𝓝 r)) (i : ℕ) : a i ≤ r :=
  ge_of_tendsto hl ((eventually_ge_atTop i).mono fun _ hij => hm hij)

theorem OMA.solution : type_of% @OMA.S_mse_1795112.main := by
  intro f l r I B _ hB
  have absolutely (a t : ℕ → ℝ) (hp : countablePartition l r a t) :
      Summable (fun i => |contribution f a t i|) := by
    rcases hp with ⟨h0, hm, hl, ht⟩
    have widths (i : ℕ) : 0 ≤ a (i + 1) - a i := sub_nonneg.mpr (hm (Nat.le_succ i))
    have hw : HasSum (fun i => a (i + 1) - a i) (r - a 0) :=
      (hasSum_iff_tendsto_nat_of_nonneg widths _).2 (by
        simpa only [Finset.sum_range_sub a] using hl.sub tendsto_const_nhds)
    refine (hw.summable.mul_left B).of_nonneg_of_le (fun _ => abs_nonneg _) fun i => ?_
    have htmem : t i ∈ Set.Icc l r :=
      ⟨(h0 ▸ hm (Nat.zero_le i)).trans (ht i).1, (ht i).2.trans (endpoint_le hm hl _)⟩
    rw [contribution, abs_mul, abs_of_nonneg (widths i)]
    exact mul_le_mul_of_nonneg_right (hB _ htmem) (widths i)
  refine ⟨absolutely, ?_, ?_⟩
  · intro hf ε hε
    obtain ⟨δ, hδ, hfinite⟩ := hf ε hε
    refine ⟨δ, hδ, fun a t hp hmesh => ?_⟩
    obtain ⟨h0, hm, hl, ht⟩ := hp
    have htail : Tendsto (fun n => r - a n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => r) atTop (𝓝 r)).sub hl
    have hrest : Tendsto (fun n => f (a n) * (r - a n)) atTop (𝓝 0) := by
      apply squeeze_zero_norm (a := fun n => B * (r - a n))
      · intro n
        have hmem : a n ∈ Set.Icc l r := ⟨h0 ▸ hm (Nat.zero_le n), endpoint_le hm hl _⟩
        have hnon : 0 ≤ r - a n := sub_nonneg.mpr hmem.2
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnon]
        exact mul_le_mul_of_nonneg_right (hB _ hmem) hnon
      · simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => B) atTop (𝓝 B)).mul htail
    have hs : Summable (contribution f a t) :=
      (absolutely a t ⟨h0, hm, hl, ht⟩).of_norm_bounded (fun _ => by rw [Real.norm_eq_abs])
    have hlimit : Tendsto (fun N : ℕ =>
        |(∑ i ∈ Finset.range N, contribution f a t i) + f (a N) * (r - a N) - I|)
        atTop (𝓝 |(∑' i, contribution f a t i) - I|) := by
      simpa only [add_zero] using ((hs.hasSum.tendsto_sum_nat.add hrest).sub tendsto_const_nhds).abs
    refine le_of_tendsto hlimit ?_
    filter_upwards [htail.eventually_lt_const hδ] with N hN
    let b (i : ℕ) := if i ≤ N then a i else r
    let u (i : ℕ) := if i < N then t i else a N
    have bN : b (N + 1) = r := if_neg (by omega)
    have hlocal (i : ℕ) (hi : i < N + 1) :
        u i ∈ Set.Icc (b i) (b (i + 1)) ∧ b (i + 1) - b i < δ := by
      by_cases h : i < N
      · simpa [b, u, h, h.le, show i + 1 ≤ N by omega] using And.intro (ht i) (hmesh i)
      · have he : i = N := by omega
        subst i
        simpa [bN, b, u] using And.intro (endpoint_le hm hl N) hN
    have hh := hfinite (N + 1) b u (by simpa [b] using h0) bN hlocal
    have hsum : (∑ i ∈ Finset.range N, contribution f b u i) =
        ∑ i ∈ Finset.range N, contribution f a t i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have h := Finset.mem_range.mp hi
      simp [contribution, b, u, h, h.le, show i + 1 ≤ N by omega]
    have hlast : contribution f b u N = f (a N) * (r - a N) := by
      simp [contribution, bN, b, u]
    rwa [Finset.sum_range_succ, hsum, hlast] at hh
  · intro hc ε hε
    obtain ⟨δ, hδ, hcountable⟩ := hc ε hε
    refine ⟨δ, hδ, fun N a t h0 hN hlocal => ?_⟩
    let b (i : ℕ) := a (min i N)
    let u (i : ℕ) := if i < N then t i else r
    have tail (i : ℕ) (hi : N ≤ i) : b i = r := by simp [b, min_eq_right hi, hN]
    have before (i : ℕ) (hi : i ≤ N) : b i = a i := by simp [b, min_eq_left hi]
    have hbounded (i : ℕ) :
        u i ∈ Set.Icc (b i) (b (i + 1)) ∧ b (i + 1) - b i < δ := by
      by_cases hi : i < N
      · simpa [u, hi, before i hi.le, before (i + 1) (by omega)] using hlocal i hi
      · have hle : N ≤ i := by omega
        simpa [u, hi, tail i hle, tail (i + 1) (by omega)] using hδ
    have hbmono : Monotone b :=
      monotone_nat_of_le_succ fun i => (hbounded i).1.1.trans (hbounded i).1.2
    have hblim : Tendsto b atTop (𝓝 r) :=
      tendsto_nhds_of_eventually_eq ((eventually_ge_atTop N).mono fun i hi => tail i hi)
    have hpart : countablePartition l r b u :=
      ⟨(before 0 (Nat.zero_le N)).trans h0, hbmono, hblim, fun i => (hbounded i).1⟩
    have hsum : (∑' i, contribution f b u i) =
        ∑ i ∈ Finset.range N, contribution f a t i := by
      calc
        _ = ∑ i ∈ Finset.range N, contribution f b u i := by
          apply tsum_eq_sum
          intro i hi
          have hle : N ≤ i := by simpa using hi
          simp [contribution, tail i hle, tail (i + 1) (by omega)]
        _ = _ := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have h := Finset.mem_range.mp hi
          simp [contribution, u, h, before i h.le, before (i + 1) (by omega)]
    simpa only [hsum] using hcountable b u hpart (fun i => (hbounded i).2)
