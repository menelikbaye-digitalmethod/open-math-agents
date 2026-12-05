import OMAReductions.R_Erdos39_erdos_39_R1
import Mathlib

open Filter Topology

theorem OMA.solution : OMA.R_Erdos39_erdos_39_R1.H2 := by
  classical
  intro f hf h
  choose B hs hc using h
  obtain ⟨g, φ, hφ, ht⟩ := CompactSpace.tendsto_subseq (fun k i : ℕ => decide (i ∈ B k))
  let A : Set ℕ := {i | g i = true}
  have E (i : ℕ) : ∀ᶠ k in atTop, i ∈ B (φ k) ↔ i ∈ A := by
    have e := (tendsto_pi_nhds.mp ht i).eventually (show ∀ᶠ b in nhds (g i), b = g i from by simp)
    filter_upwards [e] with k hk
    simpa [A, Function.comp_def] using Iff.of_eq (congrArg (· = true) hk)
  have C (n : ℕ) : f n ≤ (Set.Icc 1 n ∩ A).ncard := by
    obtain ⟨k, hk, hag⟩ := ((hφ.tendsto_atTop.eventually_ge_atTop n).and
      ((Set.finite_Icc 1 n).eventually_all.mpr (fun i _ => E i))).exists
    convert hc (φ k) n hk using 2
    ext i
    exact and_congr_right fun hi => (hag i hi).symm
  refine ⟨A, ?_, ?_, C⟩
  · intro hfin
    obtain ⟨n, hn⟩ := hf (A.ncard + 1)
    exact (Nat.not_succ_le_self _) (hn.trans ((C n).trans (Set.ncard_le_ncard Set.inter_subset_right hfin)))
  · intro a ha b hb c hc' d hd eq
    obtain ⟨k, ea, eb, ec, ed⟩ := ((E a).and ((E b).and ((E c).and (E d)))).exists
    exact hs _ a (ea.mpr ha) b (eb.mpr hb) c (ec.mpr hc') d (ed.mpr hd) eq
