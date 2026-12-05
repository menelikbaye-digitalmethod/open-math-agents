import OMAStatements.S_mo_137686
import Mathlib
open Filter Topology OMA.S_mo_137686

theorem OMA.solution : type_of% @OMA.S_mo_137686.main := by
  intro K A B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d e hde hcomplete x y _ _ hx hy
  let u : ℕ → A := fun n => ∑ k ∈ Finset.range n, y k (k+1)
  let z : ℕ → B := fun n => x n - d (u n)
  have hp : Tendsto (fun n : ℕ => (n, n+1)) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_id.prodMk (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id)
  have hz : Tendsto (fun n => z (n+1) - z n) atTop (𝓝 0) := by
    apply (hy.comp hp).congr
    intro n
    simp [z, u, Finset.sum_range_succ] <;> abel
  obtain ⟨b, hb⟩ := hcomplete z hz
  have hez : Tendsto (fun n => e (z n)) atTop (𝓝 (e b)) := (e.continuous.tendsto b).comp hb
  have heb : e b = 0 := tendsto_nhds_unique hez (by simpa [z, hde] using hx)
  refine ⟨b, heb, ⟨u, hb⟩, ?_, ?_⟩
  · intro a
    refine ⟨fun n => u n - a, ?_⟩
    apply (hb.add (tendsto_const_nhds (x := d a))).congr
    intro n
    simp [z] <;> abel
  · intro hclosed c hc
    obtain ⟨v, hv⟩ := hc
    apply hclosed.mem_of_tendsto (hv.sub hb)
    apply Eventually.of_forall
    intro n
    refine ⟨u n - v n, ?_⟩
    simp [z] <;> abel
