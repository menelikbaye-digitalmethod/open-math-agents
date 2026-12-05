import OMAStatements.S_mo_446377
import Mathlib
open OMA.S_mo_446377
private noncomputable def avg {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : X → E) (a : Law X) : E := ∑ i, a.w i • f (a.x i)

theorem OMA.solution : type_of% @OMA.S_mo_446377.main := by
  intro X E G _ _ _ _ _ _ f K L hK hL hf hg hc hi ht
  classical
  have inj : Function.Injective f := by
    intro x y h
    have hh := hg x y
    rw [h, dist_self, mul_zero] at hh
    exact dist_eq_zero.mp (le_antisymm hh dist_nonneg)
  have mem (a : Law X) : avg f a ∈ Set.range f := by
    apply hc.sum_mem
    · exact fun i _ => a.pos i
    · exact a.mass
    · exact fun i _ => ⟨_, rfl⟩
  choose B hB using mem
  refine ⟨B, ?_, ?_, ?_⟩
  · intro x
    apply inj
    rw [hB]
    change (∑ _i : Fin 1, (1 : ℝ) • f x) = f x
    simp
  · intro a b c hp hr hs
    have row : avg f a = ∑ i, ∑ j, c i j • f (a.x i) := by
      unfold avg
      simp_rw [← Finset.sum_smul, hr]
    have col : avg f b = ∑ i, ∑ j, c i j • f (b.x j) := by
      rw [Finset.sum_comm]
      unfold avg
      simp_rw [← Finset.sum_smul, hs]
    have bound : dist (avg f a) (avg f b) ≤ ∑ i, ∑ j, c i j * dist (f (a.x i)) (f (b.x j)) := by
      rw [row, col, dist_eq_norm, ← Finset.sum_sub_distrib]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_sub_distrib]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp i j), dist_eq_norm]
    calc
      _ ≤ L * dist (f (B a)) (f (B b)) := hg _ _
      _ ≤ L * (∑ i, ∑ j, c i j * dist (f (a.x i)) (f (b.x j))) := by rw [hB,hB]; gcongr
      _ ≤ L * (∑ i, ∑ j, c i j * (K * dist (a.x i) (b.x j))) := by gcongr <;> first | apply hp | apply hf
      _ = _ := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  · intro m a
    apply inj
    rw [hB, hB]
    change (∑ t : m.I × a.I, (m.w t.1 * a.w t.2) • f (m.x t.1 • a.x t.2)) = ∑ t : m.I × Fin 1, (m.w t.1 * 1) • f (m.x t.1 • B a)
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one, mul_one]
    apply Finset.sum_congr rfl
    intro j _
    obtain ⟨T,v,hT⟩ := ht (m.x j)
    simp_rw [hT, mul_smul]
    rw [← Finset.smul_sum, hB]
    simp [avg, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, a.mass]
