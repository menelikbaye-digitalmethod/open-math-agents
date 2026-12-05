import OMAStatements.S_mo_227463

open OMA.S_mo_227463

namespace OMA.MaskProof

lemma isolated {N M T : ℕ} {B : Fin T → Fin M → Bool} {X : Fin N → Fin T → ℝ}
    (hg : generalPosition X) (hs : separates B N) : fullRank (stack B X) := by
  classical
  intro c hc t
  by_contra ht
  let S := Finset.univ.filter (fun s => c s ≠ 0)
  have hS (s : Fin T) : s ∈ S ↔ c s ≠ 0 := by simp [S]
  obtain ⟨v, U, hU, ⟨s, hsS, hv⟩, hz⟩ := hs S ⟨t, (hS t).2 ht⟩
  let d := fun k => c k * maskValue B v k
  have ds (k) (hk : k ∉ U) : d k = 0 := by
    by_cases hm : k ∈ S
    · simp [d, hz k hm hk]
    · have : c k = 0 := by simpa [hS] using hm
      simp [d, this]
  have hd : kernelVector X d := by
    intro i
    calc
      ∑ k, X i k * d k =
          ∑ k, ∑ j, v j * (stack B X (j, i) k * c k) := by
            apply Finset.sum_congr rfl
            intro k _
            simp only [d, maskValue, ← mul_assoc, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            cases hb : B k j <;> simp [stack, hb]
            ring
      _ = ∑ j, v j * ∑ k, stack B X (j, i) k * c k := by
            rw [Finset.sum_comm]
            simp only [Finset.mul_sum]
      _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hc (j, i), mul_zero]
  exact (mul_ne_zero ((hS s).1 hsS) hv) (hg U hU d ds hd s)

def sample (z : ℝ) : Fin 6 → ℝ := ![0, 1, 2, 3, 4, z]

def rows (w : Fin 6 → ℝ) (i : Fin 2) (k : Fin 6) : ℝ :=
  if i = 0 then 1 else w k

lemma position {w : Fin 6 → ℝ} (hw : Function.Injective w) : generalPosition (rows w) := by
  classical
  intro U hU c hz hc
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hU
  have eqn (i : Fin 2) : rows w i a * c a + rows w i b * c b = 0 := by
    have h := hc i
    rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin 6)))
      (fun k _ hk => by simp [hz k hk])] at h
    simpa [hab] using h
  have h₀ := eqn 0
  have h₁ := eqn 1
  norm_num [rows] at h₀ h₁
  have hprod : (w a - w b) * c a = 0 := by
    linear_combination h₁ - w b * h₀
  have ha := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (fun h => hab (hw h)))
  have hb : c b = 0 := by linarith
  intro k
  by_cases ka : k = a
  · simpa [ka] using ha
  by_cases kb : k = b
  · simpa [kb] using hb
  exact hz k (by simp [ka, kb])

def mask : Fin 6 → Fin 4 → Bool :=
  ![![true, false, false, false], ![false, true, false, false],
    ![false, false, true, false], ![true, true, false, false],
    ![true, false, true, false], ![false, true, true, false]]

lemma good : fullRank (stack mask (rows (sample 5))) := by
  intro c hc t
  have h₀ := hc (0, 0)
  have h₁ := hc (0, 1)
  have h₂ := hc (1, 0)
  have h₃ := hc (1, 1)
  have h₄ := hc (2, 0)
  have h₅ := hc (2, 1)
  norm_num [stack, mask, rows, sample, Fin.sum_univ_succ] at h₀ h₁ h₂ h₃ h₄ h₅
  simp (disch := decide) at h₄ h₅
  fin_cases t <;> linarith! only [h₀, h₁, h₂, h₃, h₄, h₅]

lemma bad : ¬ fullRank (stack mask (rows (sample (11/7)))) := by
  intro hf
  let c : Fin 6 → ℝ := ![1, -10, -17, -4, 3, 14]
  have hc : kernelVector (stack mask (rows (sample (11/7)))) c := by
    rintro ⟨j,i⟩
    fin_cases j <;> fin_cases i <;>
      norm_num [stack, mask, rows, sample, c, Fin.sum_univ_succ]
  have h := hf c hc 0
  norm_num [c] at h

lemma distinctSamples (z : ℝ) (hz : z = 5 ∨ z = 11/7) : Function.Injective (sample z) := by
  intro a b h
  rcases hz with rfl | rfl <;> fin_cases a <;> fin_cases b <;> norm_num [sample] at *

end OMA.MaskProof

theorem OMA.solution : type_of% @OMA.S_mo_227463.main := by
  constructor
  · intro N M T B X _ _ hg hs
    exact MaskProof.isolated hg hs
  · exact ⟨2, 4, 6, MaskProof.mask, _, _, by decide, by decide,
      MaskProof.position (MaskProof.distinctSamples 5 (Or.inl rfl)),
      MaskProof.position (MaskProof.distinctSamples (11/7) (Or.inr rfl)),
      MaskProof.good, MaskProof.bad⟩
