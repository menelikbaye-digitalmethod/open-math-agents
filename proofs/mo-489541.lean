import OMAStatements.S_mo_489541
import Mathlib
open OMA.S_mo_489541
theorem OMA.solution : type_of% @OMA.S_mo_489541.main := by
  constructor
  · let B : P → P → P := fun x y => (0,det x y)
    refine ⟨B, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y z; ext <;> simp [B,det] <;> ring
    · intro a x y; ext <;> simp [B,det] <;> ring
    · intro x; ext <;> simp [B,det,mul_comm]
    · intro x y; ext <;> simp [B,det] <;> ring
    · intro x y z; ext <;> simp [B,det] <;> ring
    · rintro U s t ⟨hs,es⟩ ⟨ht,et⟩
      constructor
      · exact continuousOn_const.prodMk ((hs.fst.mul ht.snd).sub (hs.snd.mul ht.fst))
      · intro h k; change B (s 1) (t 1) = twist (B (s 0) (t 0)); rw [es h k, et h k]; ext <;> simp [twist,B,det] <;> ring
    · refine ⟨fun _ => (1,0), fun r => (0,1-2*r), ⟨continuousOn_const, by simp [twist]⟩, ⟨?_, by norm_num [twist]⟩, ?_⟩
      · fun_prop
      · norm_num [B,det,Prod.ext_iff]
  · rintro ⟨s,t,⟨hs,es⟩,⟨ht,et⟩,hn⟩
    let f := fun r => det (s r) (t r)
    have hc : ContinuousOn f I := (hs.fst.mul ht.snd).sub (hs.snd.mul ht.fst)
    have h0 : (0:ℝ) ∈ I := by norm_num [I]
    have h1 : (1:ℝ) ∈ I := by norm_num [I]
    have he : f 1 = -f 0 := by dsimp [f]; rw [es h0 h1,et h0 h1]; simp [det,twist]; ring
    have hz : (0:ℝ) ∈ f '' I := by
      by_cases h : f 0 ≤ 0
      · exact intermediate_value_Icc (by norm_num) hc ⟨h,by linarith⟩
      · exact intermediate_value_Icc' (by norm_num) hc ⟨by linarith,by linarith⟩
    obtain ⟨r,hr,eq⟩ := hz
    exact hn r hr eq
