import OMAStatements.S_mo_372073
import Mathlib
open OMA.S_mo_372073

theorem OMA.solution : type_of% @OMA.S_mo_372073.main := by
  intro n hn a t
  have hn0 : n ≠ 0 := by omega
  have hnpos : 0 < n := Nat.zero_lt_of_ne_zero hn0
  have hd : n - 1 ≠ 0 := by omega
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  constructor
  · rintro ⟨z,w,s,hw,rfl,rfl,u,v,h,huv,he,hz,hs⟩
    rw [hz] at he
    simp [D,hc,hd] at hz he hs
    rcases huv with hu | hv | hh
    · simpa [hz.resolve_right hu, hn0]
    · right; left; rw [← hw, he.resolve_right hv, zero_pow hn0]
    · right; right; rw [hs.resolve_right hh, zero_pow hn0]
  · intro h
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq a hnpos
    obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (1+a) hnpos
    obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq t hnpos
    refine ⟨z,w,s,by simpa [hz] using hw,hz,hs,?_⟩
    rcases h with ha | ha | ht
    · have h0 : z = 0 := by
        simpa [ha, hn0] using hz
      exact ⟨1,0,0,by simp,by simp [D,h0,hd],by simp [D,h0,hd],by simp [D]⟩
    · have h0 : w = 0 := by
        simpa [ha, hn0] using hw
      exact ⟨0,1,0,by simp,by simp [D,h0,hd],by simp [D],by simp [D]⟩
    · have h0 : s = 0 := by
        simpa [ht, hn0] using hs
      exact ⟨0,0,1,by simp,by simp [D],by simp [D],by simp [D,h0,hd]⟩
