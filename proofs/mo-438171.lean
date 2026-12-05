import OMAStatements.S_mo_438171
import Mathlib
open OMA.S_mo_438171
private def remV {n : ℕ} (p : ℕ) (m : M n) : M n := fun i => m i % (p : ℤ)
private def quoV {n : ℕ} (p : ℕ) (m : M n) : M n := fun i => m i / (p : ℤ)
theorem OMA.solution : type_of% @OMA.S_mo_438171.main := by
  classical
  intro n p hn hp k _ _ _ fan
  constructor
  · rintro ⟨t,ht,h0,hreg,hs⟩ m
    have hex : ∃ b, t m b ≠ 0 := by
      by_contra! h
      have hz : t m = 0 := Finsupp.ext h
      simpa [hz] using hs m
    obtain ⟨b,hb⟩ := hex
    exact ⟨b,fun a C hC hm => hreg C hC _ hm _ (by rwa [ht])⟩
  · intro h
    choose f hf using h
    let g : M n → M n := fun m => (if remV p m = 0 then 0 else f (remV p m)) + quoV p m
    have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hr (m a : M n) : remV p (m + p • a) = remV p m := by
      ext i
      simp [remV, Pi.add_apply, nsmul_eq_mul, mul_comm (p : ℤ)]
    have hq (m a : M n) : quoV p (m + p • a) = quoV p m + a := by
      ext i
      have ha : (p • a) i = (p : ℤ) * a i := by simp [Pi.smul_apply, nsmul_eq_mul]
      simp only [quoV, Pi.add_apply]
      rw [ha]
      exact Int.add_mul_ediv_left _ _ hpz
    have hg (m a : M n) : g (m + p • a) = g m + a := by
      simp only [g]
      rw [hr, hq]
      ac_rfl
    refine ⟨fun m => Finsupp.single (g m) 1, ?_, ?_, ?_, ?_⟩
    · intro m a b
      simp only [Finsupp.single_apply]
      rw [hg]
      simp [add_left_inj]
    · have h1 : remV p (0 : M n) = 0 := by ext; simp [remV]
      have h2 : quoV p (0 : M n) = 0 := by ext; simp [quoV]
      simp [g,h1,h2]
    · intro C hC m hm b hb
      have he : g m = b := by by_contra hh; simp [Finsupp.single_apply, hh] at hb
      subst b
      have hd : remV p m + p • quoV p m = m := by
        ext i
        change m i % (p : ℤ) + (p : ℤ) * (m i / (p : ℤ)) = m i
        exact Int.emod_add_mul_ediv _ _
      by_cases hz : remV p m = 0
      · simp only [g,hz,if_pos,zero_add]
        rw [hz,zero_add] at hd
        intro v hv
        have hh := hm v hv
        rw [←hd,map_nsmul,nsmul_eq_mul] at hh
        exact nonneg_of_mul_nonneg_right hh (by exact_mod_cast hp.pos : (0 : ℤ) < p)
      · simpa [g,hz] using hf (remV p m) (quoV p m) C hC (hd.symm ▸ hm)
    · intro m
      exact Finsupp.sum_single_index (by simp)
