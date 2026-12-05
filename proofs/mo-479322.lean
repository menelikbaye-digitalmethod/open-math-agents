import OMAStatements.S_mo_479322
import Mathlib
open OMA.S_mo_479322

theorem OMA.solution : type_of% @OMA.S_mo_479322.main := by
  classical
  intro A U _ _ _ _ pair t H E F ρ ht hH _ _ ⟨f, hs, hf⟩
  obtain ⟨s,r,y,hy⟩ := hs (t 0 0) 1
  let k := s.sup (fun p => p.2.2) + 1
  have hzero (p : Idx) (hp : p ∈ s) : pair (f p) (H^k) = 0 := by
    have hle := Finset.le_sup (f := fun q : Idx => q.2.2) hp
    have hn : p ≠ (0,0,k) := by
      intro he
      have h := congrArg (fun q : Idx => q.2.2) he
      change p.2.2 = k at h
      unfold k at h
      omega
    simpa [hn] using hf p 0 0 k
  have hpow (n : ℕ) : ρ (H^n) 0 0 = 1 := by
    rw [map_pow, hH]
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]; simpa using ih
  have he := congrArg (fun x => pair x (H^k)) hy
  simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, pow_one] at he
  rw [ht, hpow] at he
  have hz : (∑ p ∈ s, r p * pair (f p) (H^k)) = 0 := Finset.sum_eq_zero (fun p hp => by rw [hzero p hp, mul_zero])
  rw [hz, zero_add] at he
  have hh := congrArg (PowerSeries.constantCoeff (R := ℂ)) he
  simpa using hh
