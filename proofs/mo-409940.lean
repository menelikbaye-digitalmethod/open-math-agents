import OMAStatements.S_mo_409940
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_409940.main := by
  intro G _ _ X _ p hp
  constructor
  · intro x y hx hy h
    choose f hf using h
    obtain ⟨g,hg⟩ := Finite.exists_infinite_fiber f
    refine ⟨g, fun n => ?_⟩
    have hs : (f ⁻¹' {g}).Infinite := Set.infinite_coe_iff.mp hg
    obtain ⟨m,hm,hn⟩ := hs.exists_gt n
    change f m = g at hm
    have down : ∀ k, n ≤ k → g • x k = y k → g • x n = y n := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact id
      | succ k hk ih =>
        intro he
        apply ih
        rw [← hx k, ← hp, he, hy]
    apply down m hn.le
    simpa only [hm] using hf m
  · intro x h
    choose f hf using h
    let a : Nat → G := Nat.rec 1 (fun n t => t * f n)
    refine ⟨fun n => a n • x n, ?_, fun n => ⟨a n,rfl⟩⟩
    intro n
    rw [hp]
    change (a n * f n) • p n (x (n+1)) = _
    rw [mul_smul, hf]
