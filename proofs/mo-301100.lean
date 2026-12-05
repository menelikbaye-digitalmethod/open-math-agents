import OMAStatements.S_mo_301100
import Mathlib
open OMA.S_mo_301100 Filter
private theorem divg : Tendsto (sums primes) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  obtain ⟨m, hm⟩ := exists_nat_ge b
  obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes m
  refine ⟨p+1, fun n hn => ?_⟩
  calc
    b ≤ (m : ℝ) := hm
    _ ≤ (p : ℝ) := by exact_mod_cast hp
    _ = primes p := by simp [primes, hpr]
    _ ≤ sums primes n := Finset.single_le_sum (fun i _ => by unfold primes; split <;> positivity) (Finset.mem_range.mpr (by omega))
private theorem coeff {a b x y : ℝ} {f : ℕ → ℝ}
    (h : Tendsto (fun n => sums f n - a * sums primes n) atTop (nhds x))
    (k : Tendsto (fun n => sums f n - b * sums primes n) atTop (nhds y)) : a = b := by
  have d := (h.sub k).mul (tendsto_inv_atTop_zero.comp divg)
  have e : (fun n => ((sums f n - a * sums primes n) - (sums f n - b * sums primes n)) * (sums primes n)⁻¹) =ᶠ[atTop] fun _ => b-a := by
    filter_upwards [divg.eventually (eventually_gt_atTop (0:ℝ))] with n hn
    field_simp [ne_of_gt hn] <;> ring
  have t : Tendsto (fun _ : ℕ => b-a) atTop (nhds ((x-y)*0)) := d.congr' e
  have := tendsto_nhds_unique t tendsto_const_nhds
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_301100.main := by
  refine ⟨divg, fun v => ?_⟩
  let R := fun (f : ℕ → ℝ) (z : ℝ) => ∃ a x : ℝ, Tendsto (fun n => sums f n - a * sums primes n) atTop (nhds x) ∧ z = x + a*v
  refine ⟨R, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro f z w ⟨a,x,h,rfl⟩ ⟨b,y,k,rfl⟩
    obtain rfl := coeff h k
    rw [tendsto_nhds_unique h k]
  · intro f x h
    exact ⟨0,x,by simpa using h,by ring⟩
  · rintro f g z w ⟨a,x,h,rfl⟩ ⟨b,y,k,rfl⟩
    refine ⟨a+b,x+y,?_,by ring⟩
    apply (h.add k).congr
    intro n
    simp [sums, Finset.sum_add_distrib]
    ring
  · rintro c f z ⟨a,x,h,rfl⟩
    refine ⟨c*a,c*x,?_,by ring⟩
    apply (tendsto_const_nhds.mul h).congr
    intro n
    simp only [sums, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring
  · exact ⟨1,0,by simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (nhds 0)),by ring⟩
