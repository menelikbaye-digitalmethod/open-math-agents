import OMAStatements.S_oeis_a306440
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a306440.main := by
  intro hD B
  let p : Fin B → ℕ := fun i => Nat.nth Nat.Prime i
  have hp : ∀ i, (p i).Prime := fun i => Nat.prime_nth_prime _
  have hpinj : Function.Injective p := fun i j h =>
    Fin.val_injective ((Nat.nth_strictMono Nat.infinite_setOf_prime).injective h)
  let P : ℕ := ∏ j, (p j - 1)
  have hP : 0 < P := Finset.prod_pos fun j _ => by
    have := (hp j).two_le
    omega
  let c : Fin B → ℕ := fun i => 2 * P / (p i - 1)
  have hc : ∀ i, (p i - 1) * c i = 2 * P := fun i =>
    Nat.mul_div_cancel' (Dvd.dvd.mul_left
      (Finset.dvd_prod_of_mem (fun j => p j - 1) (Finset.mem_univ i)) 2)
  have hcpos : ∀ i, 0 < c i := fun i => Nat.pos_of_ne_zero fun h => by
    have := hc i
    rw [h, mul_zero] at this
    omega
  have hinf := hD B c (fun _ => 1) hcpos (fun q hq => ⟨0, by simpa using hq.ne_one⟩)
  obtain ⟨x, hx, hxM⟩ := hinf.exists_gt (∑ i, p i)
  refine ⟨P * x, ?_⟩
  unfold OMA.S_oeis_a306440.a
  refine le_trans (Finset.card_fin B).ge
    (Finset.card_le_card_of_injOn (fun i => (p i, c i * x + 1)) ?_ ?_)
  · intro i _
    have h1 : (p i - 1) * (c i * x + 1 - 1) = 2 * (P * x) := by
      simp only [Nat.add_sub_cancel]
      rw [← mul_assoc, hc, mul_assoc]
    have h2 := (hp i).two_le
    have h3 : p i ≤ ∑ j, p j :=
      Finset.single_le_sum (f := p) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have h4 : x ≤ c i * x := Nat.le_mul_of_pos_left x (hcpos i)
    have hq : (c i * x + 1).Prime := hx i
    have h5 : p i - 1 ≤ 2 * (P * x) := by
      rw [← h1]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have h6 : c i * x + 1 - 1 ≤ 2 * (P * x) := by
      rw [← h1]
      exact Nat.le_mul_of_pos_left _ (by omega)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, hp i, hq, by omega, h1⟩
  · intro i _ j _ h
    exact hpinj (congrArg Prod.fst h)
