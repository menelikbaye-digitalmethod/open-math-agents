import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H3_R3
import Mathlib

-- READY step Erdos142.erdos_142.variants.lower.R13.H3.R3.H2 | PR 77480 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3ap

theorem lift (k N p : ℕ) (hk : 2 ≤ k) (hp : 2 * N < p) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (a d : ZMod p) (hd : d ≠ 0)
    (hmem : ∀ i : ℕ, i < k → a + i * d ∈ S.image (fun x : ℕ => (x : ZMod p))) :
    ∃ b e : ℕ, 0 < e ∧ ∀ i < k, b + i * e ∈ S := by
  have hex : ∀ i, ∃ x : ℕ, i < k → x ∈ S ∧ (x : ZMod p) = a + i * d := by
    intro i
    by_cases hi : i < k
    · obtain ⟨x, hx, hx'⟩ := Finset.mem_image.mp (hmem i hi)
      exact ⟨x, fun _ => ⟨hx, hx'⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose x hx using hex
  have hxS : ∀ i < k, x i ∈ S := fun i hi => (hx i hi).1
  have hxN : ∀ i < k, 1 ≤ x i ∧ x i ≤ N := fun i hi => Finset.mem_Icc.mp (hS (hxS i hi))
  have hxeq : ∀ i < k, (x i : ZMod p) = a + i * d := fun i hi => (hx i hi).2
  have step : ∀ i, i + 1 < k → (x (i+1) : ℤ) - x i = (x 1 : ℤ) - x 0 := by
    intro i hi
    have h1 := hxeq (i+1) hi
    have h0 := hxeq i (by omega)
    have g1 := hxeq 1 (by omega)
    have g0 := hxeq 0 (by omega)
    have hz : (((x (i+1) : ℤ) - x i - ((x 1 : ℤ) - x 0) : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [h1, h0, g1, g0]; push_cast; ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    have hb1 := hxN (i+1) hi
    have hb0 := hxN i (by omega)
    have hc1 := hxN 1 (by omega)
    have hc0 := hxN 0 (by omega)
    have habs : |((x (i+1) : ℤ) - x i - ((x 1 : ℤ) - x 0))| < (p : ℤ) := by
      rw [abs_lt]; constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd hz habs
    omega
  have lin : ∀ i < k, (x i : ℤ) = x 0 + i * ((x 1 : ℤ) - x 0) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := step n hn
      have h2 := ih (by omega)
      push_cast
      linear_combination h1 + h2
  have he0 : (x 1 : ℤ) - x 0 ≠ 0 := by
    intro h0
    apply hd
    have g1 := hxeq 1 (by omega)
    have g0 := hxeq 0 (by omega)
    have h3 : x 1 = x 0 := by omega
    rw [h3, g0] at g1
    simpa using g1
  rcases lt_or_gt_of_ne he0 with hneg | hpos
  · refine ⟨x (k-1), (x 0 - x 1 : ℕ), by omega, fun i hi => ?_⟩
    obtain ⟨m, hm⟩ : ∃ m, k - 1 = i + m := ⟨k - 1 - i, by omega⟩
    have h1 := lin m (by omega)
    have h2 := lin (k-1) (by omega)
    have hc : ((k - 1 : ℕ) : ℤ) = (i : ℤ) + (m : ℤ) := by exact_mod_cast hm
    have h01 : ((x 0 - x 1 : ℕ) : ℤ) = (x 0 : ℤ) - x 1 := by
      have : x 1 ≤ x 0 := by omega
      push_cast [this]; ring
    have key : x (k-1) + i * (x 0 - x 1) = x m := by
      have : ((x (k-1) + i * (x 0 - x 1 : ℕ) : ℕ) : ℤ) = x m := by
        push_cast [h01]
        rw [h1, h2, hc]
        ring
      exact_mod_cast this
    rw [key]; exact hxS m (by omega)
  · refine ⟨x 0, (x 1 - x 0 : ℕ), by omega, fun i hi => ?_⟩
    have h1 := lin i hi
    have h01 : ((x 1 - x 0 : ℕ) : ℤ) = (x 1 : ℤ) - x 0 := by
      have : x 0 ≤ x 1 := by omega
      push_cast [this]; ring
    have key : x 0 + i * (x 1 - x 0) = x i := by
      have : ((x 0 + i * (x 1 - x 0 : ℕ) : ℕ) : ℤ) = x i := by
        push_cast [h01]
        rw [h1]
      exact_mod_cast this
    rw [key]; exact hxS i hi

end LB3ap

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R3.H2 := by
  intro N hN
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  refine ⟨p, hp, by omega, by omega, fun S hS => ?_⟩
  refine ⟨S.image (fun x : ℕ => (x : ZMod p)), ?_, fun k hk hap => ?_⟩
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' : x < p := by have := (Finset.mem_Icc.mp (hS hx)).2; omega
    have hy' : y < p := by have := (Finset.mem_Icc.mp (hS hy)).2; omega
    have h2 := congrArg ZMod.val (show (x : ZMod p) = y from hxy)
    rwa [ZMod.val_natCast_of_lt hx', ZMod.val_natCast_of_lt hy'] at h2
  · obtain ⟨a, d, hd, hmem⟩ := hap
    refine LB3ap.lift k N p hk hlt S hS a d hd (fun i hi => ?_)
    have := hmem i hi
    rwa [nsmul_eq_mul] at this
