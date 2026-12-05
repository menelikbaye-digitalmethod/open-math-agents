import OMAReductions.R_mo_388795_R1
import Mathlib

/-!
# A sieve for short intervals

At index `k + 1` the polynomial value is half of `k * (k + 1) + 4`.
Divisibility of this numerator by 4, 6, or 10 is periodic modulo 60.
From index 4 onward, a prime value must survive all three divisibility tests.
-/

namespace OMA.R_mo_388795_R1

open OMA.S_mo_388795

private def twiceValue (k : ℕ) : ℕ := k * (k + 1) + 4

private def survives (k : ℕ) : Prop :=
  ¬ (4 ∣ twiceValue k) ∧ ¬ (6 ∣ twiceValue k) ∧ ¬ (10 ∣ twiceValue k)

private instance (k : ℕ) : Decidable (survives k) := by
  unfold survives
  infer_instance

private lemma twice_value_eq {n : ℕ} (hn : 1 ≤ n) :
    twiceValue (n - 1) = 2 * ((n ^ 2 - n + 4) / 2) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hnum : (k + 1) ^ 2 - (k + 1) + 4 = twiceValue k := by
    rw [twiceValue, pow_two, Nat.add_mul, one_mul, Nat.add_sub_cancel]
  rw [hnum]
  have heven : 2 ∣ k * (k + 1) := by
    by_cases h : 2 ∣ k
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right (by omega : 2 ∣ k + 1) _
  exact (Nat.mul_div_cancel' (dvd_add heven (by decide : 2 ∣ 4))).symm

private lemma prime_survives {n : ℕ} (hn : 4 ≤ n)
    (hp : ((n ^ 2 - n + 4) / 2).Prime) : survives (n - 1) := by
  have hnum := twice_value_eq (by omega : 1 ≤ n)
  have hlow : 3 * 4 + 4 ≤ twiceValue (n - 1) :=
    Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 4
  have avoid {p : ℕ} (h₁ : 2 ≤ p) (h₂ : p ≤ 5) : ¬ (2 * p ∣ twiceValue (n - 1)) := by
    rw [hnum]
    intro hd
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mul_dvd_mul_left (by decide) hd) with h | h <;>
      omega
  exact ⟨avoid (p := 2) (by decide) (by decide), avoid (p := 3) (by decide) (by decide),
    avoid (p := 5) (by decide) (by decide)⟩

private lemma survives_modEq {i j : ℕ} (h : i ≡ j [MOD 60]) :
    survives i ↔ survives j := by
  have hq : twiceValue i ≡ twiceValue j [MOD 60] :=
    (h.mul (h.add_right 1)).add_right 4
  unfold survives
  rw [hq.dvd_iff (by decide : 4 ∣ 60), hq.dvd_iff (by decide : 6 ∣ 60),
    hq.dvd_iff (by decide : 10 ∣ 60)]

private def sieveCount (b L : ℕ) : ℕ :=
  ((Finset.range L).filter fun i => survives (b + i)).card

private lemma sieveCount_mod (b L : ℕ) : sieveCount b L = sieveCount (b % 60) L := by
  unfold sieveCount
  congr 1
  exact Finset.filter_congr fun i _ =>
    survives_modEq ((Nat.mod_modEq b 60).symm.add_right i)

private lemma primeCount_le_sieve (a L : ℕ) (ha : 4 ≤ a) :
    C a (a + L - 1) ≤ sieveCount (a - 1) L := by
  unfold C sieveCount
  apply Finset.card_le_card_of_injOn (fun n : ℕ => n - a)
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
    refine ⟨by omega, ?_⟩
    rw [show a - 1 + (n - a) = n - 1 by omega]
    exact prime_survives (by omega) hn.2
  · intro m hm n hn h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm hn
    dsimp only at h
    omega

private lemma near_origin :
    ∀ a : Fin 3, ∀ L : Fin 49, C (a.val + 1) (a.val + 1 + L.val - 1) ≤ C 1 L.val := by
  decide +kernel

private lemma sieve_bounds :
    ∀ L : Fin 49, ∀ b : Fin 60, sieveCount b.val L.val ≤ C 1 L.val := by
  decide +kernel

end OMA.R_mo_388795_R1

open OMA.R_mo_388795_R1 in
theorem OMA.solution : OMA.R_mo_388795_R1.H1 := by
  intro a L ha _ hL
  let l : Fin 49 := ⟨L, by omega⟩
  by_cases h : a < 4
  · let b : Fin 3 := ⟨a - 1, by omega⟩
    have hb : b.val + 1 = a := by
      dsimp [b]
      omega
    simpa only [hb] using near_origin b l
  · refine (primeCount_le_sieve a L (by omega)).trans ?_
    rw [sieveCount_mod]
    exact sieve_bounds l ⟨(a - 1) % 60, Nat.mod_lt _ (by decide)⟩
