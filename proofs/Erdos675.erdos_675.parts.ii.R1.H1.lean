import OMAReductions.R_Erdos675_erdos_675_parts_ii_R1

open Asymptotics Filter

namespace Racer675

def primes (col : ℕ → Bool) (b : Bool) : Set ℕ := {p | p.Prime ∧ col p = b}

private lemma counts (col : ℕ → Bool) (b : Bool) (C N : ℕ)
    (h : ∀ x ≥ N, x ≤ C * Nat.log 2 x * ((Finset.Icc 1 x).filter fun p => p.Prime ∧ col p = b).card) :
    (fun x : ℕ ↦ (x : ℝ) / Real.log x) =O[atTop]
      (fun x ↦ (((primes col b ∩ Set.Iic x).ncard : ℕ) : ℝ)) := by
  classical
  apply isBigO_iff.2
  refine ⟨(C : ℝ) / Real.log 2, eventually_atTop.2 ⟨max N 2, fun x hx => ?_⟩⟩
  let S := (Finset.Icc 1 x).filter fun p => p.Prime ∧ col p = b
  have he : primes col b ∩ Set.Iic x = (S : Set ℕ) := by
    ext p
    change (p.Prime ∧ col p = b) ∧ p ≤ x ↔ p ∈ S
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun h => ⟨⟨h.1.1.one_le, h.2⟩,h.1⟩, fun h => ⟨h.2,h.1.2⟩⟩
  rw [he, Set.ncard_coe_finset]
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hl := Real.log_pos hx1
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh : (x : ℝ) ≤ (C : ℝ) * (Nat.log 2 x : ℝ) * (S.card : ℝ) := by
    exact_mod_cast h x (by omega)
  have hpow : (2 : ℝ)^(Nat.log 2 x) ≤ (x : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : x ≠ 0)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (x : ℝ) / Real.log x),
    abs_of_nonneg (by positivity : 0 ≤ (S.card : ℝ))]
  apply (div_le_iff₀ hl).2
  field_simp
  calc
    (x : ℝ) * Real.log 2 ≤ (C * (Nat.log 2 x : ℝ) * S.card) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hh h2.le
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hlog (by positivity : (0:ℝ) ≤ C * (S.card:ℝ))]

private lemma composed (col : ℕ → Bool) (a : ℕ) (ha : 0 < a) :
    a ∈ Erdos675.composedOf (primes col true) ↔ ∀ p ∈ a.primeFactors, col p = true := by
  change (0 < a ∧ ∀ p : ℕ, p.Prime → p ∣ a → p.Prime ∧ col p = true) ↔ _
  constructor
  · intro h p hp
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact (h.2 p hpr hd).2
  · exact fun h => ⟨ha, fun p hpr hd => ⟨hpr,h p (Nat.mem_primeFactors.mpr ⟨hpr,hd,ha.ne'⟩)⟩⟩

end Racer675

theorem OMA.solution : OMA.R_Erdos675_erdos_675_parts_ii_R1.H1 := by
  rintro ⟨col, C, N, _, hcounts, htrans⟩
  refine ⟨Racer675.primes col true, fun _ h => h.1, Racer675.counts col true C N (fun x hx => (hcounts x hx).1), ?_, ?_⟩
  · have he : {p : ℕ | p.Prime} \ Racer675.primes col true = Racer675.primes col false := by
      ext p
      change (p.Prime ∧ ¬(p.Prime ∧ col p = true)) ↔ p.Prime ∧ col p = false
      cases col p <;> simp
    rw [he]
    exact Racer675.counts col false C N (fun x hx => (hcounts x hx).2)
  · intro n
    obtain ⟨t, ht, h⟩ := htrans n
    refine ⟨t, ht, fun a ha hn => ?_⟩
    rw [Racer675.composed col a (by omega), Racer675.composed col (a+t) (by omega)]
    exact h a ha hn
