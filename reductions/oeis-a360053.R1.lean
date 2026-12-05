import OMAStatements.S_oeis_a360053
import Mathlib

/-!
If q² divides 2^(p-1)-1 with q ≥ p prime, the order of 2 modulo q² divides
p-1 and q(q-1). It is smaller than q, hence divides q-1. Thus q is a
base-two Wieferich prime. The two subproblems below concern such primes
beyond the finite range checked here.
-/

namespace OMA.R_oeis_a360053_R1

open OMA.S_oeis_a360053

/-- A large Wieferich prime in the surviving residue class has a smaller obstruction. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 3511 < q → q % 6 = 5 → q^2 ∣ 2^(q-1)-1 →
    ∃ r : ℕ, r.Prime ∧ r < q ∧ r^2 ∣ 2^(q-1)-1

/-- For a strictly larger Wieferich prime only exponents in multiples of its order matter. -/
def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p < q → 3511 < q → p % 6 = 5 →
    q^2 ∣ 2^(q-1)-1 → orderOf (2 : ZMod q) ∣ p-1 →
    ∃ r : ℕ, r.Prime ∧ r < p ∧ r^2 ∣ 2^(p-1)-1

lemma order_criterion (m e : ℕ) :
    orderOf (2 : ZMod m) ∣ e ↔ m ∣ 2^e-1 := by
  rw [orderOf_dvd_iff_pow_eq_one, ← Nat.modEq_iff_dvd' Nat.one_le_two_pow]
  constructor
  · intro h
    apply (ZMod.natCast_eq_natCast_iff 1 (2^e) m).mp
    simpa using h.symm
  · intro h
    simpa using (ZMod.natCast_eq_natCast_iff (2^e) 1 m).mpr h.symm

lemma wieferich_of_square {p q : ℕ} (hp : 3 < p) (hpq : p ≤ q) (hq : q.Prime)
    (sq : q^2 ∣ 2^(p-1)-1) : q^2 ∣ 2^(q-1)-1 := by
  let d := orderOf (2 : ZMod (q^2))
  have de : d ∣ p-1 := (order_criterion _ _).mpr sq
  have dpos := Nat.pos_of_dvd_of_pos de (by omega)
  have dle := Nat.le_of_dvd (by omega : 0 < p-1) de
  have cop : d.Coprime q := (hq.coprime_iff_not_dvd.mpr
    (fun h => by have := Nat.le_of_dvd dpos h; omega)).symm
  have odd : ¬ 2 ∣ q := by have := hq.eq_two_or_odd; omega
  have euler := Nat.ModEq.pow_totient ((Nat.prime_two.coprime_iff_not_dvd.mpr odd).pow_right 2)
  have full : d ∣ (q^2).totient := by
    apply (order_criterion _ _).mpr
    exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp euler.symm
  have phi : (q^2).totient = q * (q-1) := by
    simpa using Nat.totient_prime_pow_succ hq 1
  rw [phi] at full
  exact (order_criterion _ _).mp (cop.dvd_of_dvd_mul_left full)

lemma term_residue {p : ℕ} (hp : 3 < p) (term : IsTerm p) : p % 6 = 5 := by
  have odd := term.1.eq_two_or_odd
  have three : ¬ 3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime term.1).mp h with h | h <;> omega
  have six : ¬ 6 ∣ p-1 := by
    rintro ⟨k, hk⟩
    apply term.2 3 Nat.prime_three hp
    apply (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp
    simpa [hk, pow_mul] using (show 1 ≡ 2^6 [MOD 9] by decide).pow k
  have mod2 : (p % 6) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6)]
    exact odd.resolve_left (by omega)
  have mod3 : (p % 6) % 3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6)]
    exact fun h => three (Nat.dvd_of_mod_eq_zero h)
  have notOne : p % 6 ≠ 1 := by
    intro h
    exact six ⟨p / 6, by have := Nat.mod_add_div p 6; omega⟩
  have bound := Nat.mod_lt p (by decide : 0 < 6)
  interval_cases v : p % 6 <;> simp_all

-- Split into blocks to bound the size of each kernel computation.
set_option maxHeartbeats 3000000 in
lemma small_wieferich (q : ℕ) (small : q < 3512) (prime : q.Prime)
    (wieferich : q^2 ∣ 2^(q-1)-1) : q = 1093 ∨ q = 3511 := by
  let test := fun k : ℕ =>
    decide (k < 2 ∨ (2^(k-1)-1) % (k^2) ≠ 0 ∨ k = 1093 ∨ k = 3511)
  have blocks (b : Fin 55) :
      (List.range 64).all (fun i => test (64*b.val+i)) = true := by
    fin_cases b <;> decide +kernel
  have row := blocks ⟨q/64, by omega⟩
  have check := List.all_eq_true.mp row (q%64) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change decide (_ < 2 ∨ _ ≠ 0 ∨ _ = 1093 ∨ _ = 3511) = true at check
  have idx : 64*(q/64)+q%64 = q := by omega
  simp only [Fin.val_mk, idx, decide_eq_true_eq] at check
  exact (check.resolve_left (by have := prime.two_le; omega)).resolve_left
    (not_not_intro (Nat.mod_eq_zero_of_dvd wieferich))

set_option maxHeartbeats 3000000 in
lemma known_primes (p : ℕ) (small : p < 3512) (prime : p.Prime) (res : p % 6 = 5) :
    (p ≤ 1093 → ¬ 1093^2 ∣ 2^(p-1)-1) ∧ ¬ 3511^2 ∣ 2^(p-1)-1 := by
  let test := fun k : ℕ =>
    decide (k % 6 = 5 → k ≠ 365 →
      (k ≤ 1093 → (2^(k-1)-1) % (1093^2) ≠ 0) ∧ (2^(k-1)-1) % (3511^2) ≠ 0)
  have blocks (b : Fin 55) :
      (List.range 64).all (fun i => test (64*b.val+i)) = true := by
    fin_cases b <;> decide +kernel
  have row := blocks ⟨p/64, by omega⟩
  have check := List.all_eq_true.mp row (p%64) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have idx : 64*(p/64)+p%64 = p := by omega
  simp only [Fin.val_mk, idx, test, decide_eq_true_eq] at check
  have ne : p ≠ 365 := by rintro rfl; norm_num at prime
  obtain ⟨h₁, h₂⟩ := check res ne
  exact ⟨fun hp h => h₁ hp (Nat.mod_eq_zero_of_dvd h), fun h => h₂ (Nat.mod_eq_zero_of_dvd h)⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a360053.main := by
  intro same larger p term
  by_cases hp : 3 < p
  swap
  · have prime := term.1
    have : p = 2 ∨ p = 3 := by have := prime.two_le; omega
    rcases this with rfl | rfl
    · exact squarefree_one
    · exact Nat.prime_three.squarefree
  have residue := term_residue hp term
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro q hq sq
  rw [← pow_two] at sq
  have hpq : p ≤ q := by
    by_contra! h
    exact term.2 q hq h sq
  have W := wieferich_of_square hp hpq hq sq
  have huge : 3511 < q := by
    by_contra! small
    have cases := small_wieferich q (by omega) hq W
    have exclude := known_primes p (by omega) term.1 residue
    change q = 1093 ∨ q = 3511 at cases
    rcases cases with rfl | rfl
    · exact exclude.1 hpq sq
    · exact exclude.2 sq
  have smaller : ∃ r : ℕ, r.Prime ∧ r < p ∧ r^2 ∣ 2^(p-1)-1 := by
    rcases hpq.eq_or_lt with rfl | lt
    · exact same p term.1 huge residue W
    · have qdiv : q ∣ 2^(p-1)-1 := (dvd_pow_self q (by decide : 2 ≠ 0)).trans sq
      exact larger p q term.1 hq lt huge residue W ((order_criterion _ _).mpr qdiv)
  obtain ⟨r, hr, hlt, hd⟩ := smaller
  exact term.2 r hr hlt hd

end OMA.R_oeis_a360053_R1
