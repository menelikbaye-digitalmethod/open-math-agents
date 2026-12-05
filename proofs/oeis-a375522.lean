import OMAStatements.S_oeis_a375522
import Mathlib.Data.Nat.ModEq

namespace A375522
open OMA.S_oeis_a375522

private lemma prime_at {n : ℕ} (p : ℕ) (hc : Nat.count Nat.Prime p = n) (hp : p.Prime) :
    Nat.nth Nat.Prime n = p := hc ▸ Nat.nth_count hp

private lemma base : deficit 7 = 1 / (892896284280 : ℚ) := by
  have f0 : Nat.floor (1 / 2 : ℚ) = 0 := (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)
  have h1 : deficit 1 = 1 / 2 := by rw [deficit, prime_at 2 (by decide) (by decide), deficit]; norm_num [greedyStep, f0]
  have f1 : Nat.floor (2 / 3 : ℚ) = 0 := (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)
  have h2 : deficit 2 = 1 / 6 := by rw [deficit, prime_at 3 (by decide) (by decide), h1]; norm_num [greedyStep, f1]
  have f2 : Nat.floor (6 / 5 : ℚ) = 1 := (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)
  have h3 : deficit 3 = 1 / 15 := by rw [deficit, prime_at 5 (by decide) (by decide), h2]; norm_num [greedyStep, f2]
  have f3 : Nat.floor (15 / 7 : ℚ) = 2 := (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)
  have h4 : deficit 4 = 2 / 105 := by rw [deficit, prime_at 7 (by decide) (by decide), h3]; norm_num [greedyStep, f3]
  have f4 : Nat.floor (105 / 22 : ℚ) = 4 := (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)
  have h5 : deficit 5 = 1 / 1155 := by rw [deficit, prime_at 11 (by decide) (by decide), h4]; norm_num [greedyStep, f4]
  have f5 : Nat.floor (1155 / 13 : ℚ) = 88 := (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)
  have h6 : deficit 6 = 2 / 1336335 := by rw [deficit, prime_at 13 (by decide) (by decide), h5]; norm_num [greedyStep, f5]
  have f6 : Nat.floor (1336335 / 34 : ℚ) = 39303 := (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)
  rw [deficit, prime_at 17 (by decide) (by decide), h6]; norm_num [greedyStep, f6]

private theorem step {p D r : ℕ} (hD : 0 < D) (hp : 0 < p) (hr : r = p - D % p) :
    greedyStep p (1 / (D : ℚ)) = (r : ℚ) / ((D * (D + r) : ℕ) : ℚ) := by
  have hmultiple : p * (D / p + 1) = D + r := by have := Nat.mod_add_div D p; have := Nat.mod_lt D hp; rw [Nat.mul_add, Nat.mul_one]; omega
  unfold greedyStep
  rw [show (1 : ℚ) / ((p : ℚ) * (1 / D)) = D / p by simp [div_eq_mul_inv], Rat.natFloor_natCast_div_natCast,
    ← Nat.cast_one (R := ℚ), ← Nat.cast_add, ← Nat.cast_mul, hmultiple]
  push_cast; have : (0 : ℚ) < D := by exact_mod_cast hD
  have : (0 : ℚ) < (D : ℚ) + r := by positivity
  field_simp; ring

private def State (n m a : ℕ) : Prop := ∃ D : ℕ, 0 < D ∧ deficit n = 1 / (D : ℚ) ∧ D ≡ a [MOD m]

private theorem advance {n p m a r m' a' : ℕ} (hp : Nat.nth Nat.Prime n = p) (h : State n m a)
    (hr : 0 < r) (hpm : p ∣ m) (hrm : r * m' ∣ m) (hra : r = p - a % p)
    (ha' : a * (a + r) ≡ r * a' [MOD r * m']) : State (n + 1) m' a' := by
  obtain ⟨D, hD, hd, ha⟩ := h
  have hrem : D % p = a % p := ha.of_dvd hpm
  have hN : 0 < D * (D + r) := by positivity
  have hmod : D * (D + r) ≡ r * a' [MOD r * m'] := ((ha.mul (ha.add_right r)).of_dvd hrm).trans ha'
  obtain ⟨E, hE⟩ := (hmod.dvd_iff (dvd_mul_right r m')).2 (dvd_mul_right r a')
  have hEpos : 0 < E := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hE; omega
  refine ⟨E, hEpos, ?_, (hE ▸ hmod : r * E ≡ r * a' [MOD r * m']).mul_left_cancel' hr.ne'⟩
  rw [deficit, hp, hd, step hD (by omega) (by rw [hrem, ← hra]), show D * (D + r) = r * E from hE]
  push_cast; field_simp

private def primes34 : List ℕ :=
  [19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179]

private lemma primes_ok : ∀ i < 34, Nat.count Nat.Prime (primes34.getD i 0) = 7 + i ∧ (primes34.getD i 0).Prime := by decide +kernel

private def simOK : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | p :: ps, m, a =>
    let r := p - a % p; let m' := m / (p * r)
    0 < p && m % (p * r) == 0 && (a * (a + r)) % r == 0 && simOK ps m' ((a * (a + r) / r) % m')

private def simRun : List ℕ → ℕ → ℕ → ℕ × ℕ
  | [], m, a => (m, a)
  | p :: ps, m, a => let r := p - a % p; let m' := m / (p * r); simRun ps m' ((a * (a + r) / r) % m')

private lemma sim_sound : ∀ (ps : List ℕ) (n m a : ℕ),
    (∀ i < ps.length, Nat.nth Nat.Prime (n + i) = ps.getD i 0) →
    simOK ps m a = true → State n m a → State (n + ps.length) (simRun ps m a).1 (simRun ps m a).2 := by
  intro ps; induction ps with
  | nil => intro n m a _ _ hs; simpa [simRun] using hs
  | cons p ps ih =>
    intro n m a hps hok hs
    simp only [simOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨⟨hp0, hm⟩, ha_div⟩, hrest⟩ := hok
    set r := p - a % p; set m' := m / (p * r); set q := a * (a + r) / r
    have hpr : m = p * r * m' := by have := Nat.div_add_mod m (p * r); rw [hm, Nat.add_zero] at this; exact this.symm
    have hrpos : 0 < r := Nat.sub_pos_of_lt (Nat.mod_lt a hp0)
    have hpm : p ∣ m := ⟨r * m', by rw [hpr, mul_assoc]⟩
    have hrm : r * m' ∣ m := ⟨p, by rw [hpr]; ring⟩
    have hq : a * (a + r) = r * q := by have := Nat.div_add_mod (a * (a + r)) r; rw [ha_div, Nat.add_zero] at this; exact this.symm
    have hmod : a * (a + r) ≡ r * (q % m') [MOD r * m'] := by
      change (a * (a + r)) % (r * m') = (r * (q % m')) % (r * m')
      rw [hq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
    have hp0' := hps 0 (by simp)
    have hnext := advance (by simpa using hp0') hs hrpos hpm hrm rfl hmod
    rw [show n + (p :: ps).length = (n + 1) + ps.length by simp; omega]
    exact ih (n + 1) m' (q % m') (fun i hi => by
      rw [show (n + 1) + i = n + (i + 1) by omega]
      exact hps (i + 1) (by simpa using Nat.add_lt_add_right hi 1)) hrest hnext

private lemma state41 : State 41 22625 18880 := by
  let m7 := 1140455979822329858986505820805414182326340025572366237585310344093702411927382607025335184026705180472901632000000000000
  have h7 : State 7 m7 892896284280 := ⟨_, by decide, base, Nat.ModEq.refl _⟩
  have hok : simOK primes34 m7 892896284280 = true := by decide
  have hres : simRun primes34 m7 892896284280 = (22625, 18880) := by decide
  have hps : ∀ i < primes34.length, Nat.nth Nat.Prime (7 + i) = primes34.getD i 0 := fun i hi =>
    let ⟨hc, hp⟩ := primes_ok i hi; prime_at _ hc hp
  have hs := sim_sound primes34 7 m7 892896284280 hps hok h7
  rw [show 7 + primes34.length = 41 by decide, hres] at hs
  exact hs

end A375522

open A375522 OMA.S_oeis_a375522 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a375522.main) := by
  intro hall
  have h := hall 42 (by decide) (by decide) (by decide)
  obtain ⟨D, hD, hd, ha⟩ := state41
  have hr : 125 = 181 - D % 181 := by rw [ha.of_dvd (by decide)]
  have hq : deficit 42 = 1 / ((partialSum 42).den : ℚ) := by
    let q := partialSum 42
    have h1 : ((q.den : ℚ) - q.num) = 1 := by exact_mod_cast h
    have hnz : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    calc deficit 42 = 1 - q := by dsimp [q, partialSum]; ring
      _ = ((q.den : ℚ) - q.num) / q.den := by conv_lhs => rw [← Rat.num_div_den q]; field_simp
      _ = _ := by rw [h1]
  rw [deficit, prime_at 181 (by decide +kernel) (by decide +kernel), hd, step hD (by decide) hr] at hq
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hNq : (0 : ℚ) < ((D * (D + 125) : ℕ) : ℚ) := by positivity
  have hEq : (0 : ℚ) < ((partialSum 42).den : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero (partialSum 42).den_ne_zero
  have hmulq := (div_eq_div_iff hNq.ne' hEq.ne').1 hq
  rw [one_mul, ← Nat.cast_mul] at hmulq
  have hmul : 125 * (partialSum 42).den = D * (D + 125) := Nat.cast_injective hmulq
  have hmod : D * (D + 125) ≡ 18880 * (18880 + 125) [MOD 125] := (ha.mul (ha.add_right 125)).of_dvd (by decide)
  exact (by decide : ¬ 125 ∣ 18880 * (18880 + 125)) ((hmod.dvd_iff (dvd_refl 125)).1 ⟨_, hmul.symm⟩)
