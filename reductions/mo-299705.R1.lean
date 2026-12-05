import OMAStatements.S_mo_299705

-- Reduction mo-299705.R1 of Show this number always is composite number
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Proved here: `f m` is even (so not prime) for every odd `m`, and a small prime divides `f m`
on the residue classes listed below (by Fermat, `f m mod p` depends only on `m mod p (p - 1)`):
* `5` divides `f m` when `m % 20 = 8`.
* `7` divides `f m` when `m % 42 = 4`.
* `7` divides `f m` when `m % 42 = 16`.
* `7` divides `f m` when `m % 42 = 22`.
* `7` divides `f m` when `m % 42 = 30`.
* `11` divides `f m` when `m % 110 = 40`.
* `11` divides `f m` when `m % 110 = 64`.
* `13` divides `f m` when `m % 156 = 30`.
* `13` divides `f m` when `m % 156 = 44`.
* `13` divides `f m` when `m % 156 = 108`.
What is left is the even `m` outside these classes, split by `m mod 4`.
-/

namespace OMA.R_mo_299705_R1

/-- Even `m` with `m mod 4 = 0` outside the residue classes proved below. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → m % 4 = 0 → m % 20 ≠ 8 → m % 42 ≠ 4 → m % 42 ≠ 16 → m % 42 ≠ 22 → m % 42 ≠ 30 → m % 110 ≠ 40 → m % 110 ≠ 64 → m % 156 ≠ 30 → m % 156 ≠ 44 → m % 156 ≠ 108 → ¬ (OMA.S_mo_299705.f m).Prime

/-- Even `m` with `m mod 4 = 2` outside the residue classes proved below. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → m % 4 = 2 → m % 20 ≠ 8 → m % 42 ≠ 4 → m % 42 ≠ 16 → m % 42 ≠ 22 → m % 42 ≠ 30 → m % 110 ≠ 40 → m % 110 ≠ 64 → m % 156 ≠ 30 → m % 156 ≠ 44 → m % 156 ≠ 108 → ¬ (OMA.S_mo_299705.f m).Prime

theorem key {b e p r k j : ℕ} (c : ℕ) (hb : b ≡ r [MOD p]) (hr : r ^ c ≡ 1 [MOD p])
    (he : e = c * k + j) : b ^ e ≡ r ^ j [MOD p] := by
  subst he
  calc b ^ (c * k + j) ≡ r ^ (c * k + j) [MOD p] := Nat.ModEq.pow _ hb
    _ = (r ^ c) ^ k * r ^ j := by rw [pow_add, pow_mul]
    _ ≡ 1 ^ k * r ^ j [MOD p] := Nat.ModEq.mul_right _ (Nat.ModEq.pow _ hr)
    _ = r ^ j := by rw [one_pow, one_mul]

theorem f_gt (m : ℕ) (hm : 0 < m) : 2 * m + 1 < OMA.S_mo_299705.f m := by
  unfold OMA.S_mo_299705.f
  have h1 : 0 < (2 * m) ^ (2 * m + 1) := pow_pos (by omega) _
  have h2 : 2 * m + 1 ≤ (2 * m + 1) ^ (2 * m) := Nat.le_self_pow (by omega) _
  omega

theorem np {m p : ℕ} (hp : 2 ≤ p) (hlt : p < 2 * m + 1) (h : p ∣ OMA.S_mo_299705.f m) :
    ¬ (OMA.S_mo_299705.f m).Prime := by
  intro hpr
  have hg := f_gt m (by omega)
  rcases hpr.eq_one_or_self_of_dvd p h with h1 | h1 <;> omega

theorem kill_odd (q : ℕ) : 2 ∣ OMA.S_mo_299705.f (2 * q + 1) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (2 * q + 1)) ^ (2 * (2 * q + 1) + 1) ≡ 0 [MOD 2] :=
    Nat.modEq_zero_iff_dvd.2 (dvd_pow (dvd_mul_right 2 _) (by omega))
  have t2 : (2 * q + 1) ^ (2 * (2 * q + 1) + 1) ≡ 1 ^ 0 [MOD 2] :=
    key (k := 2 * (2 * q + 1) + 1) 1 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t3 : (2 * (2 * q + 1) + 1) ^ (2 * q + 1) ≡ 1 ^ 0 [MOD 2] :=
    key (k := 2 * q + 1) 1 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t4 : (2 * (2 * q + 1) + 1) ^ (2 * (2 * q + 1)) ≡ 1 ^ 0 [MOD 2] :=
    key (k := 2 * (2 * q + 1)) 1 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_5_8 (q : ℕ) : 5 ∣ OMA.S_mo_299705.f (20 * q + 8) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (20 * q + 8)) ^ (2 * (20 * q + 8) + 1) ≡ 1 ^ 1 [MOD 5] :=
    key (k := 10 * q + 4) 4 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t2 : (20 * q + 8) ^ (2 * (20 * q + 8) + 1) ≡ 3 ^ 1 [MOD 5] :=
    key (k := 10 * q + 4) 4 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t3 : (2 * (20 * q + 8) + 1) ^ (20 * q + 8) ≡ 2 ^ 0 [MOD 5] :=
    key (k := 5 * q + 2) 4 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t4 : (2 * (20 * q + 8) + 1) ^ (2 * (20 * q + 8)) ≡ 2 ^ 0 [MOD 5] :=
    key (k := 10 * q + 4) 4 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_7_4 (q : ℕ) : 7 ∣ OMA.S_mo_299705.f (42 * q + 4) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (42 * q + 4)) ^ (2 * (42 * q + 4) + 1) ≡ 1 ^ 3 [MOD 7] :=
    key (k := 14 * q + 1) 6 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t2 : (42 * q + 4) ^ (2 * (42 * q + 4) + 1) ≡ 4 ^ 3 [MOD 7] :=
    key (k := 14 * q + 1) 6 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t3 : (2 * (42 * q + 4) + 1) ^ (42 * q + 4) ≡ 2 ^ 4 [MOD 7] :=
    key (k := 7 * q + 0) 6 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t4 : (2 * (42 * q + 4) + 1) ^ (2 * (42 * q + 4)) ≡ 2 ^ 2 [MOD 7] :=
    key (k := 14 * q + 1) 6 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_7_16 (q : ℕ) : 7 ∣ OMA.S_mo_299705.f (42 * q + 16) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (42 * q + 16)) ^ (2 * (42 * q + 16) + 1) ≡ 4 ^ 3 [MOD 7] :=
    key (k := 14 * q + 5) 6 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t2 : (42 * q + 16) ^ (2 * (42 * q + 16) + 1) ≡ 2 ^ 3 [MOD 7] :=
    key (k := 14 * q + 5) 6 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t3 : (2 * (42 * q + 16) + 1) ^ (42 * q + 16) ≡ 5 ^ 4 [MOD 7] :=
    key (k := 7 * q + 2) 6 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t4 : (2 * (42 * q + 16) + 1) ^ (2 * (42 * q + 16)) ≡ 5 ^ 2 [MOD 7] :=
    key (k := 14 * q + 5) 6 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_7_22 (q : ℕ) : 7 ∣ OMA.S_mo_299705.f (42 * q + 22) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (42 * q + 22)) ^ (2 * (42 * q + 22) + 1) ≡ 2 ^ 3 [MOD 7] :=
    key (k := 14 * q + 7) 6 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t2 : (42 * q + 22) ^ (2 * (42 * q + 22) + 1) ≡ 1 ^ 3 [MOD 7] :=
    key (k := 14 * q + 7) 6 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t3 : (2 * (42 * q + 22) + 1) ^ (42 * q + 22) ≡ 3 ^ 4 [MOD 7] :=
    key (k := 7 * q + 3) 6 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t4 : (2 * (42 * q + 22) + 1) ^ (2 * (42 * q + 22)) ≡ 3 ^ 2 [MOD 7] :=
    key (k := 14 * q + 7) 6 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_7_30 (q : ℕ) : 7 ∣ OMA.S_mo_299705.f (42 * q + 30) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (42 * q + 30)) ^ (2 * (42 * q + 30) + 1) ≡ 4 ^ 1 [MOD 7] :=
    key (k := 14 * q + 10) 6 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t2 : (42 * q + 30) ^ (2 * (42 * q + 30) + 1) ≡ 2 ^ 1 [MOD 7] :=
    key (k := 14 * q + 10) 6 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t3 : (2 * (42 * q + 30) + 1) ^ (42 * q + 30) ≡ 5 ^ 0 [MOD 7] :=
    key (k := 7 * q + 5) 6 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t4 : (2 * (42 * q + 30) + 1) ^ (2 * (42 * q + 30)) ≡ 5 ^ 0 [MOD 7] :=
    key (k := 14 * q + 10) 6 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_11_40 (q : ℕ) : 11 ∣ OMA.S_mo_299705.f (110 * q + 40) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (110 * q + 40)) ^ (2 * (110 * q + 40) + 1) ≡ 3 ^ 1 [MOD 11] :=
    key (k := 22 * q + 8) 10 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t2 : (110 * q + 40) ^ (2 * (110 * q + 40) + 1) ≡ 7 ^ 1 [MOD 11] :=
    key (k := 22 * q + 8) 10 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t3 : (2 * (110 * q + 40) + 1) ^ (110 * q + 40) ≡ 4 ^ 0 [MOD 11] :=
    key (k := 11 * q + 4) 10 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t4 : (2 * (110 * q + 40) + 1) ^ (2 * (110 * q + 40)) ≡ 4 ^ 0 [MOD 11] :=
    key (k := 22 * q + 8) 10 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_11_64 (q : ℕ) : 11 ∣ OMA.S_mo_299705.f (110 * q + 64) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (110 * q + 64)) ^ (2 * (110 * q + 64) + 1) ≡ 7 ^ 9 [MOD 11] :=
    key (k := 22 * q + 12) 10 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t2 : (110 * q + 64) ^ (2 * (110 * q + 64) + 1) ≡ 9 ^ 9 [MOD 11] :=
    key (k := 22 * q + 12) 10 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t3 : (2 * (110 * q + 64) + 1) ^ (110 * q + 64) ≡ 8 ^ 4 [MOD 11] :=
    key (k := 11 * q + 6) 10 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t4 : (2 * (110 * q + 64) + 1) ^ (2 * (110 * q + 64)) ≡ 8 ^ 8 [MOD 11] :=
    key (k := 22 * q + 12) 10 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_13_30 (q : ℕ) : 13 ∣ OMA.S_mo_299705.f (156 * q + 30) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (156 * q + 30)) ^ (2 * (156 * q + 30) + 1) ≡ 8 ^ 1 [MOD 13] :=
    key (k := 26 * q + 5) 12 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t2 : (156 * q + 30) ^ (2 * (156 * q + 30) + 1) ≡ 4 ^ 1 [MOD 13] :=
    key (k := 26 * q + 5) 12 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t3 : (2 * (156 * q + 30) + 1) ^ (156 * q + 30) ≡ 9 ^ 6 [MOD 13] :=
    key (k := 13 * q + 2) 12 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t4 : (2 * (156 * q + 30) + 1) ^ (2 * (156 * q + 30)) ≡ 9 ^ 0 [MOD 13] :=
    key (k := 26 * q + 5) 12 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_13_44 (q : ℕ) : 13 ∣ OMA.S_mo_299705.f (156 * q + 44) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (156 * q + 44)) ^ (2 * (156 * q + 44) + 1) ≡ 10 ^ 5 [MOD 13] :=
    key (k := 26 * q + 7) 12 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t2 : (156 * q + 44) ^ (2 * (156 * q + 44) + 1) ≡ 5 ^ 5 [MOD 13] :=
    key (k := 26 * q + 7) 12 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t3 : (2 * (156 * q + 44) + 1) ^ (156 * q + 44) ≡ 11 ^ 8 [MOD 13] :=
    key (k := 13 * q + 3) 12 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t4 : (2 * (156 * q + 44) + 1) ^ (2 * (156 * q + 44)) ≡ 11 ^ 4 [MOD 13] :=
    key (k := 26 * q + 7) 12 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_13_108 (q : ℕ) : 13 ∣ OMA.S_mo_299705.f (156 * q + 108) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (156 * q + 108)) ^ (2 * (156 * q + 108) + 1) ≡ 8 ^ 1 [MOD 13] :=
    key (k := 26 * q + 18) 12 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t2 : (156 * q + 108) ^ (2 * (156 * q + 108) + 1) ≡ 4 ^ 1 [MOD 13] :=
    key (k := 26 * q + 18) 12 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t3 : (2 * (156 * q + 108) + 1) ^ (156 * q + 108) ≡ 9 ^ 0 [MOD 13] :=
    key (k := 13 * q + 9) 12 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  have t4 : (2 * (156 * q + 108) + 1) ^ (2 * (156 * q + 108)) ≡ 9 ^ 0 [MOD 13] :=
    key (k := 26 * q + 18) 12 (by unfold Nat.ModEq; omega) (by decide) (by ring)
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem main : H1 → H2 → type_of% @OMA.S_mo_299705.main := by
  intro h1 h2 m hm
  by_cases c0 : m % 2 = 1
  · have hq := kill_odd (m / 2)
    rw [show 2 * (m / 2) + 1 = m by omega] at hq
    exact np (by omega) (by omega) hq
  by_cases c1 : m % 20 = 8
  · have hq := kill_5_8 (m / 20)
    rw [show 20 * (m / 20) + 8 = m by omega] at hq
    exact np (by omega) (by omega) hq
  by_cases c2 : m % 42 = 4
  · have hq := kill_7_4 (m / 42)
    rw [show 42 * (m / 42) + 4 = m by omega] at hq
    exact np (by omega) (by omega) hq
  by_cases c3 : m % 42 = 16
  · have hq := kill_7_16 (m / 42)
    rw [show 42 * (m / 42) + 16 = m by omega] at hq
    exact np (by omega) (by omega) hq
  by_cases c4 : m % 42 = 22
  · have hq := kill_7_22 (m / 42)
    rw [show 42 * (m / 42) + 22 = m by omega] at hq
    exact np (by omega) (by omega) hq
  by_cases c5 : m % 42 = 30
  · have hq := kill_7_30 (m / 42)
    rw [show 42 * (m / 42) + 30 = m by omega] at hq
    exact np (by omega) (by omega) hq
  by_cases c6 : m % 110 = 40
  · have hq := kill_11_40 (m / 110)
    rw [show 110 * (m / 110) + 40 = m by omega] at hq
    exact np (by omega) (by omega) hq
  by_cases c7 : m % 110 = 64
  · have hq := kill_11_64 (m / 110)
    rw [show 110 * (m / 110) + 64 = m by omega] at hq
    exact np (by omega) (by omega) hq
  by_cases c8 : m % 156 = 30
  · have hq := kill_13_30 (m / 156)
    rw [show 156 * (m / 156) + 30 = m by omega] at hq
    exact np (by omega) (by omega) hq
  by_cases c9 : m % 156 = 44
  · have hq := kill_13_44 (m / 156)
    rw [show 156 * (m / 156) + 44 = m by omega] at hq
    exact np (by omega) (by omega) hq
  by_cases c10 : m % 156 = 108
  · have hq := kill_13_108 (m / 156)
    rw [show 156 * (m / 156) + 108 = m by omega] at hq
    exact np (by omega) (by omega) hq
  by_cases cm4 : m % 4 = 0
  · exact h1 m hm cm4 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  · exact h2 m hm (by omega) c1 c2 c3 c4 c5 c6 c7 c8 c9 c10

end OMA.R_mo_299705_R1
