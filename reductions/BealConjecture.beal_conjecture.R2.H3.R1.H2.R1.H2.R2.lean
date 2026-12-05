import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

-- Reduction BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2.R2 of step BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2
-- Credit: @Anthial

/-! The (5,5,3) leaf, single-wall split complementary to @Hennyrick's
structural reduction (...H2.R1): the derivation below is complete, and the
wall is exactly Poonen's theorem ("Some diophantine equations of the form
x^n + y^n = z^m", Acta Arithmetica 86 (1998), 193-205, section 4): the
equation x^5 + y^5 = z^3 has no nontrivial primitive solutions, where
primitive means gcd(x,y,z) = 1 and nontrivial means x*y*z not in {-1,0,1}.

main: from u^5 = v^5 + w^3 with u.Coprime v and u,v,w positive, the
equation u^5 + (-v)^5 = w^3 holds; the prime arguments coprime_wu /
coprime_wv (exponent-(5,5,3) versions of the (3,3,5) leaf kit) make
(u,-v,w) primitive, Poonen forces u*v*w in {-1,0,1}, positivity and the
product islands give u=v=w=1, and 1 = 1+1 closes the equation. -/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2

private theorem dvd_sub_of_add {p m n : ℕ} (hp : p ∣ m + n) (hn : p ∣ n) : p ∣ m := by
  obtain ⟨c, hc⟩ := hp
  obtain ⟨k, hk⟩ := hn
  refine ⟨c - k, ?_⟩
  have h1 : m + n = p * k + m := by
    rw [hk]
    ring
  have h2 : p * c = p * k + m := by
    linarith
  have h3 : p * (c - k) = p * c - p * k := by
    rw [Nat.mul_sub_left_distrib]
  have h4 : m + n = p * c := by
    linarith
  omega

private theorem coprime_wu {u v w : ℕ} (hcruv : u.Coprime v)
    (heq : u ^ 5 = v ^ 5 + w ^ 3) : w.Coprime u := by
  refine Nat.coprime_of_dvd ?_
  intro p hp hpw hpu
  have hu51 : u ∣ u ^ 5 := ⟨u ^ 4, by ring⟩
  have hp3 : p ∣ u ^ 5 := hpu.trans hu51
  have hsum : p ∣ v ^ 5 + w ^ 3 := by
    rw [← heq]
    exact hp3
  have hw31 : w ∣ w ^ 3 := ⟨w ^ 2, by ring⟩
  have hpw5 : p ∣ w ^ 3 := hpw.trans hw31
  have hpv3 : p ∣ v ^ 5 := dvd_sub_of_add hsum hpw5
  have hpv : p ∣ v := Nat.Prime.dvd_of_dvd_pow hp hpv3
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpu, hpv⟩) hcruv

private theorem coprime_wv {u v w : ℕ} (hcruv : u.Coprime v)
    (heq : u ^ 5 = v ^ 5 + w ^ 3) : w.Coprime v := by
  refine Nat.coprime_of_dvd ?_
  intro p hp hpw hpv
  have hv51 : v ∣ v ^ 5 := ⟨v ^ 4, by ring⟩
  have hp3 : p ∣ v ^ 5 := hpv.trans hv51
  have hw31 : w ∣ w ^ 3 := ⟨w ^ 2, by ring⟩
  have hpw5 : p ∣ w ^ 3 := hpw.trans hw31
  have h : p ∣ u ^ 5 := by
    rw [heq]
    exact dvd_add hp3 hpw5
  have hpu : p ∣ u := Nat.Prime.dvd_of_dvd_pow hp h
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpu, hpv⟩) hcruv

private theorem gcd3_of_pairwise :
    ∀ x y z : ℤ, IsCoprime x y → IsCoprime x z → IsCoprime y z →
    (Int.gcd (Int.gcd x y) z : ℤ) = 1 := by
  intro x y z hxy hxz hyz
  have h1 : (Int.gcd x y : ℤ) = 1 := by
    exact mod_cast Int.isCoprime_iff_gcd_eq_one.mp hxy
  rw [h1]
  have h2 : Int.gcd (1 : ℤ) z = 1 := Int.gcd_one_left z
  exact_mod_cast h2

private theorem prod_island :
    ∀ u v w : ℕ, u ≠ 0 → v ≠ 0 → w ≠ 0 →
    ((u : ℤ) * v * w = -1 ∨ (u : ℤ) * v * w = 0 ∨ (u : ℤ) * v * w = 1) →
    u = 1 ∧ v = 1 ∧ w = 1 := by
  intro u v w hu hv hw h
  rcases h with h | h | h
  · exfalso
    have h1 : ((u : ℤ) * v * w) ≥ 0 := by positivity
    linarith
  · exfalso
    have h1 : u * v * w ≠ 0 := by
      intro hcon
      rcases Nat.mul_eq_zero.mp hcon with hz | hz
      · rcases Nat.mul_eq_zero.mp hz with ha | hb
        · exact hu ha
        · exact hv hb
      · exact hw hz
    have h2 : ((u : ℤ) * v * w) ≥ 1 := by
      exact_mod_cast Nat.pos_of_ne_zero h1
    linarith
  · have h1 : (u * v * w : ℕ) = 1 := by
      exact_mod_cast h
    have hu1 : u = 1 := by
      apply Nat.dvd_one.mp
      rw [← h1]
      exact ⟨v * w, by ring⟩
    have hv1 : v = 1 := by
      apply Nat.dvd_one.mp
      rw [← h1]
      exact ⟨u * w, by ring⟩
    have hw1 : w = 1 := by
      apply Nat.dvd_one.mp
      rw [← h1]
      exact ⟨u * v, by ring⟩
    exact ⟨hu1, hv1, hw1⟩

/-- Poonen's classification (the single live wall): x^5 + y^5 = z^3 has no
nontrivial primitive solutions (Acta Arithmetica 86 (1998), section 4,
https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8631.pdf). -/
def H1 : Prop := ∀ x y z : ℤ,
    (Int.gcd (Int.gcd x y) z : ℤ) = 1 → x ^ 5 + y ^ 5 = z ^ 3 →
    (x * y * z = -1 ∨ x * y * z = 0 ∨ x * y * z = 1)

/-- Proved island: pairwise coprimality over Z descends to gcd(x,y,z) = 1. -/
def H2 : Prop := ∀ x y z : ℤ, IsCoprime x y → IsCoprime x z → IsCoprime y z →
    (Int.gcd (Int.gcd x y) z : ℤ) = 1

/-- Proved island: a positive integer triple with product in {-1,0,1}
is (1,1,1). -/
def H3 : Prop := ∀ u v w : ℕ, u ≠ 0 → v ≠ 0 → w ≠ 0 →
    ((u : ℤ) * v * w = -1 ∨ (u : ℤ) * v * w = 0 ∨ (u : ℤ) * v * w = 1) →
    u = 1 ∧ v = 1 ∧ w = 1

theorem main : H1 → H2 → H3 →
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1.H2 := by
  intro hpoonen hgcd3 hprod u v w hu hv hw hcruv heq
  have hvw : IsCoprime (v : ℤ) (w : ℤ) := (coprime_wv hcruv heq).symm.isCoprime
  have huw : IsCoprime (u : ℤ) (w : ℤ) := (coprime_wu hcruv heq).symm.isCoprime
  have hneg : IsCoprime (u : ℤ) (-(v : ℤ)) := hcruv.isCoprime.neg_right
  have hnegw : IsCoprime (-(v : ℤ)) (w : ℤ) := hvw.neg_left
  have heqZ : (u : ℤ) ^ 5 + (-(v : ℤ)) ^ 5 = (w : ℤ) ^ 3 := by
    have heqZ' : (u : ℤ) ^ 5 = (v : ℤ) ^ 5 + (w : ℤ) ^ 3 := by exact_mod_cast heq
    linear_combination heqZ'
  have hprim : (Int.gcd (Int.gcd (u : ℤ) (-(v : ℤ))) (w : ℤ) : ℤ) = 1 :=
    hgcd3 (u : ℤ) (-(v : ℤ)) (w : ℤ) hneg huw hnegw
  have hprodz := hpoonen (u : ℤ) (-(v : ℤ)) (w : ℤ) hprim heqZ
  have hprod3 : ((u : ℤ) * v * w = -1 ∨ (u : ℤ) * v * w = 0 ∨ (u : ℤ) * v * w = 1) := by
    set P := ((u : ℤ) * v * w) with hP
    have hsign : (u : ℤ) * (-(v : ℤ)) * (w : ℤ) = -P := by
      dsimp [P]
      ring
    rcases hprodz with h1 | h2 | h3
    · refine (Or.inr (Or.inr ?_))
      rw [hsign] at h1
      linarith
    · refine (Or.inr (Or.inl ?_))
      rw [hsign] at h2
      linarith
    · refine (Or.inl ?_)
      rw [hsign] at h3
      linarith
  obtain ⟨hu1, hv1, hw1⟩ := hprod u v w hu hv hw hprod3
  subst hu1
  subst hv1
  subst hw1
  have hcongr : (1 : ℕ) ^ 5 = (1 : ℕ) ^ 5 + (1 : ℕ) ^ 3 := heq
  norm_num at hcongr

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2
