import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H1_R1

/-! After cancelling the compulsory prime 607 or 991, the exact abundance gap and a least-prime sieve exclude all remaining primes below 3967 or 1783, respectively. The two cases retain both residual equations and separate the dyadic allocation of the removed prime. -/


/-! Removing the compulsory simple prime leaves a small exact abundance gap. -/
namespace Pool257
open Finset


theorem strip {a e p D s : ℕ} {R : Finset ℕ} (hp : p ∈ R)
    (h1 : p+1=32*s) (h2 : 131347*p = D*s) (hs : 0<s)
    (eqn : (2^a+1)*(257^e+1)*2^18*(∏ z ∈ R, (z+1))=2^(a+1)*257^e*131347*(∏ z ∈ R, z)) :
    (2^a+1)*(257^e+1)*2^23*(∏ z ∈ (R.erase p), (z+1)) = 2^(a+1)*257^e*D*(∏ z ∈ (R.erase p), z) := by
  have one : (∏ z ∈ R, (z+1)) = (p+1)*(∏ z ∈ (R.erase p), (z+1)) := (Finset.mul_prod_erase _ _ hp).symm
  have two : (∏ z ∈ R, z) = p*(∏ z ∈ (R.erase p), z) := (Finset.mul_prod_erase _ _ hp).symm
  rw [one,two,h1] at eqn
  apply Nat.eq_of_mul_eq_mul_left hs
  calc
    s*((2^a+1)*(257^e+1)*2^23*(∏ z ∈ (R.erase p), (z+1))) =
      (2^a+1)*(257^e+1)*2^18*(32*s*(∏ z ∈ (R.erase p), (z+1))) := by ring
    _ = 2^(a+1)*257^e*131347*(p*(∏ z ∈ (R.erase p), z)) := eqn
    _ = 2^(a+1)*257^e*(131347*p)*(∏ z ∈ (R.erase p), z) := by ring
    _ = s*(2^(a+1)*257^e*D*(∏ z ∈ (R.erase p), z)) := by rw [h2]; ring

theorem gap {a e D : ℕ} {T : Finset ℕ} (hpos : ∀ r ∈ T, 0<r)
    (eqn : (2^a+1)*(257^e+1)*2^23*(∏ z ∈ T, (z+1)) = 2^(a+1)*257^e*D*(∏ z ∈ T, z)) :
    ∀ r ∈ T, 4194304*(r+1)<D*r := by
  intro r hr
  have one : (∏ z ∈ T, (z+1)) = (r+1)*(∏ z ∈ (T.erase r), (z+1)) := (Finset.mul_prod_erase _ _ hr).symm
  have two : (∏ z ∈ T, z) = r*(∏ z ∈ (T.erase r), z) := (Finset.mul_prod_erase _ _ hr).symm
  have le : (∏ z ∈ (T.erase r), z) ≤ (∏ z ∈ (T.erase r), (z+1)) :=
    Finset.prod_le_prod' (fun x _ => Nat.le_succ x)
  have pos : 0<(∏ z ∈ (T.erase r), z) := Finset.prod_pos (fun x hx => hpos x (Finset.mem_of_mem_erase hx))
  rw [one,two,Nat.pow_succ 2 a] at eqn
  have posA : 0 < 2^a*257^e := by positivity
  have ab : 2^a*257^e < (2^a+1)*(257^e+1) := by
    calc
      _ ≤ (2^a+1)*257^e := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.succ_pos _)
  have h : 2^a*257^e*2^23*(r+1)*(∏ z ∈ (T.erase r), z) <
      2^(a+1)*257^e*D*r*(∏ z ∈ (T.erase r), z) := by
    calc
      _ < (2^a+1)*(257^e+1)*2^23*(r+1)*(∏ z ∈ (T.erase r), z) := by gcongr
      _ ≤ (2^a+1)*(257^e+1)*2^23*(r+1)*(∏ z ∈ (T.erase r), (z+1)) := by gcongr
      _ = _ := by rw [Nat.pow_succ 2 a]; linear_combination eqn
  let K := 2*(2^a*257^e)*(∏ z ∈ (T.erase r), z)
  have idL : K*(4194304*(r+1)) = 2^a*257^e*2^23*(r+1)*(∏ z ∈ (T.erase r), z) := by
    dsimp [K]
    ring
  have idR : K*(D*r) = 2^(a+1)*257^e*D*r*(∏ z ∈ (T.erase r), z) := by
    rw [Nat.pow_succ 2 a]
    dsimp [K]
    ring
  have hh : K*(4194304*(r+1)) < K*(D*r) := by rw [idL,idR]; exact h
  by_contra! bad
  exact (not_lt_of_ge (Nat.mul_le_mul_left K bad)) hh

theorem min_dvd {a e D : ℕ} {T : Finset ℕ} (P : ∀ t ∈ T,t.Prime)
    (eqn : (2^a+1)*(257^e+1)*2^23*(∏ z ∈ T, (z+1)) = 2^(a+1)*257^e*D*(∏ z ∈ T, z))
    {r : ℕ} (hr : r ∈ T) (lt : 3<r) (least : ∀ t ∈ T,r≤t) :
    r+1 ∣ 2^(a+1)*257^e*D := by
  have co : Nat.Coprime (r+1) ((∏ z ∈ T, z)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro t ht
    apply ((P t ht).coprime_iff_not_dvd.mpr ?_).symm
    intro d
    have tr := least t ht
    have tb := Nat.le_of_dvd (Nat.succ_pos _) d
    have eq : t=r ∨ t=r+1 := by omega
    rcases eq with rfl | rfl
    · have one : t ∣ 1 := (Nat.dvd_add_right (dvd_refl t)).mp d
      have := Nat.le_of_dvd (by decide : 0<1) one
      omega
    · have ro := (Nat.Prime.odd_of_ne_two (P r hr) (by omega))
      have te := (Nat.Prime.odd_of_ne_two (P (r+1) ht) (by omega))
      simp only [Nat.odd_iff] at ro te
      omega
  have d : r+1 ∣ (∏ z ∈ T, (z+1)) := Finset.dvd_prod_of_mem (fun t => t+1) hr
  have lhs := d.mul_left ((2^a+1)*(257^e+1)*2^23)
  rw [eqn] at lhs
  exact co.dvd_of_dvd_mul_right lhs


theorem obstruction {a e D r : ℕ} (divide : r+1 ∣ 2^(a+1)*257^e*D)
    (dv : ((r+1)/Nat.gcd (r+1) (2^14*257^2)) ∣ r+1) (co2 : Nat.Coprime (((r+1)/Nat.gcd (r+1) (2^14*257^2))) 2)
    (co257 : Nat.Coprime (((r+1)/Nat.gcd (r+1) (2^14*257^2))) 257) (bad : ¬ ((r+1)/Nat.gcd (r+1) (2^14*257^2)) ∣ D) : False := by
  apply bad
  exact ((co2.pow_right (a+1)).mul_right (co257.pow_right e)).dvd_of_dvd_mul_left (dv.trans divide)

end Pool257

namespace Pool257


theorem sieve_blocks (P : ℕ → Prop) (h : ∀ q : Fin 32, ∀ y : Fin 256, P (q.val*256+y.val)) :
    ∀ x : Fin 8192, P x.val := by
  intro x
  have hx := x.isLt
  have hh := h ⟨x.val/256, by omega⟩ ⟨x.val%256, Nat.mod_lt _ (by decide)⟩
  exact (show x.val/256*256+x.val%256=x.val by omega) ▸ hh

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_0 : ∀ y : Fin 256, 4194304*((0*256+y.val)+1)<4196191*(0*256+y.val) → ((((0*256+y.val)+1)/Nat.gcd ((0*256+y.val)+1) (2^14*257^2)) ∣ (0*256+y.val)+1 ∧ Nat.Coprime ((((0*256+y.val)+1)/Nat.gcd ((0*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((0*256+y.val)+1)/Nat.gcd ((0*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((0*256+y.val)+1)/Nat.gcd ((0*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (0*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (0*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_1 : ∀ y : Fin 256, 4194304*((1*256+y.val)+1)<4196191*(1*256+y.val) → ((((1*256+y.val)+1)/Nat.gcd ((1*256+y.val)+1) (2^14*257^2)) ∣ (1*256+y.val)+1 ∧ Nat.Coprime ((((1*256+y.val)+1)/Nat.gcd ((1*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((1*256+y.val)+1)/Nat.gcd ((1*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((1*256+y.val)+1)/Nat.gcd ((1*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (1*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (1*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_2 : ∀ y : Fin 256, 4194304*((2*256+y.val)+1)<4196191*(2*256+y.val) → ((((2*256+y.val)+1)/Nat.gcd ((2*256+y.val)+1) (2^14*257^2)) ∣ (2*256+y.val)+1 ∧ Nat.Coprime ((((2*256+y.val)+1)/Nat.gcd ((2*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((2*256+y.val)+1)/Nat.gcd ((2*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((2*256+y.val)+1)/Nat.gcd ((2*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (2*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (2*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_3 : ∀ y : Fin 256, 4194304*((3*256+y.val)+1)<4196191*(3*256+y.val) → ((((3*256+y.val)+1)/Nat.gcd ((3*256+y.val)+1) (2^14*257^2)) ∣ (3*256+y.val)+1 ∧ Nat.Coprime ((((3*256+y.val)+1)/Nat.gcd ((3*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((3*256+y.val)+1)/Nat.gcd ((3*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((3*256+y.val)+1)/Nat.gcd ((3*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (3*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (3*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_4 : ∀ y : Fin 256, 4194304*((4*256+y.val)+1)<4196191*(4*256+y.val) → ((((4*256+y.val)+1)/Nat.gcd ((4*256+y.val)+1) (2^14*257^2)) ∣ (4*256+y.val)+1 ∧ Nat.Coprime ((((4*256+y.val)+1)/Nat.gcd ((4*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((4*256+y.val)+1)/Nat.gcd ((4*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((4*256+y.val)+1)/Nat.gcd ((4*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (4*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (4*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_5 : ∀ y : Fin 256, 4194304*((5*256+y.val)+1)<4196191*(5*256+y.val) → ((((5*256+y.val)+1)/Nat.gcd ((5*256+y.val)+1) (2^14*257^2)) ∣ (5*256+y.val)+1 ∧ Nat.Coprime ((((5*256+y.val)+1)/Nat.gcd ((5*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((5*256+y.val)+1)/Nat.gcd ((5*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((5*256+y.val)+1)/Nat.gcd ((5*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (5*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (5*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_6 : ∀ y : Fin 256, 4194304*((6*256+y.val)+1)<4196191*(6*256+y.val) → ((((6*256+y.val)+1)/Nat.gcd ((6*256+y.val)+1) (2^14*257^2)) ∣ (6*256+y.val)+1 ∧ Nat.Coprime ((((6*256+y.val)+1)/Nat.gcd ((6*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((6*256+y.val)+1)/Nat.gcd ((6*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((6*256+y.val)+1)/Nat.gcd ((6*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (6*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (6*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_7 : ∀ y : Fin 256, 4194304*((7*256+y.val)+1)<4196191*(7*256+y.val) → ((((7*256+y.val)+1)/Nat.gcd ((7*256+y.val)+1) (2^14*257^2)) ∣ (7*256+y.val)+1 ∧ Nat.Coprime ((((7*256+y.val)+1)/Nat.gcd ((7*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((7*256+y.val)+1)/Nat.gcd ((7*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((7*256+y.val)+1)/Nat.gcd ((7*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (7*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (7*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_8 : ∀ y : Fin 256, 4194304*((8*256+y.val)+1)<4196191*(8*256+y.val) → ((((8*256+y.val)+1)/Nat.gcd ((8*256+y.val)+1) (2^14*257^2)) ∣ (8*256+y.val)+1 ∧ Nat.Coprime ((((8*256+y.val)+1)/Nat.gcd ((8*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((8*256+y.val)+1)/Nat.gcd ((8*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((8*256+y.val)+1)/Nat.gcd ((8*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (8*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (8*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_9 : ∀ y : Fin 256, 4194304*((9*256+y.val)+1)<4196191*(9*256+y.val) → ((((9*256+y.val)+1)/Nat.gcd ((9*256+y.val)+1) (2^14*257^2)) ∣ (9*256+y.val)+1 ∧ Nat.Coprime ((((9*256+y.val)+1)/Nat.gcd ((9*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((9*256+y.val)+1)/Nat.gcd ((9*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((9*256+y.val)+1)/Nat.gcd ((9*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (9*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (9*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_10 : ∀ y : Fin 256, 4194304*((10*256+y.val)+1)<4196191*(10*256+y.val) → ((((10*256+y.val)+1)/Nat.gcd ((10*256+y.val)+1) (2^14*257^2)) ∣ (10*256+y.val)+1 ∧ Nat.Coprime ((((10*256+y.val)+1)/Nat.gcd ((10*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((10*256+y.val)+1)/Nat.gcd ((10*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((10*256+y.val)+1)/Nat.gcd ((10*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (10*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (10*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_11 : ∀ y : Fin 256, 4194304*((11*256+y.val)+1)<4196191*(11*256+y.val) → ((((11*256+y.val)+1)/Nat.gcd ((11*256+y.val)+1) (2^14*257^2)) ∣ (11*256+y.val)+1 ∧ Nat.Coprime ((((11*256+y.val)+1)/Nat.gcd ((11*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((11*256+y.val)+1)/Nat.gcd ((11*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((11*256+y.val)+1)/Nat.gcd ((11*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (11*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (11*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_12 : ∀ y : Fin 256, 4194304*((12*256+y.val)+1)<4196191*(12*256+y.val) → ((((12*256+y.val)+1)/Nat.gcd ((12*256+y.val)+1) (2^14*257^2)) ∣ (12*256+y.val)+1 ∧ Nat.Coprime ((((12*256+y.val)+1)/Nat.gcd ((12*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((12*256+y.val)+1)/Nat.gcd ((12*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((12*256+y.val)+1)/Nat.gcd ((12*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (12*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (12*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_13 : ∀ y : Fin 256, 4194304*((13*256+y.val)+1)<4196191*(13*256+y.val) → ((((13*256+y.val)+1)/Nat.gcd ((13*256+y.val)+1) (2^14*257^2)) ∣ (13*256+y.val)+1 ∧ Nat.Coprime ((((13*256+y.val)+1)/Nat.gcd ((13*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((13*256+y.val)+1)/Nat.gcd ((13*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((13*256+y.val)+1)/Nat.gcd ((13*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (13*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (13*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_14 : ∀ y : Fin 256, 4194304*((14*256+y.val)+1)<4196191*(14*256+y.val) → ((((14*256+y.val)+1)/Nat.gcd ((14*256+y.val)+1) (2^14*257^2)) ∣ (14*256+y.val)+1 ∧ Nat.Coprime ((((14*256+y.val)+1)/Nat.gcd ((14*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((14*256+y.val)+1)/Nat.gcd ((14*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((14*256+y.val)+1)/Nat.gcd ((14*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (14*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (14*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_15 : ∀ y : Fin 256, 4194304*((15*256+y.val)+1)<4196191*(15*256+y.val) → ((((15*256+y.val)+1)/Nat.gcd ((15*256+y.val)+1) (2^14*257^2)) ∣ (15*256+y.val)+1 ∧ Nat.Coprime ((((15*256+y.val)+1)/Nat.gcd ((15*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((15*256+y.val)+1)/Nat.gcd ((15*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((15*256+y.val)+1)/Nat.gcd ((15*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (15*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (15*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_16 : ∀ y : Fin 256, 4194304*((16*256+y.val)+1)<4196191*(16*256+y.val) → ((((16*256+y.val)+1)/Nat.gcd ((16*256+y.val)+1) (2^14*257^2)) ∣ (16*256+y.val)+1 ∧ Nat.Coprime ((((16*256+y.val)+1)/Nat.gcd ((16*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((16*256+y.val)+1)/Nat.gcd ((16*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((16*256+y.val)+1)/Nat.gcd ((16*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (16*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (16*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_17 : ∀ y : Fin 256, 4194304*((17*256+y.val)+1)<4196191*(17*256+y.val) → ((((17*256+y.val)+1)/Nat.gcd ((17*256+y.val)+1) (2^14*257^2)) ∣ (17*256+y.val)+1 ∧ Nat.Coprime ((((17*256+y.val)+1)/Nat.gcd ((17*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((17*256+y.val)+1)/Nat.gcd ((17*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((17*256+y.val)+1)/Nat.gcd ((17*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (17*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (17*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_18 : ∀ y : Fin 256, 4194304*((18*256+y.val)+1)<4196191*(18*256+y.val) → ((((18*256+y.val)+1)/Nat.gcd ((18*256+y.val)+1) (2^14*257^2)) ∣ (18*256+y.val)+1 ∧ Nat.Coprime ((((18*256+y.val)+1)/Nat.gcd ((18*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((18*256+y.val)+1)/Nat.gcd ((18*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((18*256+y.val)+1)/Nat.gcd ((18*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (18*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (18*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_19 : ∀ y : Fin 256, 4194304*((19*256+y.val)+1)<4196191*(19*256+y.val) → ((((19*256+y.val)+1)/Nat.gcd ((19*256+y.val)+1) (2^14*257^2)) ∣ (19*256+y.val)+1 ∧ Nat.Coprime ((((19*256+y.val)+1)/Nat.gcd ((19*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((19*256+y.val)+1)/Nat.gcd ((19*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((19*256+y.val)+1)/Nat.gcd ((19*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (19*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (19*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_20 : ∀ y : Fin 256, 4194304*((20*256+y.val)+1)<4196191*(20*256+y.val) → ((((20*256+y.val)+1)/Nat.gcd ((20*256+y.val)+1) (2^14*257^2)) ∣ (20*256+y.val)+1 ∧ Nat.Coprime ((((20*256+y.val)+1)/Nat.gcd ((20*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((20*256+y.val)+1)/Nat.gcd ((20*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((20*256+y.val)+1)/Nat.gcd ((20*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (20*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (20*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_21 : ∀ y : Fin 256, 4194304*((21*256+y.val)+1)<4196191*(21*256+y.val) → ((((21*256+y.val)+1)/Nat.gcd ((21*256+y.val)+1) (2^14*257^2)) ∣ (21*256+y.val)+1 ∧ Nat.Coprime ((((21*256+y.val)+1)/Nat.gcd ((21*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((21*256+y.val)+1)/Nat.gcd ((21*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((21*256+y.val)+1)/Nat.gcd ((21*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (21*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (21*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_22 : ∀ y : Fin 256, 4194304*((22*256+y.val)+1)<4196191*(22*256+y.val) → ((((22*256+y.val)+1)/Nat.gcd ((22*256+y.val)+1) (2^14*257^2)) ∣ (22*256+y.val)+1 ∧ Nat.Coprime ((((22*256+y.val)+1)/Nat.gcd ((22*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((22*256+y.val)+1)/Nat.gcd ((22*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((22*256+y.val)+1)/Nat.gcd ((22*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (22*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (22*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_23 : ∀ y : Fin 256, 4194304*((23*256+y.val)+1)<4196191*(23*256+y.val) → ((((23*256+y.val)+1)/Nat.gcd ((23*256+y.val)+1) (2^14*257^2)) ∣ (23*256+y.val)+1 ∧ Nat.Coprime ((((23*256+y.val)+1)/Nat.gcd ((23*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((23*256+y.val)+1)/Nat.gcd ((23*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((23*256+y.val)+1)/Nat.gcd ((23*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (23*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (23*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_24 : ∀ y : Fin 256, 4194304*((24*256+y.val)+1)<4196191*(24*256+y.val) → ((((24*256+y.val)+1)/Nat.gcd ((24*256+y.val)+1) (2^14*257^2)) ∣ (24*256+y.val)+1 ∧ Nat.Coprime ((((24*256+y.val)+1)/Nat.gcd ((24*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((24*256+y.val)+1)/Nat.gcd ((24*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((24*256+y.val)+1)/Nat.gcd ((24*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (24*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (24*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_25 : ∀ y : Fin 256, 4194304*((25*256+y.val)+1)<4196191*(25*256+y.val) → ((((25*256+y.val)+1)/Nat.gcd ((25*256+y.val)+1) (2^14*257^2)) ∣ (25*256+y.val)+1 ∧ Nat.Coprime ((((25*256+y.val)+1)/Nat.gcd ((25*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((25*256+y.val)+1)/Nat.gcd ((25*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((25*256+y.val)+1)/Nat.gcd ((25*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (25*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (25*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_26 : ∀ y : Fin 256, 4194304*((26*256+y.val)+1)<4196191*(26*256+y.val) → ((((26*256+y.val)+1)/Nat.gcd ((26*256+y.val)+1) (2^14*257^2)) ∣ (26*256+y.val)+1 ∧ Nat.Coprime ((((26*256+y.val)+1)/Nat.gcd ((26*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((26*256+y.val)+1)/Nat.gcd ((26*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((26*256+y.val)+1)/Nat.gcd ((26*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (26*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (26*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_27 : ∀ y : Fin 256, 4194304*((27*256+y.val)+1)<4196191*(27*256+y.val) → ((((27*256+y.val)+1)/Nat.gcd ((27*256+y.val)+1) (2^14*257^2)) ∣ (27*256+y.val)+1 ∧ Nat.Coprime ((((27*256+y.val)+1)/Nat.gcd ((27*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((27*256+y.val)+1)/Nat.gcd ((27*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((27*256+y.val)+1)/Nat.gcd ((27*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (27*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (27*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_28 : ∀ y : Fin 256, 4194304*((28*256+y.val)+1)<4196191*(28*256+y.val) → ((((28*256+y.val)+1)/Nat.gcd ((28*256+y.val)+1) (2^14*257^2)) ∣ (28*256+y.val)+1 ∧ Nat.Coprime ((((28*256+y.val)+1)/Nat.gcd ((28*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((28*256+y.val)+1)/Nat.gcd ((28*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((28*256+y.val)+1)/Nat.gcd ((28*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (28*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (28*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_29 : ∀ y : Fin 256, 4194304*((29*256+y.val)+1)<4196191*(29*256+y.val) → ((((29*256+y.val)+1)/Nat.gcd ((29*256+y.val)+1) (2^14*257^2)) ∣ (29*256+y.val)+1 ∧ Nat.Coprime ((((29*256+y.val)+1)/Nat.gcd ((29*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((29*256+y.val)+1)/Nat.gcd ((29*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((29*256+y.val)+1)/Nat.gcd ((29*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (29*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (29*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_30 : ∀ y : Fin 256, 4194304*((30*256+y.val)+1)<4196191*(30*256+y.val) → ((((30*256+y.val)+1)/Nat.gcd ((30*256+y.val)+1) (2^14*257^2)) ∣ (30*256+y.val)+1 ∧ Nat.Coprime ((((30*256+y.val)+1)/Nat.gcd ((30*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((30*256+y.val)+1)/Nat.gcd ((30*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((30*256+y.val)+1)/Nat.gcd ((30*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (30*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (30*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk607_31 : ∀ y : Fin 256, 4194304*((31*256+y.val)+1)<4196191*(31*256+y.val) → ((((31*256+y.val)+1)/Nat.gcd ((31*256+y.val)+1) (2^14*257^2)) ∣ (31*256+y.val)+1 ∧ Nat.Coprime ((((31*256+y.val)+1)/Nat.gcd ((31*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((31*256+y.val)+1)/Nat.gcd ((31*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((31*256+y.val)+1)/Nat.gcd ((31*256+y.val)+1) (2^14*257^2)) ∣ 4196191) ∨ (31*256+y.val) ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime (31*256+y.val) := by decide +kernel

theorem table607 : ∀ x : Fin 8192, 4194304*(x.val+1)<4196191*x.val → (((x.val+1)/Nat.gcd (x.val+1) (2^14*257^2)) ∣ x.val+1 ∧ Nat.Coprime (((x.val+1)/Nat.gcd (x.val+1) (2^14*257^2))) 2 ∧ Nat.Coprime (((x.val+1)/Nat.gcd (x.val+1) (2^14*257^2))) 257 ∧ ¬ ((x.val+1)/Nat.gcd (x.val+1) (2^14*257^2)) ∣ 4196191) ∨ x.val ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime x.val := by
  apply sieve_blocks (fun z => 4194304*(z+1)<4196191*z → (((z+1)/Nat.gcd (z+1) (2^14*257^2)) ∣ z+1 ∧ Nat.Coprime (((z+1)/Nat.gcd (z+1) (2^14*257^2))) 2 ∧ Nat.Coprime (((z+1)/Nat.gcd (z+1) (2^14*257^2))) 257 ∧ ¬ ((z+1)/Nat.gcd (z+1) (2^14*257^2)) ∣ 4196191) ∨ z ∈ ([3967,4111,8191] : List ℕ) ∨ ¬ Nat.Prime z)
  intro q
  fin_cases q
  · exact chunk607_0
  · exact chunk607_1
  · exact chunk607_2
  · exact chunk607_3
  · exact chunk607_4
  · exact chunk607_5
  · exact chunk607_6
  · exact chunk607_7
  · exact chunk607_8
  · exact chunk607_9
  · exact chunk607_10
  · exact chunk607_11
  · exact chunk607_12
  · exact chunk607_13
  · exact chunk607_14
  · exact chunk607_15
  · exact chunk607_16
  · exact chunk607_17
  · exact chunk607_18
  · exact chunk607_19
  · exact chunk607_20
  · exact chunk607_21
  · exact chunk607_22
  · exact chunk607_23
  · exact chunk607_24
  · exact chunk607_25
  · exact chunk607_26
  · exact chunk607_27
  · exact chunk607_28
  · exact chunk607_29
  · exact chunk607_30
  · exact chunk607_31

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_0 : ∀ y : Fin 256, 4194304*((0*256+y.val)+1)<4198867*(0*256+y.val) → ((((0*256+y.val)+1)/Nat.gcd ((0*256+y.val)+1) (2^14*257^2)) ∣ (0*256+y.val)+1 ∧ Nat.Coprime ((((0*256+y.val)+1)/Nat.gcd ((0*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((0*256+y.val)+1)/Nat.gcd ((0*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((0*256+y.val)+1)/Nat.gcd ((0*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (0*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (0*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_1 : ∀ y : Fin 256, 4194304*((1*256+y.val)+1)<4198867*(1*256+y.val) → ((((1*256+y.val)+1)/Nat.gcd ((1*256+y.val)+1) (2^14*257^2)) ∣ (1*256+y.val)+1 ∧ Nat.Coprime ((((1*256+y.val)+1)/Nat.gcd ((1*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((1*256+y.val)+1)/Nat.gcd ((1*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((1*256+y.val)+1)/Nat.gcd ((1*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (1*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (1*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_2 : ∀ y : Fin 256, 4194304*((2*256+y.val)+1)<4198867*(2*256+y.val) → ((((2*256+y.val)+1)/Nat.gcd ((2*256+y.val)+1) (2^14*257^2)) ∣ (2*256+y.val)+1 ∧ Nat.Coprime ((((2*256+y.val)+1)/Nat.gcd ((2*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((2*256+y.val)+1)/Nat.gcd ((2*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((2*256+y.val)+1)/Nat.gcd ((2*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (2*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (2*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_3 : ∀ y : Fin 256, 4194304*((3*256+y.val)+1)<4198867*(3*256+y.val) → ((((3*256+y.val)+1)/Nat.gcd ((3*256+y.val)+1) (2^14*257^2)) ∣ (3*256+y.val)+1 ∧ Nat.Coprime ((((3*256+y.val)+1)/Nat.gcd ((3*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((3*256+y.val)+1)/Nat.gcd ((3*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((3*256+y.val)+1)/Nat.gcd ((3*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (3*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (3*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_4 : ∀ y : Fin 256, 4194304*((4*256+y.val)+1)<4198867*(4*256+y.val) → ((((4*256+y.val)+1)/Nat.gcd ((4*256+y.val)+1) (2^14*257^2)) ∣ (4*256+y.val)+1 ∧ Nat.Coprime ((((4*256+y.val)+1)/Nat.gcd ((4*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((4*256+y.val)+1)/Nat.gcd ((4*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((4*256+y.val)+1)/Nat.gcd ((4*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (4*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (4*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_5 : ∀ y : Fin 256, 4194304*((5*256+y.val)+1)<4198867*(5*256+y.val) → ((((5*256+y.val)+1)/Nat.gcd ((5*256+y.val)+1) (2^14*257^2)) ∣ (5*256+y.val)+1 ∧ Nat.Coprime ((((5*256+y.val)+1)/Nat.gcd ((5*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((5*256+y.val)+1)/Nat.gcd ((5*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((5*256+y.val)+1)/Nat.gcd ((5*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (5*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (5*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_6 : ∀ y : Fin 256, 4194304*((6*256+y.val)+1)<4198867*(6*256+y.val) → ((((6*256+y.val)+1)/Nat.gcd ((6*256+y.val)+1) (2^14*257^2)) ∣ (6*256+y.val)+1 ∧ Nat.Coprime ((((6*256+y.val)+1)/Nat.gcd ((6*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((6*256+y.val)+1)/Nat.gcd ((6*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((6*256+y.val)+1)/Nat.gcd ((6*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (6*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (6*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_7 : ∀ y : Fin 256, 4194304*((7*256+y.val)+1)<4198867*(7*256+y.val) → ((((7*256+y.val)+1)/Nat.gcd ((7*256+y.val)+1) (2^14*257^2)) ∣ (7*256+y.val)+1 ∧ Nat.Coprime ((((7*256+y.val)+1)/Nat.gcd ((7*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((7*256+y.val)+1)/Nat.gcd ((7*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((7*256+y.val)+1)/Nat.gcd ((7*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (7*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (7*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_8 : ∀ y : Fin 256, 4194304*((8*256+y.val)+1)<4198867*(8*256+y.val) → ((((8*256+y.val)+1)/Nat.gcd ((8*256+y.val)+1) (2^14*257^2)) ∣ (8*256+y.val)+1 ∧ Nat.Coprime ((((8*256+y.val)+1)/Nat.gcd ((8*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((8*256+y.val)+1)/Nat.gcd ((8*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((8*256+y.val)+1)/Nat.gcd ((8*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (8*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (8*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_9 : ∀ y : Fin 256, 4194304*((9*256+y.val)+1)<4198867*(9*256+y.val) → ((((9*256+y.val)+1)/Nat.gcd ((9*256+y.val)+1) (2^14*257^2)) ∣ (9*256+y.val)+1 ∧ Nat.Coprime ((((9*256+y.val)+1)/Nat.gcd ((9*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((9*256+y.val)+1)/Nat.gcd ((9*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((9*256+y.val)+1)/Nat.gcd ((9*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (9*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (9*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_10 : ∀ y : Fin 256, 4194304*((10*256+y.val)+1)<4198867*(10*256+y.val) → ((((10*256+y.val)+1)/Nat.gcd ((10*256+y.val)+1) (2^14*257^2)) ∣ (10*256+y.val)+1 ∧ Nat.Coprime ((((10*256+y.val)+1)/Nat.gcd ((10*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((10*256+y.val)+1)/Nat.gcd ((10*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((10*256+y.val)+1)/Nat.gcd ((10*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (10*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (10*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_11 : ∀ y : Fin 256, 4194304*((11*256+y.val)+1)<4198867*(11*256+y.val) → ((((11*256+y.val)+1)/Nat.gcd ((11*256+y.val)+1) (2^14*257^2)) ∣ (11*256+y.val)+1 ∧ Nat.Coprime ((((11*256+y.val)+1)/Nat.gcd ((11*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((11*256+y.val)+1)/Nat.gcd ((11*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((11*256+y.val)+1)/Nat.gcd ((11*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (11*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (11*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_12 : ∀ y : Fin 256, 4194304*((12*256+y.val)+1)<4198867*(12*256+y.val) → ((((12*256+y.val)+1)/Nat.gcd ((12*256+y.val)+1) (2^14*257^2)) ∣ (12*256+y.val)+1 ∧ Nat.Coprime ((((12*256+y.val)+1)/Nat.gcd ((12*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((12*256+y.val)+1)/Nat.gcd ((12*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((12*256+y.val)+1)/Nat.gcd ((12*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (12*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (12*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_13 : ∀ y : Fin 256, 4194304*((13*256+y.val)+1)<4198867*(13*256+y.val) → ((((13*256+y.val)+1)/Nat.gcd ((13*256+y.val)+1) (2^14*257^2)) ∣ (13*256+y.val)+1 ∧ Nat.Coprime ((((13*256+y.val)+1)/Nat.gcd ((13*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((13*256+y.val)+1)/Nat.gcd ((13*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((13*256+y.val)+1)/Nat.gcd ((13*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (13*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (13*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_14 : ∀ y : Fin 256, 4194304*((14*256+y.val)+1)<4198867*(14*256+y.val) → ((((14*256+y.val)+1)/Nat.gcd ((14*256+y.val)+1) (2^14*257^2)) ∣ (14*256+y.val)+1 ∧ Nat.Coprime ((((14*256+y.val)+1)/Nat.gcd ((14*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((14*256+y.val)+1)/Nat.gcd ((14*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((14*256+y.val)+1)/Nat.gcd ((14*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (14*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (14*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_15 : ∀ y : Fin 256, 4194304*((15*256+y.val)+1)<4198867*(15*256+y.val) → ((((15*256+y.val)+1)/Nat.gcd ((15*256+y.val)+1) (2^14*257^2)) ∣ (15*256+y.val)+1 ∧ Nat.Coprime ((((15*256+y.val)+1)/Nat.gcd ((15*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((15*256+y.val)+1)/Nat.gcd ((15*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((15*256+y.val)+1)/Nat.gcd ((15*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (15*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (15*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_16 : ∀ y : Fin 256, 4194304*((16*256+y.val)+1)<4198867*(16*256+y.val) → ((((16*256+y.val)+1)/Nat.gcd ((16*256+y.val)+1) (2^14*257^2)) ∣ (16*256+y.val)+1 ∧ Nat.Coprime ((((16*256+y.val)+1)/Nat.gcd ((16*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((16*256+y.val)+1)/Nat.gcd ((16*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((16*256+y.val)+1)/Nat.gcd ((16*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (16*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (16*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_17 : ∀ y : Fin 256, 4194304*((17*256+y.val)+1)<4198867*(17*256+y.val) → ((((17*256+y.val)+1)/Nat.gcd ((17*256+y.val)+1) (2^14*257^2)) ∣ (17*256+y.val)+1 ∧ Nat.Coprime ((((17*256+y.val)+1)/Nat.gcd ((17*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((17*256+y.val)+1)/Nat.gcd ((17*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((17*256+y.val)+1)/Nat.gcd ((17*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (17*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (17*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_18 : ∀ y : Fin 256, 4194304*((18*256+y.val)+1)<4198867*(18*256+y.val) → ((((18*256+y.val)+1)/Nat.gcd ((18*256+y.val)+1) (2^14*257^2)) ∣ (18*256+y.val)+1 ∧ Nat.Coprime ((((18*256+y.val)+1)/Nat.gcd ((18*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((18*256+y.val)+1)/Nat.gcd ((18*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((18*256+y.val)+1)/Nat.gcd ((18*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (18*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (18*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_19 : ∀ y : Fin 256, 4194304*((19*256+y.val)+1)<4198867*(19*256+y.val) → ((((19*256+y.val)+1)/Nat.gcd ((19*256+y.val)+1) (2^14*257^2)) ∣ (19*256+y.val)+1 ∧ Nat.Coprime ((((19*256+y.val)+1)/Nat.gcd ((19*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((19*256+y.val)+1)/Nat.gcd ((19*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((19*256+y.val)+1)/Nat.gcd ((19*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (19*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (19*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_20 : ∀ y : Fin 256, 4194304*((20*256+y.val)+1)<4198867*(20*256+y.val) → ((((20*256+y.val)+1)/Nat.gcd ((20*256+y.val)+1) (2^14*257^2)) ∣ (20*256+y.val)+1 ∧ Nat.Coprime ((((20*256+y.val)+1)/Nat.gcd ((20*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((20*256+y.val)+1)/Nat.gcd ((20*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((20*256+y.val)+1)/Nat.gcd ((20*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (20*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (20*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_21 : ∀ y : Fin 256, 4194304*((21*256+y.val)+1)<4198867*(21*256+y.val) → ((((21*256+y.val)+1)/Nat.gcd ((21*256+y.val)+1) (2^14*257^2)) ∣ (21*256+y.val)+1 ∧ Nat.Coprime ((((21*256+y.val)+1)/Nat.gcd ((21*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((21*256+y.val)+1)/Nat.gcd ((21*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((21*256+y.val)+1)/Nat.gcd ((21*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (21*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (21*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_22 : ∀ y : Fin 256, 4194304*((22*256+y.val)+1)<4198867*(22*256+y.val) → ((((22*256+y.val)+1)/Nat.gcd ((22*256+y.val)+1) (2^14*257^2)) ∣ (22*256+y.val)+1 ∧ Nat.Coprime ((((22*256+y.val)+1)/Nat.gcd ((22*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((22*256+y.val)+1)/Nat.gcd ((22*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((22*256+y.val)+1)/Nat.gcd ((22*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (22*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (22*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_23 : ∀ y : Fin 256, 4194304*((23*256+y.val)+1)<4198867*(23*256+y.val) → ((((23*256+y.val)+1)/Nat.gcd ((23*256+y.val)+1) (2^14*257^2)) ∣ (23*256+y.val)+1 ∧ Nat.Coprime ((((23*256+y.val)+1)/Nat.gcd ((23*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((23*256+y.val)+1)/Nat.gcd ((23*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((23*256+y.val)+1)/Nat.gcd ((23*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (23*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (23*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_24 : ∀ y : Fin 256, 4194304*((24*256+y.val)+1)<4198867*(24*256+y.val) → ((((24*256+y.val)+1)/Nat.gcd ((24*256+y.val)+1) (2^14*257^2)) ∣ (24*256+y.val)+1 ∧ Nat.Coprime ((((24*256+y.val)+1)/Nat.gcd ((24*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((24*256+y.val)+1)/Nat.gcd ((24*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((24*256+y.val)+1)/Nat.gcd ((24*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (24*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (24*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_25 : ∀ y : Fin 256, 4194304*((25*256+y.val)+1)<4198867*(25*256+y.val) → ((((25*256+y.val)+1)/Nat.gcd ((25*256+y.val)+1) (2^14*257^2)) ∣ (25*256+y.val)+1 ∧ Nat.Coprime ((((25*256+y.val)+1)/Nat.gcd ((25*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((25*256+y.val)+1)/Nat.gcd ((25*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((25*256+y.val)+1)/Nat.gcd ((25*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (25*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (25*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_26 : ∀ y : Fin 256, 4194304*((26*256+y.val)+1)<4198867*(26*256+y.val) → ((((26*256+y.val)+1)/Nat.gcd ((26*256+y.val)+1) (2^14*257^2)) ∣ (26*256+y.val)+1 ∧ Nat.Coprime ((((26*256+y.val)+1)/Nat.gcd ((26*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((26*256+y.val)+1)/Nat.gcd ((26*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((26*256+y.val)+1)/Nat.gcd ((26*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (26*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (26*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_27 : ∀ y : Fin 256, 4194304*((27*256+y.val)+1)<4198867*(27*256+y.val) → ((((27*256+y.val)+1)/Nat.gcd ((27*256+y.val)+1) (2^14*257^2)) ∣ (27*256+y.val)+1 ∧ Nat.Coprime ((((27*256+y.val)+1)/Nat.gcd ((27*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((27*256+y.val)+1)/Nat.gcd ((27*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((27*256+y.val)+1)/Nat.gcd ((27*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (27*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (27*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_28 : ∀ y : Fin 256, 4194304*((28*256+y.val)+1)<4198867*(28*256+y.val) → ((((28*256+y.val)+1)/Nat.gcd ((28*256+y.val)+1) (2^14*257^2)) ∣ (28*256+y.val)+1 ∧ Nat.Coprime ((((28*256+y.val)+1)/Nat.gcd ((28*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((28*256+y.val)+1)/Nat.gcd ((28*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((28*256+y.val)+1)/Nat.gcd ((28*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (28*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (28*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_29 : ∀ y : Fin 256, 4194304*((29*256+y.val)+1)<4198867*(29*256+y.val) → ((((29*256+y.val)+1)/Nat.gcd ((29*256+y.val)+1) (2^14*257^2)) ∣ (29*256+y.val)+1 ∧ Nat.Coprime ((((29*256+y.val)+1)/Nat.gcd ((29*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((29*256+y.val)+1)/Nat.gcd ((29*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((29*256+y.val)+1)/Nat.gcd ((29*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (29*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (29*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_30 : ∀ y : Fin 256, 4194304*((30*256+y.val)+1)<4198867*(30*256+y.val) → ((((30*256+y.val)+1)/Nat.gcd ((30*256+y.val)+1) (2^14*257^2)) ∣ (30*256+y.val)+1 ∧ Nat.Coprime ((((30*256+y.val)+1)/Nat.gcd ((30*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((30*256+y.val)+1)/Nat.gcd ((30*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((30*256+y.val)+1)/Nat.gcd ((30*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (30*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (30*256+y.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem chunk991_31 : ∀ y : Fin 256, 4194304*((31*256+y.val)+1)<4198867*(31*256+y.val) → ((((31*256+y.val)+1)/Nat.gcd ((31*256+y.val)+1) (2^14*257^2)) ∣ (31*256+y.val)+1 ∧ Nat.Coprime ((((31*256+y.val)+1)/Nat.gcd ((31*256+y.val)+1) (2^14*257^2))) 2 ∧ Nat.Coprime ((((31*256+y.val)+1)/Nat.gcd ((31*256+y.val)+1) (2^14*257^2))) 257 ∧ ¬ (((31*256+y.val)+1)/Nat.gcd ((31*256+y.val)+1) (2^14*257^2)) ∣ 4198867) ∨ (31*256+y.val) ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime (31*256+y.val) := by decide +kernel

theorem table991 : ∀ x : Fin 8192, 4194304*(x.val+1)<4198867*x.val → (((x.val+1)/Nat.gcd (x.val+1) (2^14*257^2)) ∣ x.val+1 ∧ Nat.Coprime (((x.val+1)/Nat.gcd (x.val+1) (2^14*257^2))) 2 ∧ Nat.Coprime (((x.val+1)/Nat.gcd (x.val+1) (2^14*257^2))) 257 ∧ ¬ ((x.val+1)/Nat.gcd (x.val+1) (2^14*257^2)) ∣ 4198867) ∨ x.val ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime x.val := by
  apply sieve_blocks (fun z => 4194304*(z+1)<4198867*z → (((z+1)/Nat.gcd (z+1) (2^14*257^2)) ∣ z+1 ∧ Nat.Coprime (((z+1)/Nat.gcd (z+1) (2^14*257^2))) 2 ∧ Nat.Coprime (((z+1)/Nat.gcd (z+1) (2^14*257^2))) 257 ∧ ¬ ((z+1)/Nat.gcd (z+1) (2^14*257^2)) ∣ 4198867) ∨ z ∈ ([1783,4111,7927,8191] : List ℕ) ∨ ¬ Nat.Prime z)
  intro q
  fin_cases q
  · exact chunk991_0
  · exact chunk991_1
  · exact chunk991_2
  · exact chunk991_3
  · exact chunk991_4
  · exact chunk991_5
  · exact chunk991_6
  · exact chunk991_7
  · exact chunk991_8
  · exact chunk991_9
  · exact chunk991_10
  · exact chunk991_11
  · exact chunk991_12
  · exact chunk991_13
  · exact chunk991_14
  · exact chunk991_15
  · exact chunk991_16
  · exact chunk991_17
  · exact chunk991_18
  · exact chunk991_19
  · exact chunk991_20
  · exact chunk991_21
  · exact chunk991_22
  · exact chunk991_23
  · exact chunk991_24
  · exact chunk991_25
  · exact chunk991_26
  · exact chunk991_27
  · exact chunk991_28
  · exact chunk991_29
  · exact chunk991_30
  · exact chunk991_31

theorem classify {a e D : ℕ} {T : Finset ℕ} {L : List ℕ} (P : ∀ t ∈ T,t.Prime)
    (eqn : (2^a+1)*(257^e+1)*2^23*(∏ z ∈ T, (z+1)) = 2^(a+1)*257^e*D*(∏ z ∈ T, z))
    (lo : ∀ t ∈ T, 3<t) (tab : ∀ x : Fin 8192,4194304*(x.val+1)<D*x.val →
      (((x.val+1)/Nat.gcd (x.val+1) (2^14*257^2)) ∣ x.val+1 ∧ Nat.Coprime (((x.val+1)/Nat.gcd (x.val+1) (2^14*257^2))) 2 ∧ Nat.Coprime (((x.val+1)/Nat.gcd (x.val+1) (2^14*257^2))) 257 ∧ ¬ ((x.val+1)/Nat.gcd (x.val+1) (2^14*257^2)) ∣ D) ∨ x.val ∈ L ∨ ¬ x.val.Prime)
    {r : ℕ} (hr : r ∈ T) (least : ∀ t ∈ T,r≤t) (small : r<8192) : r ∈ L := by
  have g := gap (fun t ht => (P t ht).pos) eqn r hr
  rcases tab ⟨r,small⟩ g with bad | good | nonprime
  · obtain ⟨dv,c,d,b⟩ := bad
    exact (obstruction (min_dvd P eqn hr (lo r hr) least) dv c d b).elim
  · exact good
  · exact (nonprime (P r hr)).elim

end Pool257


namespace Pool257
open Finset

theorem sum_drop {T : Finset ℕ} {p : ℕ} (zero : (p+1).factorization 257 = 0) :
    (∑ r∈T.erase p,(r+1).factorization 257) = ∑ r∈T,(r+1).factorization 257 := by
  by_cases h : p∈T
  · simpa [zero] using (Finset.add_sum_erase T (fun r : ℕ => (r+1).factorization 257) h)
  · rw [Finset.erase_eq_of_notMem h]

theorem bridge {p D lower s : ℕ} {L : List ℕ}
    (factor : p+1=32*s) (cancel : 131347*p=D*s) (hs : 0<s)
    (notSupply : ¬257∣p+1) (le8192 : lower≤8192) (lows : ∀ x∈L, lower≤x)
    (tab : ∀ x : Fin 8192,4194304*(x.val+1)<D*x.val →
      (((x.val+1)/Nat.gcd (x.val+1) (2^14*257^2)) ∣ x.val+1 ∧ Nat.Coprime (((x.val+1)/Nat.gcd (x.val+1) (2^14*257^2))) 2 ∧ Nat.Coprime (((x.val+1)/Nat.gcd (x.val+1) (2^14*257^2))) 257 ∧ ¬ ((x.val+1)/Nat.gcd (x.val+1) (2^14*257^2)) ∣ D) ∨ x.val∈L ∨ ¬x.val.Prime)
    (H : (∃ C : ℕ, ∀ (a e i j : ℕ) (T W : Finset ℕ) (b : Bool),
    a%16=8 → W⊆T → 488≤a → ¬257∣a → (∀ k : ℕ, k.Prime → k∣a/8 → 61≤k) →
    0<e → 1024∣e → 8*j≤a → e=1+∑ r∈T,(r+1).factorization 257 → 178≤j →
    (∀ r∈T, lower≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) →
    (∀ r∈T, (∀ t∈T,r≤t) → r<8192 → r∈L) →
    j=1+∑ r∈W,(r+1).factorization 257 →
    (2^a+1)*(257^e+1)*2^23*(∏ z ∈ T, (z+1)) = 2^(a+1)*257^e*D*(∏ z ∈ T, z) →
    (∃ u v : ℕ, (u,v)∈([(0,1),(5,19),(8,223),(5,31),(13,19*223),(10,19*31),(13,223*31),(18,131347)] : List (ℕ × ℕ)) ∧
      (2^a+1)*2^u*(if b then p+1 else 1)*(∏ z ∈ W, (z+1)) =
        2^i*257^j*v*(if b then p else 1)*(∏ z ∈ W, z)) →
    (W.filter (fun r => 257∣r+1)).card≤C)) :
    ∃ C : ℕ, ∀ (a e i j : ℕ) (R U : Finset ℕ),
    a%16=8 → U⊆R → 488≤a → ¬257∣a → (∀ k : ℕ, k.Prime → k∣a/8 → 61≤k) →
    0<e → 1024∣e → 8*j≤a → e=1+∑ r∈R,(r+1).factorization 257 → 178≤j →
    p∈R → (∀ r∈R,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) →
    j=1+∑ r∈U,(r+1).factorization 257 →
    (2^a+1)*(257^e+1)*2^18*(∏ z ∈ R, (z+1))=2^(a+1)*257^e*131347*(∏ z ∈ R, z) →
    (∃ u v : ℕ,(u,v)∈([(0,1),(5,19),(8,223),(5,31),(13,19*223),(10,19*31),(13,223*31),(18,131347)] : List (ℕ × ℕ)) ∧ (2^a+1)*2^u*(∏ z ∈ U, (z+1))=2^i*257^j*v*(∏ z ∈ U, z)) →
    (U.filter (fun r => 257∣r+1)).card≤C := by
  classical
  obtain ⟨C,cb⟩ := H
  refine ⟨C,?_⟩
  intro a e i j R U ha sub big no257 factors pos divisible jle esum jbig hp good jsum eqn alloc
  let T := R.erase p
  let W := U.erase p
  have zero := Nat.factorization_eq_zero_of_not_dvd notSupply
  have eT : e=1+∑ r∈T,(r+1).factorization 257 := by simpa only [T,sum_drop zero] using esum
  have jW : j=1+∑ r∈W,(r+1).factorization 257 := by simpa only [W,sum_drop zero] using jsum
  have WT : W⊆T := fun r hr => Finset.mem_erase.mpr
    ⟨(Finset.mem_erase.mp hr).1,sub (Finset.mem_of_mem_erase hr)⟩
  have d := strip hp factor cancel hs eqn
  have PP : ∀ x∈T, x.Prime := fun x hx => (good x (Finset.mem_of_mem_erase hx)).2.1
  have above : ∀ x∈T, 3<x := fun x hx => by
    have := (good x (Finset.mem_of_mem_erase hx)).1; omega
  have window : ∀ r∈T, (∀ t∈T,r≤t) → r<8192 → r∈L :=
    fun _ hr least sm => classify PP d above tab hr least sm
  have bound : ∀ x∈T, lower≤x := by
    intro x hx
    have ne : T.Nonempty := ⟨x,hx⟩
    let z := T.min' ne
    have hz : z∈T := Finset.min'_mem _ _
    have minz : ∀ t∈T,z≤t := fun t ht => Finset.min'_le _ _ ht
    by_cases small : z<8192
    · exact le_trans (lows z (window z hz minz small)) (minz x hx)
    · exact le_trans le8192 (le_trans (by omega : 8192≤z) (minz x hx))
  have data : ∀ x∈T, lower≤x ∧ x.Prime ∧ ¬3∣x+1 ∧ ¬5∣x+1 ∧ ¬7∣x+1 :=
    fun x hx => ⟨bound x hx,(good x (Finset.mem_of_mem_erase hx)).2⟩
  have filt : W.filter (fun r => 257∣r+1) = U.filter (fun r => 257∣r+1) := by
    ext r
    simp only [W,Finset.mem_filter,Finset.mem_erase]
    constructor
    · exact fun h => ⟨h.1.2,h.2⟩
    · exact fun h => ⟨⟨fun eq => notSupply (eq ▸ h.2),h.1⟩,h.2⟩
  rw [← filt]
  apply cb a e i j T W (decide (p∈U)) ha WT big no257 factors pos divisible jle eT jbig data window jW d
  obtain ⟨u,v,uv,eqU⟩ := alloc
  refine ⟨u,v,uv,?_⟩
  by_cases h : p∈U
  · have l : (∏ z ∈ U, (z+1)) = (p+1)*(∏ z ∈ W, (z+1)) := (Finset.mul_prod_erase _ _ h).symm
    have r : (∏ z ∈ U, z) = p*(∏ z ∈ W, z) := (Finset.mul_prod_erase _ _ h).symm
    rw [l,r] at eqU
    simpa [h,Nat.mul_assoc] using eqU
  · simpa [h,W,Finset.erase_eq_of_notMem h] using eqU

end Pool257

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H1_R1_H2_R1

/-- The remaining simple factors after cancelling 607 and its successor 32*19. -/
def H1 : Prop := ∃ C : ℕ, ∀ (a e i j : ℕ) (T W : Finset ℕ) (b : Bool),
    a%16=8 → W⊆T → 488≤a → ¬257∣a → (∀ k : ℕ, k.Prime → k∣a/8 → 61≤k) →
    0<e → 1024∣e → 8*j≤a → e=1+∑ r∈T,(r+1).factorization 257 → 178≤j →
    (∀ r∈T, 3967≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) →
    (∀ r∈T, (∀ t∈T,r≤t) → r<8192 → r∈([3967,4111,8191] : List ℕ)) →
    j=1+∑ r∈W,(r+1).factorization 257 →
    (2^a+1)*(257^e+1)*2^23*(∏ z ∈ T, (z+1)) = 2^(a+1)*257^e*4196191*(∏ z ∈ T, z) →
    (∃ u v : ℕ, (u,v)∈([(0,1),(5,19),(8,223),(5,31),(13,19*223),(10,19*31),(13,223*31),(18,131347)] : List (ℕ × ℕ)) ∧
      (2^a+1)*2^u*(if b then 607+1 else 1)*(∏ z ∈ W, (z+1)) =
        2^i*257^j*v*(if b then 607 else 1)*(∏ z ∈ W, z)) →
    (W.filter (fun r => 257∣r+1)).card≤C

/-- The remaining simple factors after cancelling 991 and its successor 32*31. -/
def H2 : Prop := ∃ C : ℕ, ∀ (a e i j : ℕ) (T W : Finset ℕ) (b : Bool),
    a%16=8 → W⊆T → 488≤a → ¬257∣a → (∀ k : ℕ, k.Prime → k∣a/8 → 61≤k) →
    0<e → 1024∣e → 8*j≤a → e=1+∑ r∈T,(r+1).factorization 257 → 178≤j →
    (∀ r∈T, 1783≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) →
    (∀ r∈T, (∀ t∈T,r≤t) → r<8192 → r∈([1783,4111,7927,8191] : List ℕ)) →
    j=1+∑ r∈W,(r+1).factorization 257 →
    (2^a+1)*(257^e+1)*2^23*(∏ z ∈ T, (z+1)) = 2^(a+1)*257^e*4198867*(∏ z ∈ T, z) →
    (∃ u v : ℕ, (u,v)∈([(0,1),(5,19),(8,223),(5,31),(13,19*223),(10,19*31),(13,223*31),(18,131347)] : List (ℕ × ℕ)) ∧
      (2^a+1)*2^u*(if b then 991+1 else 1)*(∏ z ∈ W, (z+1)) =
        2^i*257^j*v*(if b then 991 else 1)*(∏ z ∈ W, z)) →
    (W.filter (fun r => 257∣r+1)).card≤C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro ha hb
  obtain ⟨A,fa⟩ := Pool257.bridge (p:=607) (s:=19) (D:=4196191) (lower:=3967) (L:=([3967,4111,8191] : List ℕ)) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by intro x hx; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx; rcases hx with rfl | rfl | rfl <;> decide) Pool257.table607 ha
  obtain ⟨B,fb⟩ := Pool257.bridge (p:=991) (s:=31) (D:=4198867) (lower:=1783) (L:=([1783,4111,7927,8191] : List ℕ)) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by intro x hx; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> decide) Pool257.table991 hb
  refine ⟨max A B,?_⟩
  intro a e i j R U ha sub big no257 factors pos divisible jle esum jbig choice good jsum eqn alloc
  rcases choice with hp | hp
  · exact (fa a e i j R U ha sub big no257 factors pos divisible jle esum jbig hp.1 good jsum eqn alloc).trans (le_max_left _ _)
  · exact (fb a e i j R U ha sub big no257 factors pos divisible jle esum jbig hp.2 good jsum eqn alloc).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H1_R1_H2_R1
