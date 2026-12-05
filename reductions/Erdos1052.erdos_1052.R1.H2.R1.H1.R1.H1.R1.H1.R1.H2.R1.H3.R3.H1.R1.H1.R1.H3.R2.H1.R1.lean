import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2

/-! The parent step H1 keeps the odd supply 5770557 = 3² · 13 · 31 · 37 · 43 and allows every
prime above 43 except 137 and 547, including 47. Its dyadic least-prime walk is too large for one
proof file, so it is split by membership of three primes:
* H1: 47 is in the set. Removing it (48 = 2^4 · 3) spends a 3 and leaves supply 90405393.
* H2: 47 is not, 61 is. Removing 61 (62 = 2 · 31) spends 31 and leaves supply 11354967.
* H3: 47 and 61 are not, 103 is. Removing 103 (104 = 2^3 · 13) spends 13 and leaves 45720567.
* H4: none of 47, 61, 103 is in the set; the supply is unchanged.
Each case is a start state of the BudgetWalk engine (from the proof file
proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H1.R1.H4.lean by @kunyoungparkk)
with its own excluded primes.
`removeOne` below is @jaredsaintaubin's `removeLeast` from the parent reduction, copied under a new
name (it does not need the removed prime to be least).
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2_H1_R1
open Finset

/-- 47 lies in the set: after removing it the odd supply is 90405393. -/
def H1 : Prop :=
  ∀Q : Finset ℕ, (∀q∈Q,q.Prime ∧ 47<q ∧ q≠137 ∧ q≠547) →
    (∃a : ℕ,(∏q∈Q,(q+1))∣2^a*90405393*(∏q∈Q,q)) →
    2^28*(∏q∈Q,(q+1)) < 3*90405393*(∏q∈Q,q) →
    2^256*(3*90405393)*(∏q∈Q,q) ≤ (2^256+1)*(2^28)*(∏q∈Q,(q+1)) → False

/-- 47 is absent and 61 lies in the set: after removing 61 the odd supply is 11354967. -/
def H2 : Prop :=
  ∀Q : Finset ℕ, (∀q∈Q,q.Prime ∧ 43<q ∧ q≠47 ∧ q≠61 ∧ q≠137 ∧ q≠547) →
    (∃a : ℕ,(∏q∈Q,(q+1))∣2^a*11354967*(∏q∈Q,q)) →
    2^25*(∏q∈Q,(q+1)) < 3*11354967*(∏q∈Q,q) →
    2^256*(3*11354967)*(∏q∈Q,q) ≤ (2^256+1)*(2^25)*(∏q∈Q,(q+1)) → False

/-- 47 and 61 are absent and 103 lies in the set: after removing 103 the odd supply is 45720567. -/
def H3 : Prop :=
  ∀Q : Finset ℕ, (∀q∈Q,q.Prime ∧ 43<q ∧ q≠47 ∧ q≠61 ∧ q≠103 ∧ q≠137 ∧ q≠547) →
    (∃a : ℕ,(∏q∈Q,(q+1))∣2^a*45720567*(∏q∈Q,q)) →
    2^27*(∏q∈Q,(q+1)) < 3*45720567*(∏q∈Q,q) →
    2^256*(3*45720567)*(∏q∈Q,q) ≤ (2^256+1)*(2^27)*(∏q∈Q,(q+1)) → False

/-- None of 47, 61 and 103 lies in the set: the odd supply stays 5770557. -/
def H4 : Prop :=
  ∀Q : Finset ℕ, (∀q∈Q,q.Prime ∧ 43<q ∧ q≠47 ∧ q≠61 ∧ q≠103 ∧ q≠137 ∧ q≠547) →
    (∃a : ℕ,(∏q∈Q,(q+1))∣2^a*5770557*(∏q∈Q,q)) →
    2^24*(∏q∈Q,(q+1)) < 3*5770557*(∏q∈Q,q) →
    2^256*(3*5770557)*(∏q∈Q,q) ≤ (2^256+1)*(2^24)*(∏q∈Q,(q+1)) → False

private theorem removeOne {R : Finset ℕ} {K D p k d : ℕ} (nz : 0<K)
    (hp : p∈R) (div : d∣K) (eq : p+1=2^k*d)
    (ledger : ∃a : ℕ,(∏q∈R,(q+1))∣2^a*K*(∏q∈R,q))
    (below : D*(∏q∈R,(q+1)) < 3*K*(∏q∈R,q))
    (near : 2^256*(3*K)*(∏q∈R,q) ≤ (2^256+1)*D*(∏q∈R,(q+1))) :
    let Q:=R.erase p
    let u:=p*(K/d)
    let v:=D*2^k
    (∃a : ℕ,(∏q∈Q,(q+1))∣2^a*u*(∏q∈Q,q)) ∧
      v*(∏q∈Q,(q+1))<3*u*(∏q∈Q,q) ∧ 2^256*(3*u)*(∏q∈Q,q)≤(2^256+1)*v*(∏q∈Q,(q+1)) := by
  dsimp only
  have dp : 0<d := Nat.pos_of_dvd_of_pos div nz
  have mul := Nat.div_mul_cancel div
  have hsucc := mul_prod_erase R (fun q : ℕ=>q+1) hp
  have hprod := mul_prod_erase R (fun q : ℕ=>q) hp
  generalize hu : K/d=u at *
  refine ⟨?_,?_,?_⟩
  · obtain ⟨a,w,hw⟩ := ledger
    refine ⟨a,2^k*w,?_⟩
    apply Nat.eq_of_mul_eq_mul_left dp
    calc
      _ = 2^a*K*(∏q∈R,q) := by rw [←hprod,←mul]; ring
      _ = _ := hw.trans (by rw [←hsucc,eq]; ring)
  · apply (Nat.mul_lt_mul_left dp).mp
    calc
      _ = D*(∏q∈R,(q+1)) := by rw [←hsucc,eq]; ring
      _ < _ := below
      _ = _ := by rw [←hprod,←mul]; ring
  · apply (mul_le_mul_iff_right₀ dp).mp
    calc
      _ = 2^256*(3*K)*(∏q∈R,q) := by rw [←hprod,←mul]; ring
      _ ≤ _ := near
      _ = _ := by rw [←hsucc,eq]; ring

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2.H1 := by
  intro first second third fourth Q pr ledger below near
  by_cases h47 : 47∈Q
  · obtain ⟨lg,lo,hi⟩ := removeOne (by decide : 0<5770557) h47 (by decide : 3∣5770557)
      (by decide : 47+1=2^4*3) ledger below near
    have e1 : 47*(5770557/3) = 90405393 := by decide
    have e2 : (2:ℕ)^24*2^4 = 2^28 := by decide
    rw [e1] at lg lo hi
    rw [e2] at lo hi
    refine first _ (fun q hq => ?_) lg lo hi
    obtain ⟨ne,hq⟩ := mem_erase.mp hq
    obtain ⟨qp,q43,q137,q547⟩ := pr q hq
    refine ⟨qp,?_,q137,q547⟩
    by_contra! le
    interval_cases q
    all_goals first | exact absurd rfl ne | norm_num at qp
  by_cases h61 : 61∈Q
  · obtain ⟨lg,lo,hi⟩ := removeOne (by decide : 0<5770557) h61 (by decide : 31∣5770557)
      (by decide : 61+1=2^1*31) ledger below near
    have e1 : 61*(5770557/31) = 11354967 := by decide
    have e2 : (2:ℕ)^24*2^1 = 2^25 := by decide
    rw [e1] at lg lo hi
    rw [e2] at lo hi
    refine second _ (fun q hq => ?_) lg lo hi
    obtain ⟨ne,hq⟩ := mem_erase.mp hq
    obtain ⟨qp,q43,q137,q547⟩ := pr q hq
    exact ⟨qp,q43,fun e => h47 (e ▸ hq),ne,q137,q547⟩
  by_cases h103 : 103∈Q
  · obtain ⟨lg,lo,hi⟩ := removeOne (by decide : 0<5770557) h103 (by decide : 13∣5770557)
      (by decide : 103+1=2^3*13) ledger below near
    have e1 : 103*(5770557/13) = 45720567 := by decide
    have e2 : (2:ℕ)^24*2^3 = 2^27 := by decide
    rw [e1] at lg lo hi
    rw [e2] at lo hi
    refine third _ (fun q hq => ?_) lg lo hi
    obtain ⟨ne,hq⟩ := mem_erase.mp hq
    obtain ⟨qp,q43,q137,q547⟩ := pr q hq
    exact ⟨qp,q43,fun e => h47 (e ▸ hq),fun e => h61 (e ▸ hq),ne,q137,q547⟩
  refine fourth Q (fun q hq => ?_) ledger below near
  obtain ⟨qp,q43,q137,q547⟩ := pr q hq
  exact ⟨qp,q43,fun e => h47 (e ▸ hq),fun e => h61 (e ▸ hq),fun e => h103 (e ▸ hq),q137,q547⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1_H3_R2_H1_R1
