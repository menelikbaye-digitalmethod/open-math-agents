import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R2.H2.R2.H3.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R2.H2.R2.H3
-- Credit: @LeviathOfNoesia
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2_H2_R2_H3_R2

open scoped BigOperators
variable {n : ℕ}
theorem transfer (B : (∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)) {d p : ℕ} (dp : d.Coprime 2)
    (hp : p ∈ n.primeFactors) (term : d ∣ 1+p^n.factorization p) : d∣n := by
  apply dp.dvd_of_dvd_mul_left
  rw [← B]
  exact term.trans (Finset.dvd_prod_of_mem (fun x => 1+x^n.factorization x) hp)

theorem mem_of_dvd (nz : n≠0) {p : ℕ} (P : p.Prime) (d : p∣n) : p∈n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨P, d, nz⟩

theorem doubleSource (B : (∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)) {q p r : ℕ} (dc : (q^2).Coprime 2)
    (pm : p∈n.primeFactors) (rm : r∈n.primeFactors) (pr : p≠r)
    (hp : q∣1+p^n.factorization p) (hr : q∣1+r^n.factorization r) : q^2∣n := by
  apply dc.dvd_of_dvd_mul_left
  rw [← B, ← Finset.mul_prod_erase _ (fun x => 1+x^n.factorization x) pm]
  have rleft : r ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨pr.symm,rm⟩
  have hR := hr.trans (Finset.dvd_prod_of_mem (fun x => 1+x^n.factorization x) rleft)
  exact (show q^2=q*q by rw [pow_two]) ▸ Nat.mul_dvd_mul hp hR



theorem simpleExp (nz : n≠0) (H : (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)) {p : ℕ} (P : p.Prime)
    (n2 : p≠2) (n3 : p≠3) (m : p∈n.primeFactors) : n.factorization p=1 := by
  have pos := P.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors m)
  have upper : ¬ 2 ≤ n.factorization p := fun h => n3 ((H p).mp
    ⟨P,n2,(P.pow_dvd_iff_le_factorization nz).mpr h⟩)
  omega

theorem walk (nz : n≠0) (B : (∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)) (H : (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)) {p q : ℕ}
    (P : p.Prime) (cp : p.Coprime 2) (Q : q.Prime) (q2 : q≠2) (q3 : q≠3)
    (mq : q∈n.primeFactors) (D : p∣q+1) : p∈n.primeFactors := by
  apply mem_of_dvd nz P
  apply transfer B cp mq
  rw [simpleExp nz H Q q2 q3 mq,pow_one,add_comm]
  exact D

theorem squareAt (nz : n≠0) (B : (∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)) (H : (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)) {p q : ℕ}
    (P : p.Prime) (p2 : p≠2) (p3 : p≠3) (cp : (p^2).Coprime 2)
    (Q : q.Prime) (q2 : q≠2) (q3 : q≠3) (mq : q∈n.primeFactors)
    (D : p^2∣q+1) : False := by
  apply p3
  apply (H p).mp
  refine ⟨P,p2,transfer B cp mq ?_⟩
  rw [simpleExp nz H Q q2 q3 mq,pow_one,add_comm]
  exact D

theorem collision (nz : n≠0) (B : (∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)) (H : (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)) {p q r : ℕ}
    (P : p.Prime) (p2 : p≠2) (p3 : p≠3) (cp : (p^2).Coprime 2)
    (Q : q.Prime) (q2 : q≠2) (q3 : q≠3) (mq : q∈n.primeFactors)
    (R : r.Prime) (r2 : r≠2) (r3 : r≠3) (mr : r∈n.primeFactors)
    (qr : q≠r) (D : p∣q+1) (F : p∣r+1) : False := by
  apply p3
  apply (H p).mp
  refine ⟨P,p2,doubleSource B cp mq mr qr ?_ ?_⟩
  · rw [simpleExp nz H Q q2 q3 mq,pow_one,add_comm]; exact D
  · rw [simpleExp nz H R r2 r3 mr,pow_one,add_comm]; exact F

theorem ternaryRoot (nz : n≠0) (B : (∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)) (H : (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)) {r d : ℕ}
    (R : r.Prime) (rc : r.Coprime 2) (phase : n.factorization 3%(2*d)=d)
    (root : (3:ZMod r)^d = -1) : r ∈ n.primeFactors := by
  have m3 : 3∈n.primeFactors := by
    exact mem_of_dvd nz Nat.prime_three
      ((dvd_pow_self 3 (by decide : 2≠0)).trans ((H 3).mpr rfl).2.2)
  apply mem_of_dvd nz R
  apply transfer B rc m3
  let e := n.factorization 3
  have ed := Nat.div_add_mod e (2*d)
  rw [show e%(2*d)=d from phase] at ed
  have h2 : (3:ZMod r)^(2*d)=1 := by
    rw [two_mul,pow_add,root]; simp
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  change 1+(3:ZMod r)^e=0
  rw [← ed,pow_add,pow_mul,h2,one_pow,one_mul,root]
  simp

theorem prime13631489 : Nat.Prime 13631489 := by
  apply lucas_primality 13631489 ((15 : ℕ) : ZMod 13631489)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro p P d
    change p ∣ 13631488 at d
    have factor : 13631488 = 2^20 * 13 := by decide
    rw [factor] at d
    have cases : p=2 ∨ p=13 := by
      simp only [P.dvd_mul] at d
      have a2 : p ∣ 2^20 → p=2 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp (P.dvd_of_dvd_pow h)
      have a13 : p ∣ 13 → p=13 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      tauto
    rcases cases with rfl|rfl
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (13631488 : ZMod 13631489) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (5216385 : ZMod 13631489) ≠ 1) eq
theorem prime20387503 : Nat.Prime 20387503 := by
  apply lucas_primality 20387503 ((3 : ℕ) : ZMod 20387503)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro p P d
    change p ∣ 20387502 at d
    have factor : 20387502 = 2 * 3^2 * 1132639 := by decide
    rw [factor] at d
    have cases : p=2 ∨ p=3 ∨ p=1132639 := by
      simp only [P.dvd_mul] at d
      have a2 : p ∣ 2 → p=2 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      have a3 : p ∣ 3^2 → p=3 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp (P.dvd_of_dvd_pow h)
      have a1132639 : p ∣ 1132639 → p=1132639 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      tauto
    rcases cases with rfl|rfl|rfl
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (20387502 : ZMod 20387503) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (17541722 : ZMod 20387503) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (57932 : ZMod 20387503) ≠ 1) eq
theorem prime21523361 : Nat.Prime 21523361 := by
  apply lucas_primality 21523361 ((6 : ℕ) : ZMod 21523361)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro p P d
    change p ∣ 21523360 at d
    have factor : 21523360 = 2^5 * 5 * 17 * 41 * 193 := by decide
    rw [factor] at d
    have cases : p=2 ∨ p=5 ∨ p=17 ∨ p=41 ∨ p=193 := by
      simp only [P.dvd_mul] at d
      have a2 : p ∣ 2^5 → p=2 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp (P.dvd_of_dvd_pow h)
      have a5 : p ∣ 5 → p=5 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      have a17 : p ∣ 17 → p=17 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      have a41 : p ∣ 41 → p=41 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      have a193 : p ∣ 193 → p=193 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      tauto
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (21523360 : ZMod 21523361) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (19301987 : ZMod 21523361) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (21122002 : ZMod 21523361) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (17891 : ZMod 21523361) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (19356814 : ZMod 21523361) ≠ 1) eq
theorem prime134382593 : Nat.Prime 134382593 := by
  apply lucas_primality 134382593 ((5 : ℕ) : ZMod 134382593)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro p P d
    change p ∣ 134382592 at d
    have factor : 134382592 = 2^10 * 19 * 6907 := by decide
    rw [factor] at d
    have cases : p=2 ∨ p=19 ∨ p=6907 := by
      simp only [P.dvd_mul] at d
      have a2 : p ∣ 2^10 → p=2 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp (P.dvd_of_dvd_pow h)
      have a19 : p ∣ 19 → p=19 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      have a6907 : p ∣ 6907 → p=6907 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      tauto
    rcases cases with rfl|rfl|rfl
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (134382592 : ZMod 134382593) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (98892022 : ZMod 134382593) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (56971207 : ZMod 134382593) ≠ 1) eq
theorem prime155189249 : Nat.Prime 155189249 := by
  apply lucas_primality 155189249 ((6 : ℕ) : ZMod 155189249)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro p P d
    change p ∣ 155189248 at d
    have factor : 155189248 = 2^22 * 37 := by decide
    rw [factor] at d
    have cases : p=2 ∨ p=37 := by
      simp only [P.dvd_mul] at d
      have a2 : p ∣ 2^22 → p=2 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp (P.dvd_of_dvd_pow h)
      have a37 : p ∣ 37 → p=37 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      tauto
    rcases cases with rfl|rfl
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (155189248 : ZMod 155189249) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (55902916 : ZMod 155189249) ≠ 1) eq
theorem prime2157187 : Nat.Prime 2157187 := by
  apply lucas_primality 2157187 ((2 : ℕ) : ZMod 2157187)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro p P d
    change p ∣ 2157186 at d
    have factor : 2157186 = 2 * 3 * 151 * 2381 := by decide
    rw [factor] at d
    have cases : p=2 ∨ p=3 ∨ p=151 ∨ p=2381 := by
      simp only [P.dvd_mul] at d
      have a2 : p ∣ 2 → p=2 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      have a3 : p ∣ 3 → p=3 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      have a151 : p ∣ 151 → p=151 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      have a2381 : p ∣ 2381 → p=2381 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      tauto
    rcases cases with rfl|rfl|rfl|rfl
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (2157186 : ZMod 2157187) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (2048173 : ZMod 2157187) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (1354030 : ZMod 2157187) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (1518761 : ZMod 2157187) ≠ 1) eq
theorem prime280434311 : Nat.Prime 280434311 := by
  apply lucas_primality 280434311 ((19 : ℕ) : ZMod 280434311)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro p P d
    change p ∣ 280434310 at d
    have factor : 280434310 = 2 * 5 * 13 * 2157187 := by decide
    rw [factor] at d
    have cases : p=2 ∨ p=5 ∨ p=13 ∨ p=2157187 := by
      simp only [P.dvd_mul] at d
      have a2 : p ∣ 2 → p=2 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      have a5 : p ∣ 5 → p=5 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      have a13 : p ∣ 13 → p=13 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      have a2157187 : p ∣ 2157187 → p=2157187 := fun h => (Nat.prime_dvd_prime_iff_eq P prime2157187).mp h
      tauto
    rcases cases with rfl|rfl|rfl|rfl
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (280434310 : ZMod 280434311) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (129053715 : ZMod 280434311) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (107354680 : ZMod 280434311) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (181020773 : ZMod 280434311) ≠ 1) eq
theorem prime2243474489 : Nat.Prime 2243474489 := by
  apply lucas_primality 2243474489 ((3 : ℕ) : ZMod 2243474489)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro p P d
    change p ∣ 2243474488 at d
    have factor : 2243474488 = 2^3 * 280434311 := by decide
    rw [factor] at d
    have cases : p=2 ∨ p=280434311 := by
      simp only [P.dvd_mul] at d
      have a2 : p ∣ 2^3 → p=2 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp (P.dvd_of_dvd_pow h)
      have a280434311 : p ∣ 280434311 → p=280434311 := fun h => (Nat.prime_dvd_prime_iff_eq P prime280434311).mp h
      tauto
    rcases cases with rfl|rfl
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (2243474488 : ZMod 2243474489) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (6561 : ZMod 2243474489) ≠ 1) eq
theorem prime3221225473 : Nat.Prime 3221225473 := by
  apply lucas_primality 3221225473 ((5 : ℕ) : ZMod 3221225473)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro p P d
    change p ∣ 3221225472 at d
    have factor : 3221225472 = 2^30 * 3 := by decide
    rw [factor] at d
    have cases : p=2 ∨ p=3 := by
      simp only [P.dvd_mul] at d
      have a2 : p ∣ 2^30 → p=2 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp (P.dvd_of_dvd_pow h)
      have a3 : p ∣ 3 → p=3 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      tauto
    rcases cases with rfl|rfl
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (3221225472 : ZMod 3221225473) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (1610563584 : ZMod 3221225473) ≠ 1) eq
theorem prime22320686081 : Nat.Prime 22320686081 := by
  apply lucas_primality 22320686081 ((6 : ℕ) : ZMod 22320686081)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro p P d
    change p ∣ 22320686080 at d
    have factor : 22320686080 = 2^10 * 5 * 7 * 11^2 * 5147 := by decide
    rw [factor] at d
    have cases : p=2 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=5147 := by
      simp only [P.dvd_mul] at d
      have a2 : p ∣ 2^10 → p=2 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp (P.dvd_of_dvd_pow h)
      have a5 : p ∣ 5 → p=5 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      have a7 : p ∣ 7 → p=7 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      have a11 : p ∣ 11^2 → p=11 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp (P.dvd_of_dvd_pow h)
      have a5147 : p ∣ 5147 → p=5147 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      tauto
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (22320686080 : ZMod 22320686081) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (3256536409 : ZMod 22320686081) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (7880274643 : ZMod 22320686081) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (15383435825 : ZMod 22320686081) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (7055177277 : ZMod 22320686081) ≠ 1) eq
theorem prime22434744889 : Nat.Prime 22434744889 := by
  apply lucas_primality 22434744889 ((11 : ℕ) : ZMod 22434744889)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro p P d
    change p ∣ 22434744888 at d
    have factor : 22434744888 = 2^3 * 3^2 * 31^2 * 324239 := by decide
    rw [factor] at d
    have cases : p=2 ∨ p=3 ∨ p=31 ∨ p=324239 := by
      simp only [P.dvd_mul] at d
      have a2 : p ∣ 2^3 → p=2 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp (P.dvd_of_dvd_pow h)
      have a3 : p ∣ 3^2 → p=3 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp (P.dvd_of_dvd_pow h)
      have a31 : p ∣ 31^2 → p=31 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp (P.dvd_of_dvd_pow h)
      have a324239 : p ∣ 324239 → p=324239 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      tauto
    rcases cases with rfl|rfl|rfl|rfl
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (22434744888 : ZMod 22434744889) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (22413221528 : ZMod 22434744889) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (59049 : ZMod 22434744889) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (5253724172 : ZMod 22434744889) ≠ 1) eq
theorem prime77309411329 : Nat.Prime 77309411329 := by
  apply lucas_primality 77309411329 ((7 : ℕ) : ZMod 77309411329)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro p P d
    change p ∣ 77309411328 at d
    have factor : 77309411328 = 2^33 * 3^2 := by decide
    rw [factor] at d
    have cases : p=2 ∨ p=3 := by
      simp only [P.dvd_mul] at d
      have a2 : p ∣ 2^33 → p=2 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp (P.dvd_of_dvd_pow h)
      have a3 : p ∣ 3^2 → p=3 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp (P.dvd_of_dvd_pow h)
      tauto
    rcases cases with rfl|rfl
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (77309411328 : ZMod 77309411329) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (67259910245 : ZMod 77309411329) ≠ 1) eq
theorem prime926510094425921 : Nat.Prime 926510094425921 := by
  apply lucas_primality 926510094425921 ((7 : ℕ) : ZMod 926510094425921)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro p P d
    change p ∣ 926510094425920 at d
    have factor : 926510094425920 = 2^6 * 5 * 17 * 41 * 193 * 21523361 := by decide
    rw [factor] at d
    have cases : p=2 ∨ p=5 ∨ p=17 ∨ p=41 ∨ p=193 ∨ p=21523361 := by
      simp only [P.dvd_mul] at d
      have a2 : p ∣ 2^6 → p=2 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp (P.dvd_of_dvd_pow h)
      have a5 : p ∣ 5 → p=5 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      have a17 : p ∣ 17 → p=17 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      have a41 : p ∣ 41 → p=41 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      have a193 : p ∣ 193 → p=193 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      have a21523361 : p ∣ 21523361 → p=21523361 := fun h => (Nat.prime_dvd_prime_iff_eq P prime21523361).mp h
      tauto
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (926510094425920 : ZMod 926510094425921) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (834337249747077 : ZMod 926510094425921) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (519647910361382 : ZMod 926510094425921) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (177954043159788 : ZMod 926510094425921) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (131834361560385 : ZMod 926510094425921) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (197650685928869 : ZMod 926510094425921) ≠ 1) eq
theorem prime8468256208273409 : Nat.Prime 8468256208273409 := by
  apply lucas_primality 8468256208273409 ((6 : ℕ) : ZMod 8468256208273409)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro p P d
    change p ∣ 8468256208273408 at d
    have factor : 8468256208273408 = 2^14 * 151 * 2297 * 1490171 := by decide
    rw [factor] at d
    have cases : p=2 ∨ p=151 ∨ p=2297 ∨ p=1490171 := by
      simp only [P.dvd_mul] at d
      have a2 : p ∣ 2^14 → p=2 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp (P.dvd_of_dvd_pow h)
      have a151 : p ∣ 151 → p=151 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      have a2297 : p ∣ 2297 → p=2297 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      have a1490171 : p ∣ 1490171 → p=1490171 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      tauto
    rcases cases with rfl|rfl|rfl|rfl
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (8468256208273408 : ZMod 8468256208273409) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (6346591368321600 : ZMod 8468256208273409) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (776539073332831 : ZMod 8468256208273409) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (260588642555053 : ZMod 8468256208273409) ≠ 1) eq
set_option maxHeartbeats 1800000 in
theorem prime1716841910146256242328924544641 : Nat.Prime 1716841910146256242328924544641 := by
  apply lucas_primality 1716841910146256242328924544641 ((6 : ℕ) : ZMod 1716841910146256242328924544641)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro p P d
    change p ∣ 1716841910146256242328924544640 at d
    have factor : 1716841910146256242328924544640 = 2^7 * 5 * 17 * 41 * 193 * 21523361 * 926510094425921 := by decide
    rw [factor] at d
    have cases : p=2 ∨ p=5 ∨ p=17 ∨ p=41 ∨ p=193 ∨ p=21523361 ∨ p=926510094425921 := by
      simp only [P.dvd_mul] at d
      have a2 : p ∣ 2^7 → p=2 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp (P.dvd_of_dvd_pow h)
      have a5 : p ∣ 5 → p=5 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      have a17 : p ∣ 17 → p=17 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      have a41 : p ∣ 41 → p=41 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      have a193 : p ∣ 193 → p=193 := fun h => (Nat.prime_dvd_prime_iff_eq P (by norm_num)).mp h
      have a21523361 : p ∣ 21523361 → p=21523361 := fun h => (Nat.prime_dvd_prime_iff_eq P prime21523361).mp h
      have a926510094425921 : p ∣ 926510094425921 → p=926510094425921 := fun h => (Nat.prime_dvd_prime_iff_eq P prime926510094425921).mp h
      tauto
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (1716841910146256242328924544640 : ZMod 1716841910146256242328924544641) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (231360542901637734452803223211 : ZMod 1716841910146256242328924544641) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (847470467640508246167574957901 : ZMod 1716841910146256242328924544641) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (833958094152435299132439167871 : ZMod 1716841910146256242328924544641) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (1266132576511639632944893675844 : ZMod 1716841910146256242328924544641) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (389460605339339089213337173213 : ZMod 1716841910146256242328924544641) ≠ 1) eq
    · intro eq; norm_num only [Nat.reduceSub,Nat.reduceDiv] at eq; reduce_mod_char at eq; exact (by decide : (1310635564311658263532632555889 : ZMod 1716841910146256242328924544641) ≠ 1) eq
theorem exclude3 (nz : n≠0) (B : (∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)) (H : (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)) :
    n.factorization 3%(2*8) ≠ 8 := by
  intro phase
  have m193 := ternaryRoot nz B H (r:=193) (by norm_num) (by decide) phase (by reduce_mod_char)
  have m97 := walk nz B H (p:=97) (by norm_num) (by decide) (by norm_num) (by decide) (by decide) m193 (by decide)
  exact squareAt nz B H (p:=7) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) m97 (by decide)

theorem exclude4 (nz : n≠0) (B : (∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)) (H : (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)) :
    n.factorization 3%(2*16) ≠ 16 := by
  intro phase
  have m21523361 := ternaryRoot nz B H (r:=21523361) prime21523361 (by decide) phase (by reduce_mod_char)
  have m61 := walk nz B H (p:=61) (by norm_num) (by decide) prime21523361 (by decide) (by decide) m21523361 (by decide)
  exact collision nz B H (p:=31) (by norm_num) (by decide) (by decide) (by decide) prime21523361 (by decide) (by decide) m21523361 (by norm_num) (by decide) (by decide) m61 (by decide) (by decide) (by decide)

theorem exclude5 (nz : n≠0) (B : (∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)) (H : (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)) :
    n.factorization 3%(2*32) ≠ 32 := by
  intro phase
  have m926510094425921 := ternaryRoot nz B H (r:=926510094425921) prime926510094425921 (by decide) phase (by reduce_mod_char)
  have m22434744889 := walk nz B H (p:=22434744889) prime22434744889 (by decide) prime926510094425921 (by decide) (by decide) m926510094425921 (by decide)
  have m2243474489 := walk nz B H (p:=2243474489) prime2243474489 (by decide) prime22434744889 (by decide) (by decide) m22434744889 (by decide)
  exact collision nz B H (p:=5) (by norm_num) (by decide) (by decide) (by decide) prime22434744889 (by decide) (by decide) m22434744889 prime2243474489 (by decide) (by decide) m2243474489 (by decide) (by decide) (by decide)

theorem exclude6 (nz : n≠0) (B : (∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)) (H : (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)) :
    n.factorization 3%(2*64) ≠ 64 := by
  intro phase
  have m1716841910146256242328924544641 := ternaryRoot nz B H (r:=1716841910146256242328924544641) prime1716841910146256242328924544641 (by decide) phase (by reduce_mod_char)
  exact squareAt nz B H (p:=7) (by norm_num) (by decide) (by decide) (by decide) prime1716841910146256242328924544641 (by decide) (by decide) m1716841910146256242328924544641 (by decide)

theorem exclude7 (nz : n≠0) (B : (∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)) (H : (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)) :
    n.factorization 3%(2*128) ≠ 128 := by
  intro phase
  have m257 := ternaryRoot nz B H (r:=257) (by norm_num) (by decide) phase (by reduce_mod_char)
  have m43 := walk nz B H (p:=43) (by norm_num) (by decide) (by norm_num) (by decide) (by decide) m257 (by decide)
  have m275201 := ternaryRoot nz B H (r:=275201) (by norm_num) (by decide) phase (by reduce_mod_char)
  have m15289 := walk nz B H (p:=15289) (by norm_num) (by decide) (by norm_num) (by decide) (by decide) m275201 (by decide)
  exact collision nz B H (p:=11) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) m43 (by norm_num) (by decide) (by decide) m15289 (by decide) (by decide) (by decide)

theorem exclude8 (nz : n≠0) (B : (∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)) (H : (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)) :
    n.factorization 3%(2*256) ≠ 256 := by
  intro phase
  have m12289 := ternaryRoot nz B H (r:=12289) (by norm_num) (by decide) phase (by reduce_mod_char)
  have m1229 := walk nz B H (p:=1229) (by norm_num) (by decide) (by norm_num) (by decide) (by decide) m12289 (by decide)
  exact collision nz B H (p:=5) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) m12289 (by norm_num) (by decide) (by decide) m1229 (by decide) (by decide) (by decide)

theorem exclude9 (nz : n≠0) (B : (∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)) (H : (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)) :
    n.factorization 3%(2*512) ≠ 512 := by
  intro phase
  have m134382593 := ternaryRoot nz B H (r:=134382593) prime134382593 (by decide) phase (by reduce_mod_char)
  have m22320686081 := ternaryRoot nz B H (r:=22320686081) prime22320686081 (by decide) phase (by reduce_mod_char)
  exact collision nz B H (p:=37) (by norm_num) (by decide) (by decide) (by decide) prime134382593 (by decide) (by decide) m134382593 prime22320686081 (by decide) (by decide) m22320686081 (by decide) (by decide) (by decide)

theorem exclude10 (nz : n≠0) (B : (∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)) (H : (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)) :
    n.factorization 3%(2*1024) ≠ 1024 := by
  intro phase
  have m59393 := ternaryRoot nz B H (r:=59393) (by norm_num) (by decide) phase (by reduce_mod_char)
  have m19 := walk nz B H (p:=19) (by norm_num) (by decide) (by norm_num) (by decide) (by decide) m59393 (by decide)
  have m521 := walk nz B H (p:=521) (by norm_num) (by decide) (by norm_num) (by decide) (by decide) m59393 (by decide)
  have m29 := walk nz B H (p:=29) (by norm_num) (by decide) (by norm_num) (by decide) (by decide) m521 (by decide)
  exact collision nz B H (p:=5) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) m19 (by norm_num) (by decide) (by decide) m29 (by decide) (by decide) (by decide)

theorem exclude11 (nz : n≠0) (B : (∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)) (H : (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)) :
    n.factorization 3%(2*2048) ≠ 2048 := by
  intro phase
  have m790529 := ternaryRoot nz B H (r:=790529) (by norm_num) (by decide) phase (by reduce_mod_char)
  have m2027 := walk nz B H (p:=2027) (by norm_num) (by decide) (by norm_num) (by decide) (by decide) m790529 (by decide)
  exact collision nz B H (p:=13) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) m790529 (by norm_num) (by decide) (by decide) m2027 (by decide) (by decide) (by decide)

theorem exclude13 (nz : n≠0) (B : (∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)) (H : (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)) :
    n.factorization 3%(2*8192) ≠ 8192 := by
  intro phase
  have m8468256208273409 := ternaryRoot nz B H (r:=8468256208273409) prime8468256208273409 (by decide) phase (by reduce_mod_char)
  have m141481 := walk nz B H (p:=141481) (by norm_num) (by decide) prime8468256208273409 (by decide) (by decide) m8468256208273409 (by decide)
  have m59 := walk nz B H (p:=59) (by norm_num) (by decide) (by norm_num) (by decide) (by decide) m141481 (by decide)
  exact collision nz B H (p:=5) (by norm_num) (by decide) (by decide) (by decide) prime8468256208273409 (by decide) (by decide) m8468256208273409 (by norm_num) (by decide) (by decide) m59 (by decide) (by decide) (by decide)

theorem exclude15 (nz : n≠0) (B : (∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)) (H : (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)) :
    n.factorization 3%(2*32768) ≠ 32768 := by
  intro phase
  have m65537 := ternaryRoot nz B H (r:=65537) (by norm_num) (by decide) phase (by reduce_mod_char)
  have m786433 := ternaryRoot nz B H (r:=786433) (by norm_num) (by decide) phase (by reduce_mod_char)
  exact collision nz B H (p:=11) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) m65537 (by norm_num) (by decide) (by decide) m786433 (by decide) (by decide) (by decide)

theorem exclude19 (nz : n≠0) (B : (∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)) (H : (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)) :
    n.factorization 3%(2*524288) ≠ 524288 := by
  intro phase
  have m13631489 := ternaryRoot nz B H (r:=13631489) prime13631489 (by decide) phase (by reduce_mod_char)
  have m16829 := walk nz B H (p:=16829) (by norm_num) (by decide) prime13631489 (by decide) (by decide) m13631489 (by decide)
  exact collision nz B H (p:=5) (by norm_num) (by decide) (by decide) (by decide) prime13631489 (by decide) (by decide) m13631489 (by norm_num) (by decide) (by decide) m16829 (by decide) (by decide) (by decide)

theorem exclude21 (nz : n≠0) (B : (∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)) (H : (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)) :
    n.factorization 3%(2*2097152) ≠ 2097152 := by
  intro phase
  have m155189249 := ternaryRoot nz B H (r:=155189249) prime155189249 (by decide) phase (by reduce_mod_char)
  exact squareAt nz B H (p:=5) (by norm_num) (by decide) (by decide) (by decide) prime155189249 (by decide) (by decide) m155189249 (by decide)

theorem exclude26 (nz : n≠0) (B : (∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)) (H : (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)) :
    n.factorization 3%(2*67108864) ≠ 67108864 := by
  intro phase
  have m3221225473 := ternaryRoot nz B H (r:=3221225473) prime3221225473 (by decide) phase (by reduce_mod_char)
  have m20387503 := walk nz B H (p:=20387503) prime20387503 (by decide) prime3221225473 (by decide) (by decide) m3221225473 (by decide)
  have m43 := walk nz B H (p:=43) (by norm_num) (by decide) prime20387503 (by decide) (by decide) m20387503 (by decide)
  have m29633 := walk nz B H (p:=29633) (by norm_num) (by decide) prime20387503 (by decide) (by decide) m20387503 (by decide)
  exact collision nz B H (p:=11) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) m43 (by norm_num) (by decide) (by decide) m29633 (by decide) (by decide) (by decide)

theorem exclude29 (nz : n≠0) (B : (∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)) (H : (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)) :
    n.factorization 3%(2*536870912) ≠ 536870912 := by
  intro phase
  have m77309411329 := ternaryRoot nz B H (r:=77309411329) prime77309411329 (by decide) phase (by reduce_mod_char)
  have m29 := walk nz B H (p:=29) (by norm_num) (by decide) prime77309411329 (by decide) (by decide) m77309411329 (by decide)
  exact collision nz B H (p:=5) (by norm_num) (by decide) (by decide) (by decide) prime77309411329 (by decide) (by decide) m77309411329 (by norm_num) (by decide) (by decide) m29 (by decide) (by decide) (by decide)

theorem doubleDvd {d e : ℕ} (D : d ∣ e) (ex : e % (2*d) ≠ d) : 2*d ∣ e := by
  obtain ⟨k,rfl⟩ := D
  have hmod : (d * k) % (2 * d) = d * (k % 2) := by
    rw [mul_comm 2 d, Nat.mul_mod_mul_left]
  apply Nat.dvd_of_mod_eq_zero
  rw [hmod]
  have hk : k % 2 = 0 := by
    by_contra C
    have h : k % 2 = 1 := by omega
    exact ex (by rw [hmod,h,mul_one])
  simp [hk]

theorem exponentDiv4096 (nz : n≠0) (B : (∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)) (H : (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3))
    (H8 : n.factorization 3 % 8=0) : 4096 ∣ n.factorization 3 := by
  have h8 : 8 ∣ n.factorization 3 := Nat.dvd_of_mod_eq_zero H8
  have h16 : 16 ∣ n.factorization 3 := doubleDvd h8 (exclude3 nz B H)
  have h32 : 32 ∣ n.factorization 3 := doubleDvd h16 (exclude4 nz B H)
  have h64 : 64 ∣ n.factorization 3 := doubleDvd h32 (exclude5 nz B H)
  have h128 : 128 ∣ n.factorization 3 := doubleDvd h64 (exclude6 nz B H)
  have h256 : 256 ∣ n.factorization 3 := doubleDvd h128 (exclude7 nz B H)
  have h512 : 512 ∣ n.factorization 3 := doubleDvd h256 (exclude8 nz B H)
  have h1024 : 1024 ∣ n.factorization 3 := doubleDvd h512 (exclude9 nz B H)
  have h2048 : 2048 ∣ n.factorization 3 := doubleDvd h1024 (exclude10 nz B H)
  have h4096 : 4096 ∣ n.factorization 3 := doubleDvd h2048 (exclude11 nz B H)
  exact h4096

theorem refineHigh (nz : n≠0) (B : (∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)) (H : (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3))
    (h8 : n.factorization 3 % 8 = 0)
    (h14 : n.factorization 3 % (2*16384) ≠ 16384)
    (h16 : n.factorization 3 % (2*65536) ≠ 65536) :
    n.factorization 3 % 8192 = 4096 ∨ 131072 ∣ n.factorization 3 := by
  have h4096 := exponentDiv4096 nz B H h8
  by_cases h12 : n.factorization 3 % 8192 = 4096
  · exact Or.inl h12
  · have h8192 : 8192 ∣ n.factorization 3 := doubleDvd h4096 h12
    have h16384 : 16384 ∣ n.factorization 3 := doubleDvd h8192 (exclude13 nz B H)
    have h32768 : 32768 ∣ n.factorization 3 := doubleDvd h16384 h14
    have h65536 : 65536 ∣ n.factorization 3 := doubleDvd h32768 (exclude15 nz B H)
    exact Or.inr (doubleDvd h65536 h16)


def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 8192 = 4096 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ q ∈ n.primeFactors, ¬4 ∣ q+1 → ¬((q+1)/2).Prime → q ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    131072 ∣ n.factorization 3 →
    (∀ d ∈ ({524288, 2097152, 67108864, 536870912} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ q ∈ n.primeFactors, ¬4 ∣ q+1 → ¬((q+1)/2).Prime → q ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2_H2_R2.H3 := by
  rintro ⟨A,hA⟩ ⟨Bnd,hB⟩
  refine ⟨max A Bnd,?_⟩
  intro n hn hn3 hlo hh old eFilt aFilt bFilt q hq h4 hcomp
  have B : (∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n) := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have nz : n ≠ 0 := hn.2.ne'
  rcases refineHigh nz B hn3 hh (old 16384 (by simp)) (old 65536 (by simp)) with hs | hs
  · exact (hA n hn hn3 hlo hs eFilt aFilt bFilt q hq h4 hcomp).trans (le_max_left _ _)
  · have hex : ∀ d ∈ ({524288, 2097152, 67108864, 536870912} : Finset ℕ),
        n.factorization 3 % (2*d) ≠ d := by
      intro d hd
      simp only [Finset.mem_insert,Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact exclude19 nz B hn3
      · exact exclude21 nz B hn3
      · exact exclude26 nz B hn3
      · exact exclude29 nz B hn3
    exact (hB n hn hn3 hlo hs hex eFilt aFilt bFilt q hq h4 hcomp).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2_H2_R2_H3_R2
