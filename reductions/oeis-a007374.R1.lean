import OMAStatements.S_oeis_a007374
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Squarefree

/-!
Carmichael's necessary divisibility conditions, using a totient-preserving switch.
If a prime p has squarefree p−1 and all prime divisors of p−1 already divide
a unique preimage to at least the second power, the square of p must also divide
the preimage. Applied successively at p=2, 3, 7, 43, this gives 1806² ∣ x.
See Ford, The distribution of totients, Lemma 7.2, for the general switching method.
-/

namespace OMA.R_oeis_a007374_R1

private theorem totient_mul_supported (v m : ℕ)
    (hs : ∀ q : ℕ, q.Prime → q ∣ v → q ∣ m) :
    (v*m).totient = v*m.totient := by
  induction v using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul q v hq ih =>
    have hd : q ∣ m := hs q hq (dvd_mul_right q v)
    have hsub : ∀ p : ℕ, p.Prime → p ∣ v → p ∣ m :=
      fun p hp hpv => hs p hp (hpv.trans (dvd_mul_left v q))
    rw [mul_assoc, Nat.totient_mul_of_prime_of_dvd hq (dvd_mul_of_dvd_right hd v), ih hsub, ← mul_assoc]

private theorem force_square {m p : ℕ} (hm : 0 < m)
    (hu : ∀ x : ℕ, 0 < x → x.totient = m.totient → x = m)
    (hp : p.Prime) (hp1 : Squarefree (p-1)) (hd : p-1 ∣ m)
    (hs : ∀ q : ℕ, q.Prime → q ∣ p-1 → q*q ∣ m) : p*p ∣ m := by
  by_contra! hsq
  have hp0 : 0 < p := hp.pos
  have hsubpos : 0 < p-1 := by have := hp.two_le; omega
  by_cases h : p ∣ m
  · obtain ⟨r,he⟩ := h
    have hr : 0 < r := by
      by_contra! hz
      simp [show r = 0 by omega] at he
      omega
    have hpr : ¬ p ∣ r := by
      intro hpr
      exact hsq (he ▸ Nat.mul_dvd_mul (dvd_refl p) hpr)
    have hsupport (q : ℕ) (hq : q.Prime) (hqdiv : q ∣ p-1) : q ∣ r := by
      have hqm : q ∣ m := (dvd_mul_right q q).trans (hs q hq hqdiv)
      rw [he] at hqm
      rcases hq.dvd_mul.mp hqm with hdq | hdq
      · have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hdq
        subst q
        have hh := Nat.le_of_dvd hsubpos hqdiv
        omega
      · exact hdq
    have hφ : ((p-1)*r).totient = m.totient := by
      rw [totient_mul_supported (p-1) r hsupport, he, Nat.totient_mul_of_prime_of_not_dvd hp hpr]
    have hsame := hu _ (Nat.mul_pos hsubpos hr) hφ
    rw [he] at hsame
    have hh := Nat.eq_of_mul_eq_mul_right hr hsame
    omega
  · obtain ⟨r,he⟩ := hd
    have hr : 0 < r := by
      by_contra! hz
      simp [show r = 0 by omega] at he
      omega
    have hpr : ¬ p ∣ r := fun hh => h (he ▸ dvd_mul_of_dvd_right hh _)
    have hsupport (q : ℕ) (hq : q.Prime) (hqdiv : q ∣ p-1) : q ∣ r := by
      obtain ⟨a,ha⟩ := hqdiv
      have hqd := hs q hq ⟨a,ha⟩
      rw [he, ha, mul_assoc, Nat.mul_dvd_mul_iff_left hq.pos] at hqd
      rcases hq.dvd_mul.mp hqd with hdq | hdq
      · exact False.elim ((Nat.squarefree_iff_prime_squarefree.mp hp1 q hq)
          (ha ▸ Nat.mul_dvd_mul (dvd_refl q) hdq))
      · exact hdq
    have hφ : (p*r).totient = m.totient := by
      rw [Nat.totient_mul_of_prime_of_not_dvd hp hpr, he, totient_mul_supported (p-1) r hsupport]
    have hsame := hu _ (Nat.mul_pos hp0 hr) hφ
    rw [he] at hsame
    have hh := Nat.eq_of_mul_eq_mul_right hr hsame
    omega

private theorem primeSquareDivisors {m : ℕ} (hm : 0 < m)
    (hu : ∀ x : ℕ, 0 < x → x.totient = m.totient → x = m) :
    4 ∣ m ∧ 9 ∣ m ∧ 49 ∣ m ∧ 1849 ∣ m := by
  have sq6 : Squarefree 6 :=
    (Nat.squarefree_mul (show Nat.Coprime 2 3 by decide)).mpr
      ⟨Nat.prime_two.squarefree, (show Nat.Prime 3 by decide).squarefree⟩
  have sq42 : Squarefree 42 :=
    (Nat.squarefree_mul (show Nat.Coprime 6 7 by decide)).mpr
      ⟨sq6, (show Nat.Prime 7 by decide).squarefree⟩
  have h2 : 4 ∣ m := by
    apply force_square hm hu Nat.prime_two (by norm_num) (by simp)
    intro q hq hq1
    have hh : q ∣ 1 := hq1
    have := hq.two_le
    have := Nat.dvd_one.mp hh
    omega
  have h3 : 9 ∣ m := by
    apply force_square hm hu (by decide : Nat.Prime 3) Nat.prime_two.squarefree ((show 2 ∣ 4 by decide).trans h2)
    intro q hq hq2
    have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
    simpa [he] using h2
  have hd6 : 6 ∣ m :=
    (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd
      ((show 2 ∣ 4 by decide).trans h2) ((show 3 ∣ 9 by decide).trans h3)
  have h7 : 49 ∣ m := by
    apply force_square hm hu (by decide : Nat.Prime 7) sq6 hd6
    intro q hq hqd
    change q ∣ 2*3 at hqd
    rcases hq.dvd_mul.mp hqd with hd | hd
    · simpa [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd] using h2
    · simpa [(Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp hd] using h3
  have hd42 : 42 ∣ m :=
    (show Nat.Coprime 2 21 by decide).mul_dvd_of_dvd_of_dvd ((show 2 ∣ 4 by decide).trans h2)
      ((show Nat.Coprime 3 7 by decide).mul_dvd_of_dvd_of_dvd
        ((show 3 ∣ 9 by decide).trans h3) ((show 7 ∣ 49 by decide).trans h7))
  have h43 : 1849 ∣ m := by
    apply force_square hm hu (by decide : Nat.Prime 43) sq42 hd42
    intro q hq hqd
    change q ∣ 2*(3*7) at hqd
    rcases hq.dvd_mul.mp hqd with hd | hd
    · simpa [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd] using h2
    · rcases hq.dvd_mul.mp hd with hd | hd
      · simpa [(Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp hd] using h3
      · simpa [(Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp hd] using h7
  exact ⟨h2,h3,h7,h43⟩

def H1 : Prop :=
  ∀ x : ℕ, 0 < x → 1806^2 ∣ x → 8 ∣ x →
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

def H2 : Prop :=
  ∀ x : ℕ, 0 < x → 1806^2 ∣ x → ¬ 8 ∣ x →
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a007374.main := by
  intro h1 h2 k h
  obtain ⟨x,⟨hx,hφ⟩,hu⟩ := h
  have hu' : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x :=
    fun y hy he => hu y ⟨hy,he.trans hφ⟩
  obtain ⟨d2,d3,d7,d43⟩ := primeSquareDivisors hx hu'
  have hbig : 1806^2 ∣ x :=
    (show Nat.Coprime 4 815409 by decide).mul_dvd_of_dvd_of_dvd d2
      ((show Nat.Coprime 9 90601 by decide).mul_dvd_of_dvd_of_dvd d3
        ((show Nat.Coprime 49 1849 by decide).mul_dvd_of_dvd_of_dvd d7 d43))
  have other : ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
    by_cases h8 : 8 ∣ x
    · exact h1 x hx hbig h8
    · exact h2 x hx hbig h8
  obtain ⟨y,hy,hne,hyφ⟩ := other
  exact hne (hu' y hy hyφ)

end OMA.R_oeis_a007374_R1
