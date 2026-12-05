import OMAStatements.S_mo_146589
import Mathlib

/-! Square classes for the totient and divisor-sum congruence.
The modulo-four observation on MathOverflow (Alvin and Alexey Ustinov) is
used on arbitrary prime valuations. -/
namespace OMA.R_mo_146589_R2
open ArithmeticFunction Finset

private theorem even_geom {p : ℕ} (hp : Odd p) (j : ℕ) :
    Even (∑ i ∈ range (2 * j), p ^ i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have h₁ : Odd (p^(2*j)) := hp.pow
    have h₂ : Odd (p^(2*j+1)) := hp.pow
    simpa only [Nat.add_assoc] using ih.add (h₁.add_odd h₂)

private theorem geom_dvd {n p : ℕ} (hp : Odd p) (h : Odd (n.factorization p)) :
    2 ∣ ∑ i ∈ range (n.factorization p + 1), p ^ i := by
  obtain ⟨j,hj⟩ := h
  have he : n.factorization p + 1 = 2*(j+1) := by omega
  rw [he]
  exact even_iff_two_dvd.mp (even_geom hp _)

/-- A composite, or indeed any nonzero integer passing the test, has at most
one odd prime with odd valuation. -/
theorem unique_odd_exponent {n p q : ℕ} (hn : n ≠ 0)
    (test : n * n.totient ≡ 2 [MOD sigma 1 n])
    (hpm : p ∈ n.primeFactors) (hqm : q ∈ n.primeFactors) (hp : Odd p) (hq : Odd q)
    (he : Odd (n.factorization p)) (hf : Odd (n.factorization q)) : p = q := by
  by_contra hnq
  have sub : ({p,q} : Finset ℕ) ⊆ n.primeFactors := by
    intro r hr
    rcases Finset.mem_insert.mp hr with h | h
    · simpa only [h] using hpm
    · simpa only [Finset.mem_singleton.mp h] using hqm
  have four (f : ℕ → ℕ) (a : 2 ∣ f p) (b : 2 ∣ f q) : 4 ∣ n.primeFactors.prod f := by
    have small : 4 ∣ ({p,q} : Finset ℕ).prod f := by
      simpa [hnq] using Nat.mul_dvd_mul a b
    exact small.trans (Finset.prod_dvd_prod_of_subset _ _ f sub)
  have hs : 4 ∣ sigma 1 n := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
    simp only [Nat.mul_one]
    exact four _ (geom_dvd hp he) (geom_dvd hq hf)
  have sub_one {a : ℕ} (h : Odd a) : 2 ∣ a-1 := by
    obtain ⟨k,hk⟩ := h
    exact ⟨k, by omega⟩
  have ht : 4 ∣ n.totient := by
    rw [Nat.totient_eq_prod_factorization hn, Nat.prod_factorization_eq_prod_primeFactors]
    exact four _ (dvd_mul_of_dvd_right (sub_one hp) _) (dvd_mul_of_dvd_right (sub_one hq) _)
  have hmod := test.of_dvd hs
  exact (by decide : ¬ 4 ∣ 2) ((Nat.modEq_zero_iff_dvd).mp
    (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right ht n))))


/-- A prime occurring to exponent one forces a quadratic residue modulo the full divisor sum
of its cofactor. No assumption about the factorization of that divisor sum is needed. -/
theorem residue_of_simple_prime {m p : ℕ} (hp : p.Prime) (hc : m.Coprime p)
    (ht : (m*p)*Nat.totient (m*p) ≡ 2 [MOD sigma 1 (m*p)]) :
    IsSquare (((m * Nat.totient m : ℕ) : ZMod (sigma 1 m)) *
      (((m * Nat.totient m : ℕ) : ZMod (sigma 1 m)) + 8)) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, Nat.totient_mul hc, Nat.totient_prime hp] at ht
  have h := ht.of_mul_right (sigma 1 p)
  rw [← ZMod.natCast_eq_natCast_iff] at h
  push_cast [Nat.cast_sub hp.one_le] at h
  refine ⟨((m : ZMod (sigma 1 m)) * (Nat.totient m : ZMod (sigma 1 m))) *
    (2 * (p : ZMod (sigma 1 m)) - 1), ?_⟩
  push_cast
  linear_combination -4 * (m : ZMod (sigma 1 m)) * (Nat.totient m : ZMod (sigma 1 m)) * h


theorem shapes {n : ℕ} (hn : 0 < n) (test : n * n.totient ≡ 2 [MOD sigma 1 n]) :
    ∃ r b : ℕ, (b = 1 ∨ b = 2) ∧
      (n = b*r^2 ∨ ∃ p : ℕ, p.Prime ∧ Odd p ∧ n = b*r^2*p) := by
  obtain ⟨a,r,ha,hr,heq,sq⟩ := Nat.sq_mul_squarefree_of_pos hn
  let S := a.primeFactors.erase 2
  let b : ℕ := if 2 ∈ a.primeFactors then 2 else 1
  have hab : b * S.prod id = a := by
    dsimp [b,S]
    split_ifs with h
    · exact (Finset.mul_prod_erase a.primeFactors id h).trans (Nat.prod_primeFactors_of_squarefree sq)
    · simpa [Finset.erase_eq_of_notMem h] using Nat.prod_primeFactors_of_squarefree sq
  refine ⟨r,b,by dsimp [b]; split <;> simp, ?_⟩
  have props (p : ℕ) (hp : p ∈ S) :
      p.Prime ∧ Odd p ∧ p ∈ n.primeFactors ∧ Odd (n.factorization p) := by
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hp
    have prime := Nat.prime_of_mem_primeFactors hm
    have dvd := Nat.dvd_of_mem_primeFactors hm
    refine ⟨prime, prime.odd_of_ne_two hne,
      Nat.mem_primeFactors.mpr ⟨prime, heq ▸ dvd_mul_of_dvd_right dvd _, hn.ne'⟩, ?_⟩
    rw [← heq,Nat.factorization_mul (pow_ne_zero _ hr.ne') ha.ne', Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply, Nat.factorization_eq_one_of_squarefree sq prime dvd]
    exact ⟨r.factorization p, by simp [two_mul]⟩
  by_cases hS : S.Nonempty
  · obtain ⟨p,hp⟩ := hS
    obtain ⟨prime,podd,pn,po⟩ := props p hp
    have hs : S = {p} := by
      ext q
      simp only [Finset.mem_singleton]
      constructor
      · intro hq
        obtain ⟨_,qodd,qn,qo⟩ := props q hq
        exact unique_odd_exponent hn.ne' test qn pn qodd podd qo po
      · rintro rfl
        exact hp
    rw [hs] at hab
    simp only [prod_singleton,id_eq] at hab
    exact Or.inr ⟨p,prime,podd,by rw [← heq,← hab]; ring⟩
  · have hs := Finset.not_nonempty_iff_eq_empty.mp hS
    rw [hs] at hab
    simp only [prod_empty,mul_one] at hab
    exact Or.inl (by rw [← heq,hab,mul_comm])

theorem simple_bound {m p : ℕ} (hp : p.Prime) (hm : 0 < m) (hc : m.Coprime p)
    (test : (m*p)*Nat.totient (m*p) ≡ 2 [MOD sigma 1 (m*p)]) :
    p+1 ∣ 2*(m*m.totient-1) := by
  have hsp : sigma 1 p = p+1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using (sigma_one_apply_prime_pow (i:=1) hp)
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, hsp, Nat.totient_mul hc, Nat.totient_prime hp] at test
  have ht := test.of_mul_left (sigma 1 m)
  rw [← ZMod.natCast_eq_natCast_iff] at ht
  have hpneg : (p : ZMod (p+1)) = -1 := by
    have ez : (p : ZMod (p+1))+1 = 0 := by exact_mod_cast ZMod.natCast_self (p+1)
    linear_combination ez
  push_cast [Nat.cast_sub hp.one_le] at ht
  rw [hpneg] at ht
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast [Nat.cast_sub (Nat.mul_pos hm (Nat.totient_pos.mpr hm))]
  linear_combination ht

/-- Squares and twice squares. -/
def H1 : Prop := ∀ r b : ℕ, 1 < r → (b = 1 ∨ b = 2) → 9 < b*r^2 →
    ¬ ((b*r^2)*Nat.totient (b*r^2) ≡ 2 [MOD sigma 1 (b*r^2)])

/-- The unique odd prime of odd valuation occurs at least three times. -/
def H2 : Prop := ∀ r b p : ℕ, 1 < r → (b = 1 ∨ b = 2) → p.Prime → Odd p → p ∣ r →
    9 < b*r^2*p → ¬ ((b*r^2*p)*Nat.totient (b*r^2*p) ≡ 2 [MOD sigma 1 (b*r^2*p)])

/-- When the unique odd prime occurs just once, its successor is a divisor of
a fixed integer and the cofactor must pass a quadratic-residue test. -/
def H3 : Prop := ∀ r b p : ℕ, 1 < r → (b = 1 ∨ b = 2) → p.Prime → Odd p →
    (b*r^2).Coprime p → 9 < b*r^2*p →
    (let m := b*r^2; let a := m*m.totient;
      p+1 ∣ 2*(a-1) ∧ IsSquare ((a : ZMod (sigma 1 m))*((a : ZMod (sigma 1 m))+8))) →
    ¬ ((b*r^2*p)*Nat.totient (b*r^2*p) ≡ 2 [MOD sigma 1 (b*r^2*p)])

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_146589.main := by
  intro squares repeated simple n hn test
  obtain ⟨r,b,hb,hr | ⟨p,prime,odd,hr⟩⟩ := shapes (by omega : 0 < n) test
  · subst n
    have h : 1 < r := by
      by_contra! he
      interval_cases r <;> rcases hb with rfl | rfl <;> norm_num at hn
    exact False.elim (squares r b h hb hn test)
  · subst n
    have rpos : 0 < r := by
      by_contra! h
      have hr0 : r = 0 := by omega
      simp [hr0] at hn
    by_cases hd : p ∣ r
    · have rg : 1 < r := lt_of_lt_of_le prime.one_lt (Nat.le_of_dvd rpos hd)
      exact False.elim (repeated r b p rg hb prime odd hd hn test)
    · have pn2 : p ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd 2) odd
      have cp : (b*r^2).Coprime p := by
        apply Nat.Coprime.mul_left _ (Nat.Coprime.pow_left 2 ((prime.coprime_iff_not_dvd.mpr hd).symm))
        rcases hb with rfl | rfl
        · exact Nat.coprime_one_left _
        · exact (Nat.coprime_primes Nat.prime_two prime).mpr (Ne.symm pn2)
      have mp : 0 < b*r^2 := by rcases hb with rfl | rfl <;> positivity
      have bound := simple_bound prime mp cp test
      by_cases rg : 1 < r
      · exact False.elim (simple r b p rg hb prime odd cp hn ⟨bound,residue_of_simple_prime prime cp test⟩ test)
      · have : r = 1 := by omega
        subst r
        rcases hb with rfl | rfl
        · simpa using prime
        · norm_num at bound
          have small := Nat.le_of_dvd (by decide : 0 < 2) bound
          have := prime.two_le
          omega

end OMA.R_mo_146589_R2
