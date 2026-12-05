import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Partial odd-exponent refinement for the high-band seed problem.
The copied Graham path/tail library is credited to @adammcarter's Graham
formalization, inlined by @Dugongue in reduction R2.H2.R1.
The seed-structure, rational lower-bound and forest bookkeeping are adapted
from @tsik2011-dev's reduction PR64739. They are renamed to avoid conflicts.
@yuyongsh with Codex adds the isolated-three bound and odd upper-band exclusion.
This does not prove the full assigned finiteness assertion. -/
open scoped BigOperators
namespace SeedForestBase

theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

theorem B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

theorem tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a → (∀ q ∈ Q, a ≤ q) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2 * q + 1 ≤ q') →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have haq : a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (2 * q + 1) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have haq' : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) * ((((2 * q + 1 : ℕ) : ℚ) + 1) / (((2 * q + 1 : ℕ) : ℚ) - 3)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ ((q : ℚ) + 1) / ((q : ℚ) - 3) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

theorem exists_child : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧ (g p = 1 → ∃ k, p + 1 = 2 ^ k) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2) ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → g p ≤ c) := by
  refine ⟨fun p => Nat.minFac ((p + 1) / 2 ^ (p + 1).factorization 2), fun p => ?_⟩
  beta_reduce
  have hN : p + 1 ≠ 0 := by omega
  have hmul := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
  have hodvd : (p + 1) / 2 ^ (p + 1).factorization 2 ∣ p + 1 := Dvd.intro_left _ hmul
  refine ⟨(Nat.minFac_dvd _).trans hodvd, ?_, ?_, ?_⟩
  · intro h
    have h1 : (p + 1) / 2 ^ (p + 1).factorization 2 = 1 := Nat.minFac_eq_one_iff.mp h
    exact ⟨(p + 1).factorization 2, by rw [h1, mul_one] at hmul; exact hmul.symm⟩
  · intro h
    have ho1 : (p + 1) / 2 ^ (p + 1).factorization 2 ≠ 1 := fun h' => h (Nat.minFac_eq_one_iff.mpr h')
    refine ⟨Nat.minFac_prime ho1, fun h2 => ?_⟩
    have hd := Nat.minFac_dvd ((p + 1) / 2 ^ (p + 1).factorization 2)
    rw [h2] at hd
    exact Nat.not_dvd_ordCompl Nat.prime_two hN hd
  · intro c hc hc2 hcd
    apply Nat.minFac_le_of_dvd hc.two_le
    have h1 : c ∣ 2 ^ (p + 1).factorization 2 * ((p + 1) / 2 ^ (p + 1).factorization 2) := by
      rw [hmul]; exact hcd
    exact (Nat.Coprime.dvd_mul_left
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes hc Nat.prime_two).mpr hc2))).mp h1

theorem mersenne_small {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 8191) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

end SeedForestBase
namespace SeedForestBase
theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)


end SeedForestBase

namespace SeedForestBase
theorem R7 {p : ℕ} (hp : p.Prime) (h7 : 7 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1)
    (h13 : ¬ 13 ∣ p + 1) (h49 : ¬ 7 * 7 ∣ p + 1) (hne : p ≠ 13) : 223 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have h14 : 14 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := h14
  have hj16 : j < 16 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 14 * j - 1 := by omega
  interval_cases j <;> first | omega | (norm_num at hp)


end SeedForestBase

namespace OddSeedIsolation
private lemma two_dvd_one_add_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 2 ∣ 1 + p := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact (hp2 rfl).elim
  · omega

private lemma not_two_dvd_pow_add_one {a : ℕ} (ha : 1 ≤ a) : ¬ 2 ∣ 2 ^ a + 1 := by
  have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  omega

private lemma seed_shift_mem {a k₀ q c : ℕ} {S' : Finset ℕ}
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p)
    (hbal : ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p)
    (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p))) : c ∈ S' := by
  rw [hbal] at hd
  rcases hc.dvd_mul.mp hd with hpow | hprod
  · exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow hpow))).elim
  · obtain ⟨p, hpS, hcp⟩ := (hc.prime.dvd_finsetProd_iff _).mp hprod
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hS' p hpS).1).mp hcp]

private lemma seed_shift_not_sq {a k₀ q c : ℕ} {S' : Finset ℕ}
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p)
    (hbal : ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p)
    (hc : c.Prime) (hc2 : c ≠ 2) :
    ¬ c * c ∣ ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) := by
  intro hd
  have hcS : c ∈ S' := seed_shift_mem hS' hbal hc hc2 ((dvd_mul_right c c).trans hd)
  rw [hbal, ← Finset.mul_prod_erase S' (fun p => p) hcS, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (a + 1 - k₀) * ∏ p ∈ S'.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases hc.dvd_mul.mp h1 with hpow | hprod
  · exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow hpow))
  · obtain ⟨p, hpS, hcp⟩ := (hc.prime.dvd_finsetProd_iff _).mp hprod
    have hpeq := (Nat.prime_dvd_prime_iff_eq hc (hS' p (Finset.mem_of_mem_erase hpS)).1).mp hcp
    exact (Finset.ne_of_mem_erase hpS) hpeq.symm

private lemma seed_shift_structure {a k₀ q : ℕ} {S' : Finset ℕ}
    (ha5 : 5 ≤ a)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p)
    (hbal : ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → ∀ p ∈ S', c ∣ p + 1 → c ∈ S') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → ∀ p ∈ S', ∀ p' ∈ S', c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ∣ ordCompl[q] (2 ^ a + 1) → c ∈ S' ∧ ∀ p ∈ S', ¬ c ∣ 1 + p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc hc2 p hpS hcd
    have h1 : c ∣ 1 + p := by simpa [Nat.add_comm] using hcd
    exact seed_shift_mem hS' hbal hc hc2 (dvd_mul_of_dvd_right (h1.trans (Finset.dvd_prod_of_mem _ hpS)) _)
  · intro c hc hc2 p hpS p' hpS' hd hd'
    by_contra hne
    apply seed_shift_not_sq hS' hbal hc hc2
    have hsub : ({p, p'} : Finset ℕ) ⊆ S' := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hpS
      · rw [Finset.mem_singleton.mp hx]; exact hpS'
    have h1 : (1 + p) * (1 + p') ∣ ∏ x ∈ S', (1 + x) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => 1 + x) hsub
      rwa [Finset.prod_pair hne] at this
    have h2 : c ∣ 1 + p := by simpa [Nat.add_comm] using hd
    have h2' : c ∣ 1 + p' := by simpa [Nat.add_comm] using hd'
    exact dvd_mul_of_dvd_right ((mul_dvd_mul h2 h2').trans h1) _
  · intro c hc hcord
    have hc2 : c ≠ 2 := by
      intro hc2eq
      subst hc2eq
      exact not_two_dvd_pow_add_one (by omega : 1 ≤ a) (hcord.trans (Nat.ordCompl_dvd _ _))
    refine ⟨seed_shift_mem hS' hbal hc hc2 (dvd_mul_of_dvd_left hcord _), ?_⟩
    intro p hpS hcp
    exact seed_shift_not_sq hS' hbal hc hc2
      (mul_dvd_mul hcord (hcp.trans (Finset.dvd_prod_of_mem _ hpS)))

theorem forest_paths {S' : Finset ℕ}
    (hP : ∀ p ∈ S', p.Prime ∧ p ≠ 2)
    (hS1 : ∀ c : ℕ, c.Prime → c ≠ 2 → ∀ p ∈ S', c ∣ p+1 → c ∈ S')
    (hS2 : ∀ c : ℕ, c.Prime → c ≠ 2 → ∀ p ∈ S', ∀ r ∈ S',
      c ∣ p+1 → c ∣ r+1 → p=r) :
    ∃ g : ℕ → ℕ,
      (∀ r ∈ S'.filter (fun r => g r ∉ S'), ∃ k, r+1=2^k) ∧
      (∏ p ∈ S', (1+1/(p:ℚ))) ≤
        (∏ r ∈ (S'.filter (fun r => g r ∉ S')).filter (fun r => r<8191),
          (((r:ℚ)+1)/((r:ℚ)-1))) * (2048/2047) := by
  obtain ⟨g, hg⟩ := SeedForestBase.exists_child
  let β : ℕ → ℚ := fun p => ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hpos : ∀ p ∈ S', 0 < p := fun p hp => (hP p hp).1.pos
  have hB : ∀ p ∈ S', 1 + 1 / (p : ℚ) ≤ β p :=
    fun p hp => SeedForestBase.one_add_le_B (hP p hp).1.two_le
  have hβpos : ∀ p ∈ S', 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [hB p hp]
  have hg1 : ∀ p ∈ S', g p ∈ S' → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgS' : ∀ p ∈ S', g p ≠ 1 → g p ∈ S' := fun p hp h =>
    hS1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2 p hp (hg p).1
  have hpath := SeedForestBase.path_bound g β S'.card S' rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := SeedForestBase.two_mul_le hc.1 hc.2 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact hS2 _ hc.1 hc.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    hB
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
      have hBup : β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := le_rfl
      exact (mul_le_mul_of_nonneg_left hBup h0).trans
        (SeedForestBase.B_step hc.1.two_le
          (SeedForestBase.two_mul_le hc.1 hc.2 (hP p hp).1 (hP p hp).2 (hg p).1)))
  have hleaf : ∀ r ∈ S'.filter (fun r => g r ∉ S'), ∃ k, r + 1 = 2 ^ k := fun r hr => by
    obtain ⟨hrS, hgr⟩ := Finset.mem_filter.mp hr
    by_cases h : g r = 1
    · exact (hg r).2.1 h
    · exact absurd (hgS' r hrS h) hgr
  have hLP : ∀ r ∈ S'.filter (fun r => g r ∉ S'), r ∈ S' :=
    fun r hr => (Finset.mem_filter.mp hr).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (S'.filter (fun r => g r ∉ S'))
    (fun r => r < 8191) β
  have htail : ∏ r ∈ (S'.filter (fun r => g r ∉ S')).filter (fun r => ¬ r < 8191), β r ≤
      2048 / 2047 := by
    have hmemT : ∀ r ∈ (S'.filter (fun r => g r ∉ S')).filter (fun r => ¬ r < 8191),
        r ∈ S'.filter (fun r => g r ∉ S') ∧ 8191 ≤ r := fun r hr => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hr
      exact ⟨h1, by omega⟩
    have htb := SeedForestBase.tail_bound _ _ 8191 rfl (by norm_num) (fun r hr => (hmemT r hr).2)
      (fun r hr r' hr' hlt => by
        obtain ⟨k, hk⟩ := hleaf r (hmemT r hr).1
        obtain ⟨k', hk'⟩ := hleaf r' (hmemT r' hr').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine htb.trans ?_
    norm_num
  have hprodL : ∏ r ∈ S'.filter (fun r => g r ∉ S'), β r ≤
      (∏ r ∈ (S'.filter (fun r => g r ∉ S')).filter (fun r => r < 8191), β r) * (2048 / 2047) := by
    rw [← hsplit]
    exact mul_le_mul_of_nonneg_left htail
      (Finset.prod_nonneg fun r hr => (hβpos r (hLP r (Finset.mem_filter.mp hr).1)).le)
  exact ⟨g, hleaf, hpath.trans hprodL⟩

theorem forest_no_three {S' : Finset ℕ} (h3 : 3 ∉ S')
    (hP : ∀ p ∈ S', p.Prime ∧ p ≠ 2)
    (hS1 : ∀ c : ℕ, c.Prime → c ≠ 2 → ∀ p ∈ S', c ∣ p+1 → c ∈ S')
    (hS2 : ∀ c : ℕ, c.Prime → c ≠ 2 → ∀ p ∈ S', ∀ r ∈ S',
      c ∣ p+1 → c ∣ r+1 → p=r) :
    (∏ p ∈ S', (1+1/(p:ℚ))) ≤ 8388608/5803245 := by
  obtain ⟨g,hleaf,hle⟩ := forest_paths hP hS1 hS2
  let β : ℕ → ℚ := fun p => ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hsub : (S'.filter (fun r => g r ∉ S')).filter (fun r => r < 8191) ⊆
      ({7, 31, 127} : Finset ℕ) := by
    intro r hr
    obtain ⟨hrL, hlt⟩ := Finset.mem_filter.mp hr
    obtain ⟨k, hk⟩ := hleaf r hrL
    have hrS := (Finset.mem_filter.mp hrL).1
    have hms := SeedForestBase.mersenne_small (hP r hrS).1 hk hlt
    rcases hms with rfl | hrest
    · exact (h3 hrS).elim
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hrest
  have h1 : ∀ i ∈ ({7, 31, 127} : Finset ℕ), 1 ≤ β i := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> norm_num [β]
  have hsmall : ∏ r ∈ (S'.filter (fun r => g r ∉ S')).filter (fun r => r < 8191), β r ≤
      β 7 * β 31 * β 127 := by
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun r hr => by
        have hrS := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
        have hp2 : (2 : ℚ) ≤ r := by exact_mod_cast (hP r hrS).1.two_le
        exact div_nonneg (by linarith) (by linarith))
      (fun i hi _ => h1 i hi)
    have e : ∏ r ∈ ({7, 31, 127} : Finset ℕ), β r = β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have hmul := mul_le_mul_of_nonneg_right hsmall (by norm_num : (0 : ℚ) ≤ 2048 / 2047)
  refine hle.trans (hmul.trans ?_)
  norm_num [β]

theorem rat_lower_bound {q k₀ j a : ℕ} {S' : Finset ℕ}
    (hk0 : 2 ≤ k₀) (hka : k₀ ≤ a) (ha5 : 5 ≤ a)
    (hv : (2 ^ a + 1).factorization q = j)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p)
    (hbal : ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p) :
    32 * (q ^ j : ℚ) ≤ 33 * (2 ^ (k₀ - 1) : ℚ) * ∏ p ∈ S', (1 + 1 / (p : ℚ)) := by
  have hsplit : q ^ j * ordCompl[q] (2 ^ a + 1) = 2 ^ a + 1 :=
    hv ▸ Nat.ordProj_mul_ordCompl_eq_self (2 ^ a + 1) q
  have hbal_full : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) =
      2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p := by
    rw [← hsplit]
    calc
      (q ^ j * ordCompl[q] (2 ^ a + 1)) * ∏ p ∈ S', (1 + p)
          = q ^ j * (ordCompl[q] (2 ^ a + 1) * ∏ p ∈ S', (1 + p)) := by ring
      _ = q ^ j * (2 ^ (a + 1 - k₀) * ∏ p ∈ S', p) := by rw [hbal]
      _ = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p := by ring
  have hpow : 2 ^ (k₀ - 1) * 2 ^ (a + 1 - k₀) = 2 ^ a := by
    rw [← pow_add]
    congr 1
    omega
  have h2a32 : 32 ≤ 2 ^ a := by
    calc
      32 = 2 ^ 5 := by decide
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha5
  have hle_mul : 32 * (2 ^ a + 1) ≤ 33 * 2 ^ a := by omega
  have hnat_2a : 32 * q ^ j * (∏ p ∈ S', p) * 2 ^ a ≤
      33 * 2 ^ (k₀ - 1) * (∏ p ∈ S', (1 + p)) * 2 ^ a := by
    calc
      32 * q ^ j * (∏ p ∈ S', p) * 2 ^ a
          = 32 * q ^ j * (∏ p ∈ S', p) * (2 ^ (k₀ - 1) * 2 ^ (a + 1 - k₀)) := by rw [hpow]
      _ = 32 * 2 ^ (k₀ - 1) * (2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p) := by ring
      _ = 32 * 2 ^ (k₀ - 1) * ((2 ^ a + 1) * ∏ p ∈ S', (1 + p)) := by rw [← hbal_full]
      _ = (32 * (2 ^ a + 1)) * (2 ^ (k₀ - 1) * ∏ p ∈ S', (1 + p)) := by ring
      _ ≤ (33 * 2 ^ a) * (2 ^ (k₀ - 1) * ∏ p ∈ S', (1 + p)) :=
          Nat.mul_le_mul_right _ hle_mul
      _ = 33 * 2 ^ (k₀ - 1) * (∏ p ∈ S', (1 + p)) * 2 ^ a := by ring
  have hnat : 32 * q ^ j * (∏ p ∈ S', p) ≤ 33 * 2 ^ (k₀ - 1) * (∏ p ∈ S', (1 + p)) :=
    Nat.le_of_mul_le_mul_right hnat_2a (by positivity)
  have hq_nat : (32 * (q ^ j : ℚ)) * (∏ p ∈ S', (p : ℚ)) ≤
      (33 * (2 ^ (k₀ - 1) : ℚ)) * (∏ p ∈ S', (1 + (p : ℚ))) := by
    have h := (Nat.cast_le (α := ℚ)).mpr hnat
    push_cast at h
    exact h
  have hY : (0 : ℚ) < ∏ p ∈ S', (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (hS' p hp).1.pos
  have hprod_div : (∏ p ∈ S', (1 + (p : ℚ))) / (∏ p ∈ S', (p : ℚ)) =
      ∏ p ∈ S', (1 + 1 / (p : ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hS' p hp).1.ne_zero
    field_simp
    ring
  rw [← hprod_div, mul_div_assoc', le_div_iff₀ hY]
  exact hq_nat

theorem forest_no_three_seven {S' : Finset ℕ} (h3 : 3 ∉ S') (h7 : 7 ∉ S')
    (hP : ∀ p ∈ S', p.Prime ∧ p ≠ 2)
    (hS1 : ∀ c : ℕ, c.Prime → c ≠ 2 → ∀ p ∈ S', c ∣ p+1 → c ∈ S')
    (hS2 : ∀ c : ℕ, c.Prime → c ≠ 2 → ∀ p ∈ S', ∀ r ∈ S',
      c ∣ p+1 → c ∣ r+1 → p=r) :
    (∏ p ∈ S', (1+1/(p:ℚ))) ≤ 2097152/1934415 := by
  obtain ⟨g,hleaf,hle⟩ := forest_paths hP hS1 hS2
  let β : ℕ → ℚ := fun p => ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hsub : (S'.filter (fun r => g r ∉ S')).filter (fun r => r < 8191) ⊆
      ({31, 127} : Finset ℕ) := by
    intro r hr
    obtain ⟨hrL, hlt⟩ := Finset.mem_filter.mp hr
    obtain ⟨k, hk⟩ := hleaf r hrL
    have hrS := (Finset.mem_filter.mp hrL).1
    have hms := SeedForestBase.mersenne_small (hP r hrS).1 hk hlt
    rcases hms with rfl | rfl | hrest
    · exact (h3 hrS).elim
    · exact (h7 hrS).elim
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hrest
  have h1 : ∀ i ∈ ({31, 127} : Finset ℕ), 1 ≤ β i := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> norm_num [β]
  have hsmall : ∏ r ∈ (S'.filter (fun r => g r ∉ S')).filter (fun r => r < 8191), β r ≤
      β 31 * β 127 := by
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun r hr => by
        have hrS := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
        have hp2 : (2 : ℚ) ≤ r := by exact_mod_cast (hP r hrS).1.two_le
        exact div_nonneg (by linarith) (by linarith))
      (fun i hi _ => h1 i hi)
    have e : ∏ r ∈ ({31, 127} : Finset ℕ), β r = β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    rwa [e] at h
  have hmul := mul_le_mul_of_nonneg_right hsmall (by norm_num : (0 : ℚ) ≤ 2048 / 2047)
  refine hle.trans (hmul.trans ?_)
  norm_num [β]


theorem isolated_three_bound {S : Finset ℕ}
    (hP : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hS1 : ∀ c : ℕ, c.Prime → c ≠ 2 → ∀ p ∈ S, c ∣ p+1 → c ∈ S)
    (hS2 : ∀ c : ℕ, c.Prime → c ≠ 2 → ∀ p ∈ S, ∀ r ∈ S,
      c ∣ p+1 → c ∣ r+1 → p=r)
    (h3 : 3 ∈ S) (hisolated : ∀ p ∈ S, ¬3∣p+1) :
    (∏ p ∈ S, (1+1/(p:ℚ))) ≤ 33554432/17409735 := by
  have hno3 := forest_no_three (S' := S.erase 3) (Finset.notMem_erase _ _)
    (fun p hp => hP p (Finset.mem_of_mem_erase hp))
    (fun c hc hc2 p hp hd => by
      have hcS := hS1 c hc hc2 p (Finset.mem_of_mem_erase hp) hd
      apply Finset.mem_erase.mpr
      refine ⟨?_,hcS⟩
      intro he
      subst c
      exact hisolated p (Finset.mem_of_mem_erase hp) hd)
    (fun c hc hc2 p hp r hr hd hd' =>
      hS2 c hc hc2 p (Finset.mem_of_mem_erase hp) r (Finset.mem_of_mem_erase hr) hd hd')
  calc
    (∏ p ∈ S, (1+1/(p:ℚ))) = (4/3 : ℚ)*(∏ p ∈ S.erase 3, (1+1/(p:ℚ))) := by
      rw [← Finset.mul_prod_erase S (fun p => (1+1/(p:ℚ))) h3]
      norm_num
    _ ≤ (4/3 : ℚ)*(8388608/5803245) := mul_le_mul_of_nonneg_left hno3 (by norm_num)
    _ = 33554432/17409735 := by norm_num

theorem odd_seed_three {q j a : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (ha : Odd a) (hv : (2^a+1).factorization q=j) :
    3 ∣ ordCompl[q] (2^a+1) := by
  have hz : 3 ∣ 2^a+1 := by
    obtain ⟨t,ht⟩ := ha
    have he : a=2*t+1 := by omega
    apply Nat.dvd_of_mod_eq_zero
    rw [he,pow_add,pow_mul]
    norm_num [Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
  have hnq : ¬3∣q^j := by
    intro hd
    have h3q := Nat.prime_three.dvd_of_dvd_pow hd
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3q
    omega
  have he : q^j*ordCompl[q] (2^a+1)=2^a+1 :=
    hv ▸ Nat.ordProj_mul_ordCompl_eq_self (2^a+1) q
  have hd : 3∣q^j*ordCompl[q] (2^a+1) := by rw [he]; exact hz
  exact (Nat.prime_three.dvd_mul.mp hd).resolve_left hnq

/-- Odd exponents in the assigned high band cannot enter its upper
dyadic subband. The even and remaining odd cases are not settled. -/
theorem odd_upper_band_excluded {q k₀ j a : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq5 : 5 ≤ q) (hk0 : 2 ≤ k₀) (hka : k₀ ≤ a)
    (ha5 : 5 ≤ a) (haodd : Odd a) (hv : (2^a+1).factorization q=j)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬q∣1+p)
    (hseed : ∀ c : ℕ, c.Prime → c∣ordCompl[q] (2^a+1) →
      c ∈ S ∧ ∀ p ∈ S, ¬c∣1+p)
    (hbal : ordCompl[q] (2^a+1)*(∏ p ∈ S, (1+p)) =
      2^(a+1-k₀)*(∏ p ∈ S, p)) : q^j < 2^k₀ := by
  have h3seed := hseed 3 Nat.prime_three (odd_seed_three hq hq5 haodd hv)
  obtain ⟨hS1,hS2,_⟩ := seed_shift_structure ha5 hS hbal
  have hprod := isolated_three_bound (fun p hp => ⟨(hS p hp).1,(hS p hp).2.1⟩)
    hS1 hS2 h3seed.1 (fun p hp hd => h3seed.2 p hp (by simpa [Nat.add_comm] using hd))
  have hlow := rat_lower_bound hk0 hka ha5 hv hS hbal
  have hKpos : (0:ℚ) < (2:ℚ)^(k₀-1) := by positivity
  have hbound : (q:ℚ)^j < 2*(2:ℚ)^(k₀-1) := by
    have hp := mul_le_mul_of_nonneg_left hprod
      (show (0:ℚ) ≤ 33*(2:ℚ)^(k₀-1) by positivity)
    nlinarith only [hp,hlow,hKpos]
  have he : 2^k₀=2*(2^(k₀-1)) := by
    have hk : k₀-1+1=k₀ := Nat.sub_add_cancel (by omega)
    calc
      2^k₀ = 2^((k₀-1)+1) := congrArg (fun t : ℕ => 2^t) hk.symm
      _ = 2*(2^(k₀-1)) := by rw [pow_succ]; omega
  rw [he]
  exact_mod_cast hbound


theorem isolated_three_no_seven_bound {S : Finset ℕ}
    (hP : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hS1 : ∀ c : ℕ, c.Prime → c ≠ 2 → ∀ p ∈ S, c ∣ p+1 → c ∈ S)
    (hS2 : ∀ c : ℕ, c.Prime → c ≠ 2 → ∀ p ∈ S, ∀ r ∈ S,
      c ∣ p+1 → c ∣ r+1 → p=r)
    (h3 : 3 ∈ S) (h7 : 7 ∉ S) (hisolated : ∀ p ∈ S, ¬3∣p+1) :
    (∏ p ∈ S, (1+1/(p:ℚ))) ≤ 8388608/5803245 := by
  have hno3 := forest_no_three_seven (S' := S.erase 3) (Finset.notMem_erase _ _)
    (fun h => h7 (Finset.mem_of_mem_erase h))
    (fun p hp => hP p (Finset.mem_of_mem_erase hp))
    (fun c hc hc2 p hp hd => by
      have hcS := hS1 c hc hc2 p (Finset.mem_of_mem_erase hp) hd
      apply Finset.mem_erase.mpr
      refine ⟨?_,hcS⟩
      intro he
      subst c
      exact hisolated p (Finset.mem_of_mem_erase hp) hd)
    (fun c hc hc2 p hp r hr hd hd' =>
      hS2 c hc hc2 p (Finset.mem_of_mem_erase hp) r (Finset.mem_of_mem_erase hr) hd hd')
  calc
    (∏ p ∈ S, (1+1/(p:ℚ))) = (4/3 : ℚ)*(∏ p ∈ S.erase 3, (1+1/(p:ℚ))) := by
      rw [← Finset.mul_prod_erase S (fun p => (1+1/(p:ℚ))) h3]
      norm_num
    _ ≤ (4/3 : ℚ)*(2097152/1934415) := mul_le_mul_of_nonneg_left hno3 (by norm_num)
    _ = 8388608/5803245 := by norm_num

theorem odd_forces_seven {q k₀ j a : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq5 : 5 ≤ q) (hk0 : 2 ≤ k₀) (hka : k₀ ≤ a)
    (ha5 : 5 ≤ a) (haodd : Odd a) (hv : (2^a+1).factorization q=j)
    (hband : 3*2^(k₀-1) ≤ 2*q^j)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬q∣1+p)
    (hseed : ∀ c : ℕ, c.Prime → c∣ordCompl[q] (2^a+1) →
      c ∈ S ∧ ∀ p ∈ S, ¬c∣1+p)
    (hbal : ordCompl[q] (2^a+1)*(∏ p ∈ S, (1+p)) =
      2^(a+1-k₀)*(∏ p ∈ S, p)) : 7 ∈ S := by
  by_contra h7
  have h3seed := hseed 3 Nat.prime_three (odd_seed_three hq hq5 haodd hv)
  obtain ⟨hS1,hS2,_⟩ := seed_shift_structure ha5 hS hbal
  have hprod := isolated_three_no_seven_bound (fun p hp => ⟨(hS p hp).1,(hS p hp).2.1⟩)
    hS1 hS2 h3seed.1 h7 (fun p hp hd => h3seed.2 p hp (by simpa [Nat.add_comm] using hd))
  have hlow := rat_lower_bound hk0 hka ha5 hv hS hbal
  have hKpos : (0:ℚ) < (2:ℚ)^(k₀-1) := by positivity
  have hbandQ : 3*(2:ℚ)^(k₀-1) ≤ 2*(q:ℚ)^j := by exact_mod_cast hband
  have hp := mul_le_mul_of_nonneg_left hprod
    (show (0:ℚ) ≤ 33*(2:ℚ)^(k₀-1) by positivity)
  nlinarith only [hp,hlow,hKpos,hbandQ]

theorem seven_not_seed (a : ℕ) : ¬7∣2^a+1 := by
  intro h
  have he : a=3*(a/3)+a%3 := by omega
  have hm := Nat.mod_eq_zero_of_dvd h
  have hr : a%3<3 := Nat.mod_lt _ (by decide)
  rw [he,pow_add,pow_mul] at hm
  interval_cases e : a%3 <;> norm_num [e,Nat.add_mod,Nat.mul_mod,Nat.pow_mod] at hm

theorem large_seven_supplier {a k₀ q : ℕ} {S : Finset ℕ}
    (ha5 : 5 ≤ a) (h3seed : 3∣ordCompl[q] (2^a+1)) (h7 : 7 ∈ S) (h13 : 13 ∉ S)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬q∣1+p)
    (hseed : ∀ c : ℕ, c.Prime → c∣ordCompl[q] (2^a+1) →
      c ∈ S ∧ ∀ p ∈ S, ¬c∣1+p)
    (hbal : ordCompl[q] (2^a+1)*(∏ p ∈ S, (1+p)) =
      2^(a+1-k₀)*(∏ p ∈ S, p)) :
    ∃ p ∈ S, 223 ≤ p ∧ 7∣1+p := by
  have hp7 : Nat.Prime 7 := by decide
  obtain ⟨hS1,_,_⟩ := seed_shift_structure ha5 hS hbal
  have h3 := (hseed 3 Nat.prime_three h3seed).2
  have h5not : 5 ∉ S := by
    intro h5
    exact h3 5 h5 (by decide)
  have hn7 : ¬7∣ordCompl[q] (2^a+1) := by
    intro hd
    apply seven_not_seed a
    rw [← Nat.ordProj_mul_ordCompl_eq_self (2^a+1) q]
    exact dvd_mul_of_dvd_right hd _
  have hd7 : 7∣ordCompl[q] (2^a+1)*(∏ p ∈ S, (1+p)) := by
    rw [hbal]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p => p) h7) _
  have hshift : 7∣∏ p ∈ S, (1+p) := (hp7.dvd_mul.mp hd7).resolve_left hn7
  obtain ⟨p,hp,hd⟩ := (hp7.prime.dvd_finsetProd_iff _).mp hshift
  have hd' : 7∣p+1 := by simpa [Nat.add_comm] using hd
  have hnosq : ¬7*7∣p+1 := by
    intro hs
    apply seed_shift_not_sq hS hbal hp7 (by decide)
    have hs' : 7*7∣1+p := by simpa [Nat.add_comm] using hs
    exact dvd_mul_of_dvd_right (hs'.trans (Finset.dvd_prod_of_mem (fun p => 1+p) hp)) _
  refine ⟨p,hp,?_,hd⟩
  apply SeedForestBase.R7 (hS p hp).1 hd'
  · intro h
    exact h3 p hp (by simpa [Nat.add_comm] using h)
  · intro h
    exact h5not (hS1 5 (by decide) (by decide) p hp h)
  · intro h
    exact h13 (hS1 13 (by decide) (by decide) p hp h)
  · exact hnosq
  · intro he
    subst p
    exact h13 hp


end OddSeedIsolation

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R1.H1.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R1.H1.R1.H2.R1.H1
-- Credit: @yuyongsh
/-!
The original odd band has 3*2^(k0-1) <= 2*q^j and q^j < 3*2^(k0-1).
The helper proofs exclude q^j >= 2^k0 and force 7 into the forest.
If 13 is absent, a supplier of 7 has size at least 223.
The two hypotheses retain finiteness only for the remaining forests,
split according to the presence of 13. Neither remaining finiteness
assertion is claimed proved here. The imported even branch is unaffected.
-/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ q k₀ j : ℕ, q.Prime → 5 ≤ q → 2 ≤ k₀ → 1 ≤ j →
    3 * 2 ^ (k₀ - 1) ≤ 2 * q ^ j → q ^ j < 2 ^ k₀ →
    {a : ℕ | Odd a ∧ k₀ ≤ a ∧ 5 ≤ a ∧ q ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization q = j ∧
      3 ∣ ordCompl[q] (2 ^ a + 1) ∧ 1 < ordCompl[q] (2 ^ a + 1) ∧
      Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ S' : Finset ℕ, 7 ∈ S' ∧ 13 ∈ S' ∧ 3 ∈ S' ∧ 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p ∧ (p = 3 ∨ p % 3 = 1)) ∧
        (∀ c : ℕ, c.Prime → c ∣ ordCompl[q] (2 ^ a + 1) → c ∈ S' ∧ ∀ p ∈ S', ¬ c ∣ 1 + p) ∧
        ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        4 * ∏ p ∈ S'.erase 3, (1 + p) < 9 * ∏ p ∈ S'.erase 3, p ∧
        ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p}.Finite

def H2 : Prop :=
  ∀ q k₀ j : ℕ, q.Prime → 5 ≤ q → 2 ≤ k₀ → 1 ≤ j →
    3 * 2 ^ (k₀ - 1) ≤ 2 * q ^ j → q ^ j < 2 ^ k₀ →
    {a : ℕ | Odd a ∧ k₀ ≤ a ∧ 5 ≤ a ∧ q ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization q = j ∧
      3 ∣ ordCompl[q] (2 ^ a + 1) ∧ 1 < ordCompl[q] (2 ^ a + 1) ∧
      Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ S' : Finset ℕ, 7 ∈ S' ∧ 13 ∉ S' ∧
        (∃ r ∈ S', 223 ≤ r ∧ 7 ∣ 1+r) ∧ 3 ∈ S' ∧ 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p ∧ (p = 3 ∨ p % 3 = 1)) ∧
        (∀ c : ℕ, c.Prime → c ∣ ordCompl[q] (2 ^ a + 1) → c ∈ S' ∧ ∀ p ∈ S', ¬ c ∣ 1 + p) ∧
        ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        4 * ∏ p ∈ S'.erase 3, (1 + p) < 9 * ∏ p ∈ S'.erase 3, p ∧
        ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1.H1 := by
  intro h13 hlarge
  unfold H1 at h13
  unfold H2 at hlarge
  intro q k₀ j hq hq5 hk0 hj hband _htop
  by_cases hsmall : q^j < 2^k₀
  · have hf1 := h13 q k₀ j hq hq5 hk0 hj hband hsmall
    have hf2 := hlarge q k₀ j hq hq5 hk0 hj hband hsmall
    apply (hf1.union hf2).subset
    intro a ha
    rcases ha with ⟨haodd,hka,ha5,hqdvd,hv,h3seed,hd,hsq,S,h3,hcard,hcardup,hSp,hseed,hdiv,hprod,hbal⟩
    have hS0 : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬q∣1+p := by
      intro p hp
      obtain ⟨hpP,hp2,hpq,hpqshift,_⟩ := hSp p hp
      exact ⟨hpP,hp2,hpq,hpqshift⟩
    have h7 := OddSeedIsolation.odd_forces_seven hq hq5 hk0 hka ha5 haodd hv hband hS0 hseed hbal
    by_cases hp13 : 13 ∈ S
    · left
      exact ⟨haodd,hka,ha5,hqdvd,hv,h3seed,hd,hsq,S,h7,hp13,h3,hcard,hcardup,hSp,hseed,hdiv,hprod,hbal⟩
    · right
      have hsupplier := OddSeedIsolation.large_seven_supplier ha5 h3seed h7 hp13 hS0 hseed hbal
      exact ⟨haodd,hka,ha5,hqdvd,hv,h3seed,hd,hsq,S,h7,hp13,hsupplier,h3,hcard,hcardup,hSp,hseed,hdiv,hprod,hbal⟩
  · apply (Set.finite_empty : (∅ : Set ℕ).Finite).subset
    intro a ha
    rcases ha with ⟨haodd,hka,ha5,_hqdvd,hv,_h3seed,_hd,_hsq,S,_h3,_hcard,_hcardup,hSp,hseed,_hdiv,_hprod,hbal⟩
    have hS0 : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬q∣1+p := by
      intro p hp
      obtain ⟨hpP,hp2,hpq,hpqshift,_⟩ := hSp p hp
      exact ⟨hpP,hp2,hpq,hpqshift⟩
    exact False.elim (hsmall (OddSeedIsolation.odd_upper_band_excluded hq hq5 hk0 hka ha5 haodd hv hS0 hseed hbal))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1
