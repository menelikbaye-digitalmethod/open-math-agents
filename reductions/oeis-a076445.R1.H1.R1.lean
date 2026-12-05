import OMAReductions.R_oeis_a076445_R1

-- Reduction oeis-a076445.R1.H1.R1 of step oeis-a076445.R1.H1
-- Credit: @Alewawa

namespace OMA.R_oeis_a076445_R1_H1_R1

open OMA.S_oeis_a076445

def H1 : Prop :=
  ∀ t : ℕ, Powerful (36 * t * (t + 1) + 7) →
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧
      ((p ∣ 3 * t + 1 ∧ ¬ p ^ 2 ∣ 3 * t + 1) ∨
       (p ∣ 3 * t + 2 ∧ ¬ p ^ 2 ∣ 3 * t + 2))

def H2 : Prop :=
  ∀ a b u v : ℕ, Squarefree a → Squarefree b → a.Coprime b →
    a % 12 = 7 → 1 < b → a ∣ u → b ∣ v →
    (a * u ^ 2) % 36 = 7 → b * v ^ 2 = a * u ^ 2 + 2 →
    ¬ Powerful (a * u ^ 2 + 1)

private lemma squarefree_part {n : ℕ} (hn : Powerful n) :
    ∃ d y : ℕ, Squarefree d ∧ d ∣ y ∧ n = d * y ^ 2 := by
  obtain ⟨d, y, heq, hd⟩ := Nat.sq_mul_squarefree n
  have hy : y ≠ 0 := by
    rintro rfl
    simp at heq
    exact (Nat.ne_of_gt hn.1) heq.symm
  refine ⟨d, y, hd, ?_, by simpa [Nat.mul_comm] using heq.symm⟩
  rw [← Nat.prod_primeFactors_of_squarefree hd, Nat.prod_primeFactors_dvd_iff hy]
  intro p hp
  obtain ⟨hp', hpd, _⟩ := Nat.mem_primeFactors.mp hp
  refine Nat.mem_primeFactors.mpr ⟨hp', ?_, hy⟩
  by_contra hpny
  have hcop := ((hp'.coprime_iff_not_dvd.mpr hpny).pow_left 2).pow_right 2
  have hpn : p ∣ n := heq ▸ dvd_mul_of_dvd_right hpd (y ^ 2)
  have hpsq := hn.2 p hp' hpn
  rw [← heq] at hpsq
  exact Nat.squarefree_iff_prime_squarefree.mp hd p hp'
    (by simpa [pow_two] using hcop.dvd_of_dvd_mul_left hpsq)

private lemma squarefree_part_mod_twelve {a u : ℕ} (h : (a * u ^ 2) % 12 = 7) :
    a % 12 = 7 := by
  rw [Nat.mul_mod, Nat.pow_mod] at h
  have ha := Nat.mod_lt a (by decide : 0 < 12)
  have hu := Nat.mod_lt u (by decide : 0 < 12)
  generalize a % 12 = i at h ha ⊢
  generalize u % 12 = j at h hu
  revert h
  interval_cases i <;> interval_cases j <;> decide

private lemma coprime_gap_two {n : ℕ} (h : n % 2 = 1) : n.Coprime (n + 2) :=
  Nat.coprime_self_add_right.mpr <| Nat.coprime_two_right.mpr ⟨n / 2, by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a076445_R1.H1 := by
  intro h1 h2 n hn
  rintro ⟨hn0, hn1, hn2⟩
  by_cases hs : ∃ r : ℕ, n + 2 = r ^ 2
  · obtain ⟨r, hr⟩ := hs
    have hr3 : 3 ∣ r := Nat.prime_three.dvd_of_dvd_pow (by omega : 3 ∣ r ^ 2)
    have hr2 : ¬ 2 ∣ r := by
      intro h
      have : 2 ∣ r ^ 2 := dvd_pow h (by decide)
      omega
    let t := r / 6
    have hrt : r = 6 * t + 3 := by
      dsimp [t]
      omega
    have hnpoly : n = 36 * t * (t + 1) + 7 := by
      have heq : r ^ 2 = 36 * t * (t + 1) + 7 + 2 := by
        rw [hrt]
        ring
      omega
    have hprod : n + 1 = 4 * ((3 * t + 1) * (3 * t + 2)) := by
      rw [hnpoly]
      ring
    have hcop : (3 * t + 1).Coprime (3 * t + 2) :=
      Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    obtain ⟨p, hp, hp2, hbad⟩ := h1 t (hnpoly ▸ hn0)
    have hfour : (p ^ 2).Coprime 4 := by
      have h := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
      simpa using (h.pow_left 2).pow_right 2
    have hsquare (hd : p ∣ (3 * t + 1) * (3 * t + 2)) :
        p ^ 2 ∣ (3 * t + 1) * (3 * t + 2) := by
      apply hfour.dvd_of_dvd_mul_left
      rw [← hprod]
      exact hn1.2 p hp (hprod ▸ dvd_mul_of_dvd_right hd 4)
    rcases hbad with ⟨hd, hnd⟩ | ⟨hd, hnd⟩
    · have hother : p.Coprime (3 * t + 2) := hcop.of_dvd_left hd
      exact hnd ((hother.pow_left 2).dvd_of_dvd_mul_right (hsquare (dvd_mul_of_dvd_left hd _)))
    · have hother : p.Coprime (3 * t + 1) := (hcop.of_dvd_right hd).symm
      exact hnd ((hother.pow_left 2).dvd_of_dvd_mul_left (hsquare (dvd_mul_of_dvd_right hd _)))
  · obtain ⟨a, u, ha, hau, hnu⟩ := squarefree_part hn0
    obtain ⟨b, v, hb, hbv, hnv⟩ := squarefree_part hn2
    have hb' : 1 < b := by
      by_contra! h
      have hb1 : b = 1 := by
        have := hb.ne_zero
        omega
      exact hs ⟨v, by simpa [hb1] using hnv⟩
    have hab : a.Coprime b :=
      (coprime_gap_two (by omega : n % 2 = 1)).of_dvd
        ⟨u ^ 2, hnu⟩ ⟨v ^ 2, hnv⟩
    have hamod : a % 12 = 7 := squarefree_part_mod_twelve (hnu ▸ (by omega : n % 12 = 7))
    exact h2 a b u v ha hb hab hamod hb' hau hbv (hnu ▸ hn)
      (by rw [← hnv, ← hnu]) (hnu ▸ hn1)

end OMA.R_oeis_a076445_R1_H1_R1
