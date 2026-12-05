import OMAStatements.S_oeis_a294925

namespace OMA.R_oeis_a294925_R1

/-- Select a base with a prescribed number of distinct primes, including two. -/
def H1 : Prop := ∀ r : ℕ, 0 < r → ∃ B : ℕ, 0 < B ∧ 2 ∣ B ∧ Squarefree B ∧
  B.primeFactorsList.length = r

/-- A single prime-values instance for the admissible linear forms attached to a base. -/
def H2 : Prop := ∀ B : ℕ, 0 < B → 2 ∣ B → Squarefree B →
  (∀ l : ℕ, l.Prime → ∃ t : ZMod l, t ≠ 0 ∧ t+B ≠ 0 ∧
    ∀ p : ℕ, p.Prime → p ∣ B → (p : ZMod l) + ((B/p : ℕ) : ZMod l)*t ≠ 0) →
  ∃ q : ℕ, q.Prime ∧ (q+B).Prime ∧ ∀ p : ℕ, p.Prime → p ∣ B → (p+(B/p)*q).Prime

lemma admissible (B : ℕ) (evenB : 2 ∣ B) (sf : Squarefree B) (l : ℕ) (hl : l.Prime) :
    ∃ t : ZMod l, t ≠ 0 ∧ t+B ≠ 0 ∧
      ∀ p : ℕ, p.Prime → p ∣ B → (p : ZMod l) + ((B/p : ℕ) : ZMod l)*t ≠ 0 := by
  let : Fact l.Prime := ⟨hl⟩
  by_cases hd : l ∣ B
  · have hz := (ZMod.natCast_eq_zero_iff B l).2 hd
    refine ⟨1,one_ne_zero,by simp [hz],?_⟩
    intro p hp hpd
    have prod : ((B/p : ℕ) : ZMod l) * p = B := by rw [← Nat.cast_mul,Nat.div_mul_cancel hpd]
    by_cases he : p=l
    · subst p
      have hu : ¬ l ∣ B/l := by
        intro h
        have d := Nat.mul_dvd_mul h (dvd_refl l)
        rw [Nat.div_mul_cancel hd] at d
        exact hl.prime.not_unit (sf l d)
      simpa using mt (ZMod.natCast_eq_zero_iff (B/l) l).1 hu
    · have hn : (p : ZMod l) ≠ 0 := by
        rw [Ne,ZMod.natCast_eq_zero_iff]
        exact fun h => he ((Nat.prime_dvd_prime_iff_eq hl hp).1 h).symm
      have hv := (mul_eq_zero.mp (prod.trans hz)).resolve_right hn
      simpa [hv] using hn
  · have hb : (B : ZMod l) ≠ 0 := mt (ZMod.natCast_eq_zero_iff B l).1 hd
    have hchar : ringChar (ZMod l) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      exact fun e => hd (e ▸ evenB)
    obtain ⟨s,hs⟩ := FiniteField.exists_nonsquare hchar
    let t : ZMod l := -s / B
    have eqt : (B : ZMod l)*t = -s := by dsimp [t]; field_simp
    have no (u : ZMod l) : u*u + B*t ≠ 0 := by
      rw [eqt]
      intro h
      exact hs ⟨u,by linear_combination -h⟩
    refine ⟨t,?_,?_,?_⟩
    · intro h
      exact no 0 (by simp [h])
    · intro h
      exact no B (by linear_combination (B : ZMod l)*h)
    · intro p hp hpd h
      have prod : (p : ZMod l)*((B/p : ℕ) : ZMod l) = B := by rw [← Nat.cast_mul,Nat.mul_div_cancel' hpd]
      apply no p
      linear_combination (p : ZMod l)*h - t*prod

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a294925.main := by
  intro bases values n hn
  by_cases one : n=1
  · subst n
    refine ⟨2,by decide,by simp [Nat.primeFactorsList_prime Nat.prime_two],?_⟩
    intro p hp hd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd
    decide
  obtain ⟨B,hB,evenB,sf,len⟩ := bases (n-1) (by omega)
  obtain ⟨q,hq,hqB,rest⟩ := values B hB evenB sf (admissible B evenB sf)
  refine ⟨B*q,Nat.mul_pos hB hq.pos,?_,?_⟩
  · have eq := (Nat.perm_primeFactorsList_mul hB.ne' hq.ne_zero).length_eq
    simp [Nat.primeFactorsList_prime hq,len] at eq
    omega
  · intro p hp hd
    rcases hp.dvd_mul.mp hd with hb|hq'
    · simpa only [Nat.mul_comm B q,Nat.mul_div_assoc q hb,Nat.mul_comm q (B/p)] using rest p hp hb
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq).1 hq'
      simpa [Nat.mul_div_cancel _ hp.pos] using hqB

end OMA.R_oeis_a294925_R1
