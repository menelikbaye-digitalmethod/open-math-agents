import OMAReductions.R_OeisA109908_conjecture_R1

/-! A109908, even inputs. Write the prime candidate as t² − d² − 1,
where d = t − 2j is an offset with the same parity as t. Every composite
candidate has a prime divisor below t. The two tails therefore ask whether
the forbidden square residues cover every offset of the required parity.
The finite prefix through t = 128 is checked directly. -/

namespace OMA.R_OeisA109908_conjecture_R1_H2_R1

/-- Sieve the even offsets at even half-size, after the outer two candidates fail. -/
def H1 : Prop :=
  ∀ m : ℕ, 128 < 2*m → ¬ (8*m-5).Prime → ¬ (16*m-17).Prime →
    ∃ s < m, ∀ q : ℕ, q.Prime → q < 2*m →
      ((2*s)^2+1) % q ≠ (2*m)^2 % q

/-- Sieve the odd offsets at odd half-size with the same outer candidates removed. -/
def H2 : Prop :=
  ∀ m : ℕ, 128 < 2*m+1 → ¬ (8*m-1).Prime → ¬ (16*m-9).Prime →
    ∃ s < m, ∀ q : ℕ, q.Prime → q < 2*m+1 →
      ((2*s+1)^2+1) % q ≠ (2*m+1)^2 % q

private theorem from_offset {t j d : ℕ} (hj : 0 < j) (hoff : t = 2*j+d)
    (sieve : ∀ q : ℕ, q.Prime → q < t → (d^2+1)%q ≠ t^2%q) :
    ∃ j p : ℕ, 0 < j ∧ 2*j ≤ t ∧ p.Prime ∧ p+1 = 4*j*(t-j) := by
  let p := 4*j*(t-j)-1
  have htj : t-j = j+d := by omega
  have hpos : 0 < t-j := by omega
  have hmul : 0 < j*(t-j) := Nat.mul_pos hj hpos
  have hp : p+1 = 4*j*(t-j) := by dsimp [p]; rw [Nat.mul_assoc]; omega
  have hp2 : 1 < p := by rw [Nat.mul_assoc] at hp; omega
  have hid : t^2 = p + (d^2+1) := by
    rw [htj] at hp
    rw [hoff]
    nlinarith only [hp]
  refine ⟨j, p, hj, by omega, ?_, hp⟩
  by_contra hn
  let q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hsmall : q^2 ≤ p := Nat.minFac_sq_le_self (by omega) hn
  have hqt : q < t := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  apply sieve q hq hqt
  rw [hid, Nat.add_mod p (d^2+1) q, Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p), zero_add, Nat.mod_mod]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem finite_range (t : ℕ) (lo : 2 ≤ t) (hi : t ≤ 128) :
    ∃ j : ℕ, 0 < j ∧ 2*j ≤ t ∧ (4*j*(t-j)-1).Prime := by
  interval_cases t <;> first
  | (refine ⟨1, ?_⟩; norm_num; done)
  | (refine ⟨2, ?_⟩; norm_num; done)
  | (refine ⟨3, ?_⟩; norm_num; done)
  | (refine ⟨4, ?_⟩; norm_num; done)
  | (refine ⟨5, ?_⟩; norm_num; done)
  | (refine ⟨6, ?_⟩; norm_num; done)
  | (refine ⟨7, ?_⟩; norm_num; done)
  | (refine ⟨8, ?_⟩; norm_num; done)
  | (refine ⟨10, ?_⟩; norm_num; done)
  | (refine ⟨11, ?_⟩; norm_num; done)
  | (refine ⟨12, ?_⟩; norm_num; done)

theorem main : H1 → H2 → OMA.R_OeisA109908_conjecture_R1.H2 := by
  intro evenTail oddTail t ht _ houter
  by_cases small : t ≤ 128
  · obtain ⟨j, hj, hb, hprime⟩ := finite_range t (by omega) small
    refine ⟨j, _, hj, hb, hprime, ?_⟩
    have := Nat.mul_pos hj (show 0 < t-j by omega)
    rw [Nat.mul_assoc]
    omega
  by_cases hsecond : (8*t-17).Prime
  · exact ⟨2, 8*t-17, by decide, by omega, hsecond, by omega⟩
  let m := t / 2
  rcases (show t = 2*m ∨ t = 2*m+1 by dsimp [m]; omega) with he | ho
  · obtain ⟨s, hs, hv⟩ := evenTail m (by omega)
      (by rwa [show 8*m-5 = 4*t-5 by omega])
      (by rwa [show 16*m-17 = 8*t-17 by omega])
    exact from_offset (j := m-s) (d := 2*s) (by omega) (by omega) (he ▸ hv)
  · obtain ⟨s, hs, hv⟩ := oddTail m (by omega)
      (by rwa [show 8*m-1 = 4*t-5 by omega])
      (by rwa [show 16*m-9 = 8*t-17 by omega])
    exact from_offset (j := m-s) (d := 2*s+1) (by omega) (by omega) (ho ▸ hv)

end OMA.R_OeisA109908_conjecture_R1_H2_R1
