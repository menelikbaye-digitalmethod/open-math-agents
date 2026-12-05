import OMAReductions.R_oeis_a056921_R1

namespace OMA.R_oeis_a056921_R1_H1_R1

open OMA.S_oeis_a056921

private theorem even_recurrence (k : ℕ) :
    a (2 * (k + 1)) = (k + 1) * a (2 * k + 1) + a (2 * k) := by
  rw [show 2 * (k + 1) = 2 * k + 2 by omega, a]
  rw [if_pos (by omega), show (2 * k + 2) / 2 = k + 1 by omega]

private theorem odd_recurrence (k : ℕ) :
    a (2 * (k + 1) + 1) = a (2 * (k + 1)) + a (2 * k + 1) := by
  rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, a]
  rw [if_neg (by omega), show 2 * k + 1 + 1 = 2 * (k + 1) by omega]

/-- Work modulo p throughout, keeping only the two adjacent residues. -/
private theorem modular_recurrence (p k : ℕ) :
    Nat.rec (motive := fun _ => ℕ × ℕ) (0, 1 % p) (fun j s =>
      let e := ((j + 1) * s.2 + s.1) % p
      (e, (e + s.2) % p)) k = (a (2 * k) % p, a (2 * k + 1) % p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (let s := Nat.rec (motive := fun _ => ℕ × ℕ) (0, 1 % p) (fun j s =>
      let e := ((j + 1) * s.2 + s.1) % p
      (e, (e + s.2) % p)) k
      let e := ((k + 1) * s.2 + s.1) % p
      (e, (e + s.2) % p)) = _
    rw [ih, odd_recurrence, even_recurrence]
    have he : a (2 * k) % p ≡ a (2 * k) [MOD p] := Nat.mod_mod _ _
    have ho : a (2 * k + 1) % p ≡ a (2 * k + 1) [MOD p] := Nat.mod_mod _ _
    have hn := (ho.mul_left (k + 1)).add he
    apply Prod.ext
    · exact hn
    · dsimp only
      rw [Nat.mod_add_mod]
      exact hn.add ho

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem bounded_primes (p : Fin 768) : p.val.Prime → p.val ≠ 2 → p.val ≠ 5 →
    (Nat.rec (motive := fun _ => ℕ × ℕ) (0, 1 % p.val) (fun j s =>
      let e := ((j + 1) * s.2 + s.1) % p.val
      (e, (e + s.2) % p.val)) (p.val / 2)).1 ≠ 0 := by
  let passes (q : ℕ) : Prop := q.Prime → q ≠ 2 → q ≠ 5 →
    (Nat.rec (motive := fun _ => ℕ × ℕ) (0, 1 % q) (fun j s =>
      let e := ((j + 1) * s.2 + s.1) % q
      (e, (e + s.2) % q)) (q / 2)).1 ≠ 0
  change passes p.val
  have block0 : ∀ i : Fin 128, passes (0 * 128 + i.val) := by
    dsimp only [passes]
    decide +kernel
  have block1 : ∀ i : Fin 128, passes (1 * 128 + i.val) := by
    dsimp only [passes]
    decide +kernel
  have block2 : ∀ i : Fin 128, passes (2 * 128 + i.val) := by
    dsimp only [passes]
    decide +kernel
  have block3 : ∀ i : Fin 128, passes (3 * 128 + i.val) := by
    dsimp only [passes]
    decide +kernel
  have block4 : ∀ i : Fin 128, passes (4 * 128 + i.val) := by
    dsimp only [passes]
    decide +kernel
  have block5 : ∀ i : Fin 128, passes (5 * 128 + i.val) := by
    dsimp only [passes]
    decide +kernel
  let i : Fin 128 := ⟨p.val % 128, Nat.mod_lt _ (by decide)⟩
  have hp := p.isLt
  have he : p.val = (p.val / 128) * 128 + i.val := by dsimp [i]; omega
  have blocks : p.val / 128 = 0 ∨ p.val / 128 = 1 ∨ p.val / 128 = 2 ∨ p.val / 128 = 3 ∨
      p.val / 128 = 4 ∨ p.val / 128 = 5 := by omega
  rcases blocks with h | h | h | h | h | h
  · rw [he, h]
    exact block0 i
  · rw [he, h]
    exact block1 i
  · rw [he, h]
    exact block2 i
  · rw [he, h]
    exact block3 i
  · rw [he, h]
    exact block4 i
  · rw [he, h]
    exact block5 i

/-- Odd half-index: for p = 4k + 3 the tested even sequence term is a (4k + 2). -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 768 ≤ p → p % 4 = 3 → ¬ p ∣ a (p - 1)

/-- Even half-index: for p = 4k + 1 the tested even sequence term is a (4k). -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 768 ≤ p → p % 4 = 1 → ¬ p ∣ a (p - 1)

theorem main : H1 → H2 → OMA.R_oeis_a056921_R1.H1 := by
  intro h3 h1 p hp hp2 hp5
  have odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  by_cases small : p < 768
  · have hz := bounded_primes ⟨p, small⟩ hp hp2 hp5
    rw [modular_recurrence, show 2 * (p / 2) = p - 1 by omega] at hz
    exact fun h => hz (Nat.mod_eq_zero_of_dvd h)
  · by_cases h : p % 4 = 3
    · exact h3 p hp (by omega) h
    · exact h1 p hp (by omega) (by omega)

end OMA.R_oeis_a056921_R1_H1_R1
