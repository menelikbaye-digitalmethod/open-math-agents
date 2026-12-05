import OMAReductions.R_SternPrime_isSternPrime_iff_R1_H1_R1
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

namespace OMA.R_SternPrime_isSternPrime_iff_R1_H1_R1_H1_R1

private def known : List ℕ := [2,3,17,137,227,977,1187,1493]

private def primeB (q : ℕ) : Bool := decide (2 ≤ q) && decide (q.minFac = q)

private theorem primeB_sound (q : ℕ) : primeB q = true ↔ q.Prime := by
  simp [primeB, Nat.prime_def_minFac]

private def offsetWorks (q b : ℕ) : Bool :=
  decide (2*b^2 < q) && primeB (q-2*b^2)

private def witnessScan (q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | m+1, b => offsetWorks q b || witnessScan q m (b+1)

private def covered (q : ℕ) : Bool :=
  !(primeB q) || known.contains q || witnessScan q 192 1

private def scanBlock : ℕ → ℕ → Bool
  | 0, _ => true
  | m+1, q => covered q && scanBlock m (q+1)

private theorem block_sound (k m q : ℕ) (hk : k < m)
    (h : scanBlock m q = true) : covered (q+k) = true := by
  induction m generalizing q k with
  | zero => omega
  | succ m ih =>
    change (covered q && scanBlock m (q+1)) = true at h
    obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h
    cases k with
    | zero => simpa using h₀
    | succ k =>
      have h := ih k (q+1) (by omega) h₁
      simpa only [Nat.add_assoc, Nat.add_comm 1 k] using h

private theorem scan_sound (q m b : ℕ) (h : witnessScan q m b = true) :
    ∃ k ≥ b, 2*k^2 < q ∧ (q-2*k^2).Prime := by
  induction m generalizing b with
  | zero => simp [witnessScan] at h
  | succ m ih =>
    change (offsetWorks q b || witnessScan q m (b+1)) = true at h
    rcases Bool.or_eq_true_iff.mp h with hb | hb
    · exact ⟨b, le_rfl, by simpa [offsetWorks, Bool.and_eq_true_iff, primeB_sound] using hb⟩
    · obtain ⟨k,hk,hlt,hp⟩ := ih (b+1) hb
      exact ⟨k, by omega, hlt, hp⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem b0 : scanBlock 128 0 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem b1 : scanBlock 128 128 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem b2 : scanBlock 128 256 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem b3 : scanBlock 128 384 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem b4 : scanBlock 128 512 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem b5 : scanBlock 128 640 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem b6 : scanBlock 128 768 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem b7 : scanBlock 128 896 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem b8 : scanBlock 128 1024 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem b9 : scanBlock 128 1152 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem b10 : scanBlock 128 1280 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem b11 : scanBlock 128 1408 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem b12 : scanBlock 128 1536 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem b13 : scanBlock 128 1664 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem b14 : scanBlock 128 1792 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem b15 : scanBlock 128 1920 = true := by decide +kernel

private theorem all_blocks (j : ℕ) (hj : j < 16) : scanBlock 128 (128*j) = true := by
  interval_cases j
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
  · exact b7
  · exact b8
  · exact b9
  · exact b10
  · exact b11
  · exact b12
  · exact b13
  · exact b14
  · exact b15

private theorem accepted_prefix (q : ℕ) (hq : q < 2048) : covered q = true := by
  let j := q / 128
  let r := q % 128
  have hj : j < 16 := by dsimp [j]; omega
  have hr : r < 128 := by dsimp [r]; omega
  have he : 128*j+r = q := by dsimp [j,r]; omega
  exact he ▸ block_sound r 128 (128*j) hr (all_blocks j hj)

private theorem prefix_result (q : ℕ) (hq : q < 2048)
    (hs : SternPrime.IsSternPrime q) : q ∈ known := by
  by_contra hn
  have h := accepted_prefix q hq
  have hp := (primeB_sound q).2 hs.1
  simp [covered, hp, hn] at h
  obtain ⟨k, hkl, hlt, hpr⟩ := scan_sound q 192 1 h
  exact hs.2 ⟨q-2*k^2, k, hpr, hkl, by omega⟩

private theorem two_witness_iff (q : ℕ) (hq : q%3=2) :
    SternPrime.HasPrimePlusTwiceSquare q ↔
      (∃ b : ℕ, 1 ≤ b ∧ q = 3+2*b^2) ∨
      (∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p+18*b^2) := by
  constructor
  · rintro ⟨p,b,hp,hb,he⟩
    by_cases h : b%3=0
    · right
      obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero h
      refine ⟨p,k,hp,by omega,?_⟩
      rw [he,hk]
      ring
    · left
      have hbs : b^2%3=1 := by
        rw [Nat.pow_mod]
        have hh : b%3=1 ∨ b%3=2 := by omega
        rcases hh with hh | hh <;> rw [hh] <;> decide
      have hbmod : (2*b^2)%3 = 2 := by rw [Nat.mul_mod,hbs]
      have hv := congrArg (fun n : ℕ => n%3) he
      rw [hq,Nat.add_mod p, hbmod] at hv
      have hpm : p%3=0 := by omega
      have hp3 : p=3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
        (Nat.dvd_of_mod_eq_zero hpm)).symm
      exact ⟨b,hb,by simpa [hp3] using he⟩
  · rintro (⟨b,hb,he⟩ | ⟨p,b,hp,hb,he⟩)
    · exact ⟨3,b,by decide,hb,he⟩
    · refine ⟨p,3*b,hp,by omega,?_⟩
      rw [he]
      ring

/-- The uncovered residue-one candidates admit a prime-plus-square witness. -/
def H1 : Prop := ∀ q : ℕ, 2048 ≤ q → q < 20000000000000 → q.Prime → q%3=1 →
  SternPrime.HasPrimePlusTwiceSquare q

/-- In residue two, once the explicit p=3 exception is excluded, an admissible
square parameter is divisible by three. -/
def H2 : Prop := ∀ q : ℕ, 2048 ≤ q → q < 20000000000000 → q.Prime → q%3=2 →
  (∀ b : ℕ, 1 ≤ b → q ≠ 3+2*b^2) → ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q=p+18*b^2

theorem main : H1 → H2 → OMA.R_SternPrime_isSternPrime_iff_R1_H1_R1.H1 := by
  intro h1 h2 q hq hs
  by_cases hlow : q < 2048
  · simpa [known] using prefix_result q hlow hs
  exfalso
  have hq' : 2048 ≤ q := by omega
  have hmod : q%3 ≠ 0 := by
    intro hv
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hs.1).mp (Nat.dvd_of_mod_eq_zero hv)
    omega
  by_cases hq1 : q%3=1
  · exact hs.2 (h1 q hq' hq hs.1 hq1)
  · have hq2 : q%3=2 := by omega
    apply hs.2
    apply (two_witness_iff q hq2).2
    by_cases ht : ∃ b : ℕ, 1 ≤ b ∧ q=3+2*b^2
    · exact Or.inl ht
    · exact Or.inr (h2 q hq' hq hs.1 hq2 (by simpa only [not_exists, not_and] using ht))

end OMA.R_SternPrime_isSternPrime_iff_R1_H1_R1_H1_R1
