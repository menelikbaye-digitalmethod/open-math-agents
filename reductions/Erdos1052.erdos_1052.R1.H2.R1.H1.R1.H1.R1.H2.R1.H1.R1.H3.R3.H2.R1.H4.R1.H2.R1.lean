import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1

/-!
# Four successive constraints on the remaining primes after 31 and 61

Starting from the exponent-eleven balance, the first seven remaining primes
end at 1531. The next four end at 6143. A closed catalog then confines all
remaining primes up to 18540 to five values. Four occur and 9343 is absent.
After these cancellations the odd coefficient is
257 · 73 · 127 · 191 · 283 · 6143 · 12241 · 15607 · 16381.

The exponent-eleven census is due to @kaleidoKurt. The starting reduction
was contributed by @RGerhardt-Pressmind.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ (a : ℕ) (R : Finset ℕ), 262 ≤ a →
    (∀ r ∈ R, 61 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^27*(61+1)*(∏ r ∈ R, (r+1)) =
      2^(a+1)*(3^5*257*37*31*61)*(∏ r ∈ R, r) →
    (∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1) →
    (∑ r ∈ R, (r+1).factorization 3) + (61+1 : ℕ).factorization 3 = 5 →
    R.filter (· ≤ 1531) = ({71,73,127,191,283,383,1531} : Finset ℕ)

def H2 : Prop :=
  ∀ (a : ℕ) (R : Finset ℕ), 262 ≤ a →
    (∀ r ∈ R, 1531 < r ∧ r.Prime) →
    ((2^a+1)*2^56*(∏ r ∈ R, (r+1)) = 2^(a+1)*36083261656244343*(∏ r ∈ R, r)) →
    (∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1) →
    (∑ r ∈ R, (r+1).factorization 3) = 1 →
    R.filter (· ≤ 6143) = ({1951,3061,6121,6143} : Finset ℕ) ∧
    (∀ r ∈ R, 6143 < r → r ≤ 18540 → r ∈ ({8191,9343,12241,15607,16381} : Finset ℕ))

def H3 : Prop :=
  ∀ (a : ℕ) (R : Finset ℕ), 262 ≤ a →
    (∀ r ∈ R, 6143 < r ∧ r.Prime) →
    ((2^a+1)*2^74*(∏ r ∈ R, (r+1)) = 2^(a+1)*9447995361601507720523*(∏ r ∈ R, r)) →
    (∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1) →
    (∑ r ∈ R, (r+1).factorization 3) = 0 →
    (∀ r ∈ R, r ≤ 18540 → r ∈ ({8191,9343,12241,15607,16381} : Finset ℕ)) →
    R.filter (· ≤ 18540) = ({8191,12241,15607,16381} : Finset ℕ)

def H4 : Prop :=
  ∀ (a : ℕ) (R : Finset ℕ), 262 ≤ a →
    (∀ r ∈ R, 18540 < r ∧ r.Prime) →
    ((2^a+1)*2^92*(∏ r ∈ R, (r+1)) = 2^(a+1)*2475920873051147320663277711*(∏ r ∈ R, r)) →
    (∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1) →
    (∑ r ∈ R, (r+1).factorization 3) = 0 →
    False

private theorem pass_balance {R F : Finset ℕ} (sub : F ⊆ R) {x y l d l' d' c : ℕ}
    (hc : 0 < c) (hl : l*(∏ p ∈ F, (p+1)) = c*l') (hd : d*(∏ p ∈ F, p) = c*d')
    (bal : x*l*(∏ p ∈ R, (p+1)) = y*d*(∏ p ∈ R, p)) :
    x*l'*(∏ p ∈ R \ F, (p+1)) = y*d'*(∏ p ∈ R \ F, p) := by
  rw [← prod_sdiff (f := fun p : ℕ => p+1) sub,
      ← prod_sdiff (f := fun p : ℕ => p) sub] at bal
  apply Nat.eq_of_mul_eq_mul_left hc
  calc
    _ = x*(c*l')*(∏ p ∈ R \ F, (p+1)) := by ring
    _ = x*l*((∏ p ∈ R \ F, (p+1))*(∏ p ∈ F, (p+1))) := by rw [← hl]; ring
    _ = y*d*((∏ p ∈ R \ F, p)*(∏ p ∈ F, p)) := bal
    _ = y*(c*d')*(∏ p ∈ R \ F,p) := by rw [← hd]; ring
    _ = _ := by ring

private theorem below_removed {R F : Finset ℕ} {L p : ℕ}
    (h : R.filter (· ≤ L) = F) (hp : p ∈ R \ F) : L < p := by
  rcases mem_sdiff.mp hp with ⟨hr,hf⟩
  by_contra! small
  apply hf
  rw [← h]
  exact mem_filter.mpr ⟨hr,small⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 a R ha pr bal unused cost
  have c0 : (∑ p ∈ R,(p+1).factorization 3) = 5 := by
    simpa only [show (61+1 : ℕ).factorization 3 = 0 by decide +kernel, Nat.add_zero] using cost
  have d0 := h1 a R ha pr bal unused cost
  have b0 : (2^a+1)*(2^27*62)*(∏ p ∈ R,(p+1)) = 2^(a+1)*(3^5*257*37*31*61)*(∏ p ∈ R,p) := by
    simpa only [show (61+1 : ℕ)=62 by decide, Nat.mul_assoc] using bal
  let F1 := ({71,73,127,191,283,383,1531} : Finset ℕ)
  let S1 := R \ F1
  have sub1 : F1 ⊆ R := by dsimp only [F1]; rw [← d0]; exact filter_subset _ _
  have p1 (p : ℕ) (hp : p ∈ S1) : 1531 < p ∧ p.Prime :=
    ⟨below_removed d0 hp, (pr p (mem_sdiff.mp hp).1).2.1⟩
  have u1 (p : ℕ) (hp : p ∈ S1) : ¬5 ∣ p+1 ∧ ¬19 ∣ p+1 ∧ ¬257 ∣ p+1 :=
    unused p (mem_sdiff.mp hp).1
  have b1 : (2^a+1)*2^56*(∏ p ∈ S1,(p+1)) = 2^(a+1)*36083261656244343*(∏ p ∈ S1,p) :=
    pass_balance sub1 (c := 2526420051) (by decide) (by decide +kernel) (by decide +kernel) b0
  have c1 : (∑ p ∈ S1,(p+1).factorization 3) = 1 := by
    have h := c0
    rw [← sum_sdiff (f := fun p : ℕ => (p+1).factorization 3) sub1,
        show (∑ p ∈ F1,(p+1).factorization 3) = 4 by decide +kernel] at h
    change (∑ p ∈ S1,(p+1).factorization 3) + 4 = 5 at h
    omega
  obtain ⟨d1, keep⟩ := h2 a S1 ha p1 b1 u1 c1
  let F2 := ({1951,3061,6121,6143} : Finset ℕ)
  let S2 := S1 \ F2
  have sub2 : F2 ⊆ S1 := by dsimp only [F2]; rw [← d1]; exact filter_subset _ _
  have p2 (p : ℕ) (hp : p ∈ S2) : 6143 < p ∧ p.Prime :=
    ⟨below_removed d1 hp, (p1 p (mem_sdiff.mp hp).1).2⟩
  have u2 (p : ℕ) (hp : p ∈ S2) : ¬5 ∣ p+1 ∧ ¬19 ∣ p+1 ∧ ¬257 ∣ p+1 :=
    u1 p (mem_sdiff.mp hp).1
  have b2 : (2^a+1)*2^74*(∏ p ∈ S2,(p+1)) = 2^(a+1)*9447995361601507720523*(∏ p ∈ S2,p) :=
    pass_balance sub2 (c := 857609553) (by decide) (by decide +kernel) (by decide +kernel) b1
  have c2 : (∑ p ∈ S2,(p+1).factorization 3) = 0 := by
    have h := c1
    rw [← sum_sdiff (f := fun p : ℕ => (p+1).factorization 3) sub2,
        show (∑ p ∈ F2,(p+1).factorization 3) = 1 by decide +kernel] at h
    change (∑ p ∈ S2,(p+1).factorization 3) + 1 = 1 at h
    omega
  have d2 := h3 a S2 ha p2 b2 u2 c2 (fun p hp h => keep p (mem_sdiff.mp hp).1 (p2 p hp).1 h)
  let F3 := ({8191,12241,15607,16381} : Finset ℕ)
  let S3 := S2 \ F3
  have sub3 : F3 ⊆ S2 := by dsimp only [F3]; rw [← d2]; exact filter_subset _ _
  have p3 (p : ℕ) (hp : p ∈ S3) : 18540 < p ∧ p.Prime :=
    ⟨below_removed d2 hp, (p2 p (mem_sdiff.mp hp).1).2⟩
  have u3 (p : ℕ) (hp : p ∈ S3) : ¬5 ∣ p+1 ∧ ¬19 ∣ p+1 ∧ ¬257 ∣ p+1 :=
    u2 p (mem_sdiff.mp hp).1
  have b3 : (2^a+1)*2^92*(∏ p ∈ S3,(p+1)) = 2^(a+1)*2475920873051147320663277711*(∏ p ∈ S3,p) :=
    pass_balance sub3 (c := 97817503561) (by decide) (by decide +kernel) (by decide +kernel) b2
  have c3 : (∑ p ∈ S3,(p+1).factorization 3) = 0 := by
    have h := c2
    rw [← sum_sdiff (f := fun p : ℕ => (p+1).factorization 3) sub3,
        show (∑ p ∈ F3,(p+1).factorization 3) = 0 by decide +kernel] at h
    change (∑ p ∈ S3,(p+1).factorization 3) + 0 = 0 at h
    omega
  exact h4 a S3 ha p3 b3 u3 c3

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H2_R1
