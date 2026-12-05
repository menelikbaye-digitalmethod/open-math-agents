import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1

/-!
# Prime-divisor slices of the middle binary-exponent branch

Write `a` for the exponent of 2. In this branch `a ≡ 8 (mod 16)`.
The root 257 is forced by `2^a + 1`, so its successor forces 43, which
then supplies 11. The fixed exponent 764 on 3 forces 41, which supplies 7.
Any further prime chain that supplies 7 or 11 again contradicts the
squarefree odd support of the balance outside 3. Other certificates use a
repeated contribution of 5 or a square divisor of one successor.

The ten new excluded residues are verified below. The remaining odd part
`a / 8` splits according to whether a prime at most 127 divides it.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1

open Finset


private theorem prime_mem_rhs {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ 2^(m+1)*3^e*∏ p ∈ P, p) : r ∈ P := by
  rcases (Nat.Prime.dvd_mul hr).mp hd with ht | hp
  · rcases (Nat.Prime.dvd_mul hr).mp ht with ht | ht
    · exact (hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow ht))).elim
    · exact (hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow ht))).elim
  · obtain ⟨p, hp, hp'⟩ := (Prime.dvd_finsetProd_iff hr.prime (fun p : ℕ => p)).mp hp
    exact ((Nat.prime_dvd_prime_iff_eq hr (hP p hp)).mp hp').symm ▸ hp

private theorem force_from_left {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1)) : r ∈ P :=
  prime_mem_rhs hP hr hr2 hr3 (hE ▸ hd)

private theorem force_from_two {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ 2^m+1) : r ∈ P :=
  force_from_left hP hE hr hr2 hr3 ((hd.mul_right _).mul_right _)

private theorem force_from_three {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ 1+3^e) : r ∈ P :=
  force_from_left hP hE hr hr2 hr3 ((hd.mul_left _).mul_right _)

private theorem force_from_child {m e r p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hp : p ∈ P) (hd : r ∣ p+1) : r ∈ P :=
  force_from_left hP hE hr hr2 hr3
    ((hd.trans (Finset.dvd_prod_of_mem (fun x => x+1) hp)).mul_left _)


private theorem square_in_left {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hleft : r*r ∣ (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1)) : False := by
  have hright : r*r ∣ 2^(m+1)*3^e*∏ p ∈ P, p := hE ▸ hleft
  have hrP := force_from_left hP hE hr hr2 hr3 ((dvd_mul_right r r).trans hleft)
  rw [← Finset.mul_prod_erase P (fun p : ℕ => p) hrP] at hright
  have hcancel : r*r ∣ r * (2^(m+1)*3^e*∏ p ∈ P.erase r, p) := by
    simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hright
  have hErase : r ∈ P.erase r := prime_mem_rhs
    (fun p hp => hP p (Finset.mem_of_mem_erase hp)) hr hr2 hr3
    (Nat.dvd_of_mul_dvd_mul_left hr.pos hcancel)
  exact Finset.notMem_erase r P hErase

private theorem square_successor {m e r q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hq : q ∈ P) (hsq : r*r ∣ q+1) : False :=
  square_in_left hP hE hr hr2 hr3
    ((hsq.trans (Finset.dvd_prod_of_mem (fun p => p+1) hq)).mul_left _)

private theorem collision {m e r a b : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (ha : a ∈ P) (hb : b ∈ P) (hne : a ≠ b) (hda : r ∣ a+1) (hdb : r ∣ b+1) : False := by
  have hPair : ({a,b} : Finset ℕ) ⊆ P := by simp [Finset.insert_subset_iff, ha, hb]
  have hDiv : (a+1)*(b+1) ∣ ∏ p ∈ P, (p+1) := by
    simpa only [Finset.prod_pair hne] using
      (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p+1) hPair)
  exact square_in_left hP hE hr hr2 hr3 (((mul_dvd_mul hda hdb).trans hDiv).mul_left _)

private theorem dvd_pow_add_one_of_odd_multiple {b d m r : ℕ}
    (hm : m % (2*d) = d) (hr : r ∣ b^d+1) : r ∣ b^m+1 := by
  have hIndex : m = d * (2*(m/(2*d))+1) := by
    have h := Nat.mod_add_div m (2*d)
    rw [hm] at h
    calc
      m = d + (2*d)*(m/(2*d)) := h.symm
      _ = d * (2*(m/(2*d))+1) := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm d 2, Nat.add_comm]
  have hOdd : Odd (2*(m/(2*d))+1) := ⟨m/(2*d), rfl⟩
  have hDiv : b^d+1 ∣ b^m+1 := by
    rw [hIndex, pow_mul]
    simpa only [one_pow] using hOdd.nat_add_dvd_pow_add_pow (x := b^d) (y := 1)
  exact hr.trans hDiv


private theorem force_41 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (he : e % 8 = 4) : 41 ∈ P :=
  force_from_three hP hE (by norm_num) (by decide) (by decide) (by
    rw [Nat.add_comm]
    exact dvd_pow_add_one_of_odd_multiple (d := 4) he ⟨2, rfl⟩)


private theorem force_43 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hm : m % 16 = 8) : 43 ∈ P := by
  have p257 : 257 ∈ P := force_from_two hP hE (by norm_num) (by decide) (by decide)
    (dvd_pow_add_one_of_odd_multiple (d := 8) hm ⟨1, rfl⟩)
  exact force_from_child hP hE (by norm_num) (by decide) (by decide) p257 ⟨6, rfl⟩

private theorem force_root {m e D Q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hm : m % (2*D) = D) (hQ : Q.Prime) (hQ2 : Q ≠ 2) (hQ3 : Q ≠ 3)
    (hmod : (2 : ZMod Q)^D + 1 = 0) : Q ∈ P := by
  have hd : Q ∣ 2^D+1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact hmod
  exact force_from_two hP hE hQ hQ2 hQ3 (dvd_pow_add_one_of_odd_multiple hm hd)

set_option maxRecDepth 8192 in
private theorem exclude_232 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hm : m % 16 = 8) (hD : m % (2*232) = 232) : False := by
  have p8353 : 8353 ∈ P := force_root hP hE hD
    (by norm_num) (by decide) (by decide) (by reduce_mod_char)
  have p4177 : 4177 ∈ P := force_from_child hP hE (by norm_num) (by decide) (by decide)
    p8353 ⟨2, rfl⟩
  have p2089 : 2089 ∈ P := force_from_child hP hE (by norm_num) (by decide) (by decide)
    p4177 ⟨2, rfl⟩
  exact collision hP hE (r := 11) (by norm_num) (by decide) (by decide)
    p2089 (force_43 hP hE hm) (by decide) ⟨190, rfl⟩ ⟨4, rfl⟩

set_option maxRecDepth 8192 in
private theorem exclude_248 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hD : m % (2*248) = 248) : False := by
  have p8929 : 8929 ∈ P := force_root hP hE hD
    (by norm_num) (by decide) (by decide) (by reduce_mod_char)
  have p19 : 19 ∈ P := force_from_child hP hE (by norm_num) (by decide) (by decide)
    p8929 ⟨470, rfl⟩
  exact collision hP hE (r := 5) (by norm_num) (by decide) (by decide)
    p19 p8929 (by decide) ⟨4, rfl⟩ ⟨1786, rfl⟩

set_option maxRecDepth 8192 in
private theorem exclude_296 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (hD : m % (2*296) = 296) : False := by
  have p80513 : 80513 ∈ P := force_root hP hE hD
    (by norm_num) (by decide) (by decide) (by reduce_mod_char)
  exact collision hP hE (r := 7) (by norm_num) (by decide) (by decide)
    p80513 (force_41 hP hE he) (by decide) ⟨11502, rfl⟩ ⟨6, rfl⟩

set_option maxRecDepth 8192 in
private theorem exclude_344 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (hD : m % (2*344) = 344) : False := by
  have p4129 : 4129 ∈ P := force_root hP hE hD
    (by norm_num) (by decide) (by decide) (by reduce_mod_char)
  exact collision hP hE (r := 7) (by norm_num) (by decide) (by decide)
    p4129 (force_41 hP hE he) (by decide) ⟨590, rfl⟩ ⟨6, rfl⟩

set_option maxRecDepth 8192 in
private theorem exclude_440 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hD : m % (2*440) = 440) : False := by
  have p47521 : 47521 ∈ P := force_root hP hE hD
    (by norm_num) (by decide) (by decide) (by reduce_mod_char)
  have p23761 : 23761 ∈ P := force_from_child hP hE (by norm_num) (by decide) (by decide)
    p47521 ⟨2, rfl⟩
  exact square_successor hP hE (r := 109) (by norm_num) (by decide) (by decide)
    p23761 ⟨2, rfl⟩

set_option maxRecDepth 8192 in
private theorem exclude_536 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hm : m % 16 = 8) (hD : m % (2*536) = 536) : False := by
  have p4289 : 4289 ∈ P := force_root hP hE hD
    (by norm_num) (by decide) (by decide) (by reduce_mod_char)
  exact collision hP hE (r := 11) (by norm_num) (by decide) (by decide)
    p4289 (force_43 hP hE hm) (by decide) ⟨390, rfl⟩ ⟨4, rfl⟩

set_option maxRecDepth 8192 in
private theorem exclude_712 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (hD : m % (2*712) = 712) : False := by
  have p290497 : 290497 ∈ P := force_root hP hE hD
    (by norm_num) (by decide) (by decide) (by reduce_mod_char)
  have p13 : 13 ∈ P := force_from_child hP hE (by norm_num) (by decide) (by decide)
    p290497 ⟨22346, rfl⟩
  exact collision hP hE (r := 7) (by norm_num) (by decide) (by decide)
    p13 (force_41 hP hE he) (by decide) ⟨2, rfl⟩ ⟨6, rfl⟩

set_option maxRecDepth 8192 in
private theorem exclude_776 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hm : m % 16 = 8) (hD : m % (2*776) = 776) : False := by
  have p782209 : 782209 ∈ P := force_root hP hE hD
    (by norm_num) (by decide) (by decide) (by reduce_mod_char)
  exact collision hP hE (r := 11) (by norm_num) (by decide) (by decide)
    p782209 (force_43 hP hE hm) (by decide) ⟨71110, rfl⟩ ⟨4, rfl⟩

set_option maxRecDepth 8192 in
private theorem exclude_824 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hm : m % 16 = 8) (hD : m % (2*824) = 824) : False := by
  have p19777 : 19777 ∈ P := force_root hP hE hD
    (by norm_num) (by decide) (by decide) (by reduce_mod_char)
  exact collision hP hE (r := 11) (by norm_num) (by decide) (by decide)
    p19777 (force_43 hP hE hm) (by decide) ⟨1798, rfl⟩ ⟨4, rfl⟩

set_option maxRecDepth 8192 in
private theorem exclude_968 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (hD : m % (2*968) = 968) : False := by
  have p30977 : 30977 ∈ P := force_root hP hE hD
    (by norm_num) (by decide) (by decide) (by reduce_mod_char)
  have p1721 : 1721 ∈ P := force_from_child hP hE (by norm_num) (by decide) (by decide)
    p30977 ⟨18, rfl⟩
  exact collision hP hE (r := 7) (by norm_num) (by decide) (by decide)
    p1721 (force_41 hP hE he) (by decide) ⟨246, rfl⟩ ⟨6, rfl⟩

/-- Ten new odd-multiple obstructions for a fixed repeated-prime exponent
congruent to 4 modulo 8 and a binary exponent congruent to 8 modulo 16. -/
private theorem exclude_middle_residues {m e D : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (hm : m % 16 = 8)
    (hD : D ∈ ({232, 248, 296, 344, 440, 536, 712, 776, 824, 968} : Finset ℕ)) : m % (2*D) ≠ D := by
  intro h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_232 hP hE hm h
  · exact exclude_248 hP hE h
  · exact exclude_296 hP hE he h
  · exact exclude_344 hP hE he h
  · exact exclude_440 hP hE h
  · exact exclude_536 hP hE hm h
  · exact exclude_712 hP hE he h
  · exact exclude_776 hP hE hm h
  · exact exclude_824 hP hE hm h
  · exact exclude_968 hP hE he h


private theorem sieve_of_unitary_perfect {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 764) (ha : padicValNat 2 n % 16 = 8) :
    ∀ D ∈ ({232, 248, 296, 344, 440, 536, 712, 776, 824, 968} : Finset ℕ), padicValNat 2 n % (2*D) ≠ D := by
  obtain ⟨P, hP, hE⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.balance_764 hn hs he
  exact fun D hD => exclude_middle_residues (fun p hp => (hP p hp).1) hE (by decide) ha hD

/-- The individual slices where a fixed prime at most 127 divides `a / 8`. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q ≤ 127 →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
      n.factorization 3 = 764 →
      padicValNat 2 n % 16 = 8 →
      padicValNat 2 n % 144 ≠ 72 →
      (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
          51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
          94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
          143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
        padicValNat 2 n % (2 * d) ≠ d) →
      (∀ D ∈ ({232, 248, 296, 344, 440, 536, 712, 776, 824, 968} : Finset ℕ), padicValNat 2 n % (2 * D) ≠ D) →
      q ∣ padicValNat 2 n / 8 →
      padicValNat 2 n ≤ A

/-- The complementary branch where `a / 8` has no prime divisor at most 127. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    padicValNat 2 n % 16 = 8 →
    padicValNat 2 n % 144 ≠ 72 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ D ∈ ({232, 248, 296, 344, 440, 536, 712, 776, 824, 968} : Finset ℕ), padicValNat 2 n % (2 * D) ≠ D) →
    (∀ q : ℕ, q.Prime → q ≤ 127 → ¬ q ∣ padicValNat 2 n / 8) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
  classical
  intro hSmall hRough
  obtain ⟨B, hB⟩ := hRough
  let primes := (Finset.range 128).filter Nat.Prime
  have isSmall {q : ℕ} (hq : q ∈ primes) : q.Prime ∧ q ≤ 127 := by
    obtain ⟨hqRange, hqPrime⟩ := Finset.mem_filter.mp hq
    exact ⟨hqPrime, Nat.le_of_lt_succ (Finset.mem_range.mp hqRange)⟩
  let bound (q : ℕ) : ℕ :=
    if hq : q ∈ primes then (hSmall q (isSmall hq).1 (isSmall hq).2).choose else 0
  refine ⟨max (primes.sup bound) B, ?_⟩
  intro n hn hs he ha ha72 hOld
  have hNew := sieve_of_unitary_perfect hn hs he ha
  by_cases hDiv : ∃ q ∈ primes, q ∣ padicValNat 2 n / 8
  · obtain ⟨q, hq, hqd⟩ := hDiv
    have hqB : padicValNat 2 n ≤ bound q := by
      simpa only [bound, dif_pos hq] using
        (hSmall q (isSmall hq).1 (isSmall hq).2).choose_spec n hn hs he ha ha72 hOld hNew hqd
    exact hqB.trans ((Finset.le_sup (f := bound) hq).trans (le_max_left _ _))
  · have hR : ∀ q : ℕ, q.Prime → q ≤ 127 → ¬ q ∣ padicValNat 2 n / 8 := by
      intro q hq hqLe hqd
      exact hDiv ⟨q, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hqLe), hq⟩, hqd⟩
    exact (hB n hn hs he ha ha72 hOld hNew hR).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
