import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2

-- For a prime power root, follow prime divisors greater than 3 of its successor,
-- then of each succeeding prime plus one. The two root trees are disjoint.
-- In particular at least one misses 7. Each remaining case constrains a
-- single exponent by a test independent of the unknown factorization of n.
-- E.g. the 3-root reaches 7 for e = 3 mod 6; the 2-root reaches it through
-- 13 for a = 6 mod 12, or through 331 and 83 for a = 15 mod 30.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_three_pow S_sq)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    500 < n.factorization 3 →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38,
        39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73, 74,
        76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116, 118,
        121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199,
        202, 206, 209, 211, 212, 214, 218, 223, 226, 227, 229, 233, 236, 239, 241, 244, 247,
        251, 254, 256, 257, 262, 263, 268, 269, 271, 274, 277, 278, 281, 283, 284, 292, 293,
        298, 302, 307, 311, 313, 314, 316, 317, 326, 331, 332, 334, 337, 346, 347, 349, 353,
        356, 358, 361, 367, 373, 379, 382, 383, 386, 388, 389, 394, 397, 398, 401, 404, 409,
        412, 419, 421, 422, 428, 431, 433, 436, 439, 443, 449, 452, 454, 457, 461, 463, 466,
        467, 478, 479, 482, 491} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    n.factorization 3 % 4 = 1 →
    ¬ (∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ 2 ^ (padicValNat 2 n) + 1 ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 3 < y ∧ y ∣ x + 1) p 7) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    500 < n.factorization 3 →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38,
        39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73, 74,
        76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116, 118,
        121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199,
        202, 206, 209, 211, 212, 214, 218, 223, 226, 227, 229, 233, 236, 239, 241, 244, 247,
        251, 254, 256, 257, 262, 263, 268, 269, 271, 274, 277, 278, 281, 283, 284, 292, 293,
        298, 302, 307, 311, 313, 314, 316, 317, 326, 331, 332, 334, 337, 346, 347, 349, 353,
        356, 358, 361, 367, 373, 379, 382, 383, 386, 388, 389, 394, 397, 398, 401, 404, 409,
        412, 419, 421, 422, 428, 431, 433, 436, 439, 443, 449, 452, 454, 457, 461, 463, 466,
        467, 478, 479, 482, 491} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    n.factorization 3 % 4 = 1 →
    ¬ (∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ 1 + 3 ^ (n.factorization 3) ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 3 < y ∧ y ∣ x + 1) p 7) →
    padicValNat 2 n ≤ A

theorem stays_in_set {R : ℕ → ℕ → Prop} {S : ℕ → Prop}
    (closed : ∀ {x y}, S x → R x y → S y) {s t : ℕ}
    (start : S s) (walk : Relation.ReflTransGen R s t) : S t := by
  induction walk with
  | refl => exact start
  | tail _ edge ih => exact closed ih edge

theorem separate_sources {R : ℕ → ℕ → Prop} {S : ℕ → Prop} {s t v : ℕ}
    (closed : ∀ {x y}, S x → R x y → S y) (hs : S s) (ht : S t)
    (different : s ≠ t)
    (sRoot : ∀ {p}, S p → ¬ R p s) (tRoot : ∀ {p}, S p → ¬ R p t)
    (uniqueParent : ∀ {x y z}, S x → S y → R x z → R y z → x = y)
    (left : Relation.ReflTransGen R s v) (right : Relation.ReflTransGen R t v) : False := by
  induction left with
  | refl =>
    rcases right.cases_tail with eq | ⟨p, walk, edge⟩
    · exact different eq
    · exact sRoot (stays_in_set (R := R) (S := S) @closed ht walk) edge
  | tail walk edge ih =>
    rcases right.cases_tail with eq | ⟨p, walk', edge'⟩
    · exact tRoot (stays_in_set (R := R) (S := S) @closed hs walk) (eq ▸ edge)
    · have same := uniqueParent (stays_in_set (R := R) (S := S) @closed hs walk) (stays_in_set (R := R) (S := S) @closed ht walk') edge edge'
      exact ih (same.symm ▸ walk')

theorem roots_disjoint {m e v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^m+1) * (1+3^e) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^e * ∏ p ∈ P, p)
    {s t : ℕ} (sp : s.Prime) (sLarge : 3 < s) (sDiv : s ∣ 2^m+1)
    (tp : t.Prime) (tLarge : 3 < t) (tDiv : t ∣ 1+3^e)
    (left : Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 3 < y ∧ y ∣ x + 1) s v)
    (right : Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 3 < y ∧ y ∣ x + 1) t v) : False := by
  let R := (fun x y : ℕ => y.Prime ∧ 3 < y ∧ y ∣ x + 1)
  have outside {q : ℕ} (large : 3 < q) : q ∉ ({3} : Finset ℕ) := by simp; omega
  obtain ⟨nextMem, twoMem, same, twoOnly, _, _, threeMem, threeOnly⟩ :=
    facts hP prime_dvd_three_pow balance
  apply separate_sources (R := R) (S := fun q => q ∈ P) (s := s) (t := t) (v := v)
  · intro x y hx edge
    obtain ⟨hp, hy, hd⟩ := edge
    exact nextMem y hp (by omega) (outside hy) x hx hd
  · exact twoMem s sp (by omega) (outside sLarge) sDiv
  · exact threeMem t tp (by omega) (outside tLarge) tDiv
  · rintro rfl
    exact S_sq hP prime_dvd_three_pow balance sp (by omega) (outside sLarge)
      ((Nat.mul_dvd_mul sDiv tDiv).trans (dvd_mul_right _ _))
  · intro p hp edge
    exact twoOnly s sp (by omega) (outside sLarge) sDiv p hp edge.2.2
  · intro p hp edge
    exact threeOnly t tp (by omega) (outside tLarge) tDiv p hp edge.2.2
  · intro x y z hx hy ex ey
    exact same z ex.1 (by have := ex.2.1; omega) (outside ex.2.1) x hx y hy ex.2.2 ey.2.2
  · exact left
  · exact right

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, fun n h hiff he hE ha hr => ?_⟩
  by_cases left : (∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ 2 ^ (padicValNat 2 n) + 1 ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 3 < y ∧ y ∣ x + 1) p 7)
  · refine (hB n h hiff he hE ha hr ?_).trans (le_max_right A B)
    rintro ⟨t, tp, tLarge, tDiv, tWalk⟩
    obtain ⟨s, sp, sLarge, sDiv, sWalk⟩ := left
    have hn0 : n ≠ 0 := h.2.ne'
    have h3 : 3 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn0⟩
    have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
      intro r hm h2 h3'
      have prime := Nat.prime_of_mem_primeFactors hm
      have pos := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hm)
      have small : ¬ 2 ≤ n.factorization r := fun high =>
        h3' ((hiff r).mp ⟨prime, h2, (prime.pow_dvd_iff_le_factorization hn0).mpr high⟩)
      omega
    obtain ⟨hP, bal⟩ := kernel_balance_one h h3 (by decide) simple
    rw [Nat.factorization_def n Nat.prime_two] at bal
    exact roots_disjoint hP bal sp sLarge sDiv tp tLarge tDiv sWalk tWalk
  · exact (hA n h hiff he hE ha hr left).trans (le_max_left A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H2_R1
