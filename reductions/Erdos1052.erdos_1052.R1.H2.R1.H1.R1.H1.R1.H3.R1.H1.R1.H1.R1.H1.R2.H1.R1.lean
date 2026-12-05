import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R2.H1
-- Credit: @Quasar0411

/-!
Every terminal prime l (no q < l of the support with q | l+1) is supplied in one of three ways:
it divides the binary seed 1 + 2^a, or the ternary seed 1 + 3^e, or q + 1 for another prime q
of the support (lemma `supplied`).  Also proved: l + 1 = 2^i * 3^j (lemma `terminal_form`).
The three hypotheses bound the three kinds of terminal primes separately.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1

open scoped Classical

/-- Terminal primes dividing the binary seed `1 + 2^a` are uniformly bounded in number. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 6, 9, 11, 13, 21, 23, 158, 169, 219, 272, 302, 332, 356, 373} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    let S := (n.primeFactors.erase 2).erase 3
    (S.filter fun l => (∀ q ∈ S, ¬ (q < l ∧ q ∣ l+1)) ∧ l ∣ 1 + 2 ^ n.factorization 2).card ≤ K

/-- Terminal primes dividing the ternary seed `1 + 3^e` are uniformly bounded in number. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 6, 9, 11, 13, 21, 23, 158, 169, 219, 272, 302, 332, 356, 373} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    let S := (n.primeFactors.erase 2).erase 3
    (S.filter fun l => (∀ q ∈ S, ¬ (q < l ∧ q ∣ l+1)) ∧ l ∣ 1 + 3 ^ n.factorization 3).card ≤ K

/-- Terminal primes dividing `q + 1` for another prime `q` of the support are uniformly bounded in number. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 6, 9, 11, 13, 21, 23, 158, 169, 219, 272, 302, 332, 356, 373} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    let S := (n.primeFactors.erase 2).erase 3
    (S.filter fun l => (∀ q ∈ S, ¬ (q < l ∧ q ∣ l+1)) ∧ ∃ q ∈ S, q ≠ l ∧ l ∣ q + 1).card ≤ K

theorem prod_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
  OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn

theorem simple_of_mem {n : ℕ} (hsq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    {l : ℕ} (hl : l ∈ (n.primeFactors.erase 2).erase 3) : n.factorization l = 1 := by
  simp only [Finset.mem_erase, Nat.mem_primeFactors] at hl
  obtain ⟨h3, h2, hp, hdvd, hn0⟩ := hl
  have hpos : 0 < n.factorization l := hp.factorization_pos_of_dvd hn0 hdvd
  by_contra hne
  have h2le : 2 ≤ n.factorization l := by omega
  have : l ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hn0).mpr h2le
  exact h3 ((hsq l).mp ⟨hp, h2, this⟩)

/-- For a simple odd prime `l ≠ 3` of `n`, `l + 1` divides `2 * n`, with cofactor the other terms. -/
theorem split_prod {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    {l : ℕ} (hl : l ∈ (n.primeFactors.erase 2).erase 3) :
    (l + 1) * ∏ p ∈ n.primeFactors.erase l, (1 + p ^ n.factorization p) = 2 * n := by
  have hl' : l ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl)
  have h := prod_eq hn
  rw [← Finset.mul_prod_erase n.primeFactors _ hl', simple_of_mem hsq hl] at h
  rw [← h]
  ring

theorem succ_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    {l : ℕ} (hl : l ∈ (n.primeFactors.erase 2).erase 3) : l + 1 ∣ 2 * n :=
  ⟨_, (split_prod hn hsq hl).symm⟩

/-- Every simple prime `l` of `n` is supplied: it divides `1 + 2^a`, or `1 + 3^e`, or `q + 1`
for another simple prime `q`. -/
theorem supplied {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    {l : ℕ} (hl : l ∈ (n.primeFactors.erase 2).erase 3) :
    l ∣ 1 + 2 ^ n.factorization 2 ∨ l ∣ 1 + 3 ^ n.factorization 3 ∨
      ∃ q ∈ (n.primeFactors.erase 2).erase 3, q ≠ l ∧ l ∣ q + 1 := by
  have hl' : l ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl)
  have hlp : l.Prime := Nat.prime_of_mem_primeFactors hl'
  have hld : l ∣ n := Nat.dvd_of_mem_primeFactors hl'
  have hsp := split_prod hn hsq hl
  have h1 : l ∣ (l + 1) * ∏ p ∈ n.primeFactors.erase l, (1 + p ^ n.factorization p) := by
    rw [hsp]; exact Dvd.dvd.mul_left hld 2
  have hnd : ¬ l ∣ l + 1 := by
    intro h
    exact hlp.not_dvd_one ((Nat.dvd_add_right (dvd_refl l)).mp h)
  have h2 : l ∣ ∏ p ∈ n.primeFactors.erase l, (1 + p ^ n.factorization p) :=
    (hlp.dvd_mul.mp h1).resolve_left hnd
  obtain ⟨p, hp, hdp⟩ := (Prime.dvd_finsetProd_iff hlp.prime _).mp h2
  rw [Finset.mem_erase] at hp
  obtain ⟨hpl, hpn⟩ := hp
  by_cases h2p : p = 2
  · subst h2p; exact Or.inl hdp
  by_cases h3p : p = 3
  · subst h3p; exact Or.inr (Or.inl hdp)
  have hpS : p ∈ (n.primeFactors.erase 2).erase 3 := by
    simp only [Finset.mem_erase]; exact ⟨h3p, h2p, hpn⟩
  rw [simple_of_mem hsq hpS, pow_one] at hdp
  exact Or.inr (Or.inr ⟨p, hpS, hpl, by rwa [add_comm] at hdp⟩)

/-- A terminal prime has `l + 1` supported on `{2, 3}`. -/
theorem terminal_prime_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    {l : ℕ} (hl : l ∈ (n.primeFactors.erase 2).erase 3)
    (hterm : ∀ q ∈ (n.primeFactors.erase 2).erase 3, ¬ (q < l ∧ q ∣ l + 1))
    {q : ℕ} (hq : q.Prime) (hdvd : q ∣ l + 1) : q = 2 ∨ q = 3 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hq2, hq3⟩ := hcon
  have hl' : l ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl)
  have hlp : l.Prime := Nat.prime_of_mem_primeFactors hl'
  have hl2 : l ≠ 2 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hl)).1
  have hqn : q ∣ 2 * n := hdvd.trans (succ_dvd hn hsq hl)
  have hqn' : q ∣ n := by
    rcases hq.dvd_mul.mp hqn with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h) hq2
    · exact h
  have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hl').2.2
  have hqS : q ∈ (n.primeFactors.erase 2).erase 3 := by
    simp only [Finset.mem_erase, Nat.mem_primeFactors]
    exact ⟨hq3, hq2, hq, hqn', hn0⟩
  apply hterm q hqS
  refine ⟨?_, hdvd⟩
  have hle : q ≤ l + 1 := Nat.le_of_dvd (by omega) hdvd
  obtain ⟨a, ha⟩ := hlp.odd_of_ne_two hl2
  obtain ⟨b, hb⟩ := hq.odd_of_ne_two hq2
  have hne : q ≠ l := by
    rintro rfl
    exact hq.not_dvd_one ((Nat.dvd_add_right (dvd_refl q)).mp hdvd)
  omega

/-- A terminal prime is of the form `2^i * 3^j - 1`. -/
theorem terminal_form {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    {l : ℕ} (hl : l ∈ (n.primeFactors.erase 2).erase 3)
    (hterm : ∀ q ∈ (n.primeFactors.erase 2).erase 3, ¬ (q < l ∧ q ∣ l + 1)) :
    ∃ i j : ℕ, l + 1 = 2 ^ i * 3 ^ j := by
  have hm : l + 1 ≠ 0 := by omega
  have hsupp : (l + 1).factorization.support ⊆ ({2, 3} : Finset ℕ) := by
    intro p hp
    rw [Nat.support_factorization] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    rcases terminal_prime_dvd hn hsq hl hterm hpp hpd with h | h <;> simp [h]
  refine ⟨(l + 1).factorization 2, (l + 1).factorization 3, ?_⟩
  have h := Nat.prod_factorization_pow_eq_self hm
  rw [Finsupp.prod_of_support_subset _ hsupp _ (fun i _ => pow_zero i),
    Finset.prod_pair (by norm_num)] at h
  exact h.symm

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2.H1 := by
  rintro ⟨K1, h1⟩ ⟨K2, h2⟩ ⟨K3, h3⟩
  refine ⟨K1 + K2 + K3, fun n hn hsq he1 he2 hd1 hd2 hd3 hd4 => ?_⟩
  have a1 := h1 n hn hsq he1 he2 hd1 hd2 hd3 hd4
  have a2 := h2 n hn hsq he1 he2 hd1 hd2 hd3 hd4
  have a3 := h3 n hn hsq he1 he2 hd1 hd2 hd3 hd4
  simp only at a1 a2 a3 ⊢
  set S := (n.primeFactors.erase 2).erase 3 with hS
  have hsub : S.filter (fun l => ∀ q ∈ S, ¬ (q < l ∧ q ∣ l+1)) ⊆
      (S.filter (fun l => (∀ q ∈ S, ¬ (q < l ∧ q ∣ l+1)) ∧ l ∣ 1 + 2 ^ n.factorization 2) ∪
       S.filter (fun l => (∀ q ∈ S, ¬ (q < l ∧ q ∣ l+1)) ∧ l ∣ 1 + 3 ^ n.factorization 3)) ∪
       S.filter (fun l => (∀ q ∈ S, ¬ (q < l ∧ q ∣ l+1)) ∧ ∃ q ∈ S, q ≠ l ∧ l ∣ q + 1) := by
    intro l hl
    rw [Finset.mem_filter] at hl
    obtain ⟨hlS, hterm⟩ := hl
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases supplied hn hsq hlS with h | h | h
    · exact Or.inl (Or.inl ⟨hlS, hterm, h⟩)
    · exact Or.inl (Or.inr ⟨hlS, hterm, h⟩)
    · exact Or.inr ⟨hlS, hterm, h⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ K1 + K2 + K3 := by omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1
