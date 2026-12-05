import OMAStatements.S_oeis_a307764

/-! Michel Lagneau's Erase One Digit conjecture, OEIS A307764. An elementary proof with a kernel-checked finite enumeration. -/

namespace OMA.S_oeis_a307764

/-- Deleting the most significant digit bounds every prime of a term by seven. -/
theorem prime_bound_of_term {m : ℕ} (hm : IsTerm m) (p : ℕ)
    (hp : p.Prime) (hpm : p ∣ m) : p ≤ 7 := by
  have hm0 : m ≠ 0 := by have := hm.1; omega
  let ds := Nat.digits 10 m
  have hds : ds ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm0
  let l := ds.dropLast
  let d := ds.getLast hds
  have hlist : Nat.digits 10 m = l ++ [d] := (List.dropLast_concat_getLast hds).symm
  have hd0 : d ≠ 0 := Nat.getLast_digit_ne_zero 10 hm0
  have hd10 : d < 10 := Nat.digits_lt_base (by decide) (List.getLast_mem hds)
  have hlen : l.length < (Nat.digits 10 m).length := by rw [hlist]; simp
  have hrest : delDigit m l.length = Nat.ofDigits 10 l := by
    simp [delDigit, hlist, List.eraseIdx_append_of_length_le (le_refl l.length)]
  have hsplit : Nat.ofDigits 10 l + 10 ^ l.length * d = m := by
    simpa [hlist, Nat.ofDigits_append] using Nat.ofDigits_digits 10 m
  have hdvd : p ∣ Nat.ofDigits 10 l := by
    rw [← hrest]
    apply Nat.dvd_of_mem_primeFactors
    rw [hm.2 _ hlen]
    exact hp.mem_primeFactors hpm hm0
  have hsum : p ∣ Nat.ofDigits 10 l + 10 ^ l.length * d := hsplit.symm ▸ hpm
  have hprod : p ∣ 10 ^ l.length * d := (Nat.dvd_add_iff_right hdvd).mpr hsum
  have hsmall : p ≤ 10 := by
    rcases hp.dvd_mul.mp hprod with h | h
    · exact Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h)
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) h; omega
  by_contra! hbig
  interval_cases p <;> norm_num at hp

/-- Little-endian index k erases the units digit of c in the number 10^k*c. -/
theorem del_core_unit {c : ℕ} (hc : 0 < c) (k : ℕ) :
    delDigit (10 ^ k * c) k = 10 ^ k * (c / 10) := by
  simp [delDigit, Nat.digits_base_pow_mul (by decide : 1 < 10) hc,
    Nat.digits_def' (by decide : 1 < 10) hc,
    List.eraseIdx_append_of_length_le (show (List.replicate k (0 : ℕ)).length ≤ k by simp),
    Nat.ofDigits_append, Nat.ofDigits_replicate_zero, Nat.ofDigits_digits]

theorem core_and_prefix_smooth {c k : ℕ} (hc : 0 < c) (h : IsTerm (10^k*c)) :
    (∀ p : ℕ, p.Prime → p ∣ c → p ≤ 7) ∧
    (0 < c / 10 → ∀ p : ℕ, p.Prime → p ∣ c / 10 → p ≤ 7) := by
  constructor
  · intro p hp hd
    exact prime_bound_of_term h p hp (dvd_mul_of_dvd_right hd _)
  · intro hq p hp hd
    have hlen : k < (Nat.digits 10 (10^k*c)).length := by
      rw [Nat.digits_base_pow_mul (by decide : 1 < 10) hc, List.length_append,
        List.length_replicate, Nat.digits_def' (by decide : 1 < 10) hc, List.length_cons]
      omega
    have he := h.2 k hlen
    rw [del_core_unit hc] at he
    apply prime_bound_of_term h p hp
    apply Nat.dvd_of_mem_primeFactors
    rw [← he]
    exact hp.mem_primeFactors (dvd_mul_of_dvd_right hd _) (by positivity)

end OMA.S_oeis_a307764

namespace OMA.S_oeis_a307764

private theorem del_ten_zero {n : ℕ} (hn : 0 < n) : delDigit (10 * n) 0 = n := by
  simp [delDigit, Nat.digits_base_mul (by decide : 1 < 10) hn, Nat.ofDigits_digits]

private theorem del_ten_succ {n : ℕ} (hn : 0 < n) (j : ℕ) :
    delDigit (10 * n) (j+1) = 10 * delDigit n j := by
  simp [delDigit, Nat.digits_base_mul (by decide : 1 < 10) hn, Nat.ofDigits_cons]

private theorem repeat_ten_pf (v : ℕ) :
    (10 * (10 * v)).primeFactors = (10 * v).primeFactors := by
  rcases eq_or_ne v 0 with rfl | h
  · simp
  · simp [Nat.primeFactors_mul, h]

private theorem divisibility_after_deletion {c : ℕ} (hc : 0 < c) (i : ℕ) :
    10 ∣ delDigit (10 * (10 * c)) i := by
  have h : 0 < 10 * c := by omega
  cases i with
  | zero => rw [del_ten_zero h]; exact dvd_mul_right ..
  | succ j => rw [del_ten_succ h]; exact dvd_mul_right ..

theorem append_zero_stable {c : ℕ} (hc : 0 < c) :
    IsTerm (10 * (100 * c)) ↔ IsTerm (100 * c) := by
  let n := 100 * c
  have hn : 0 < n := by dsimp [n]; omega
  have hlow : 10 ≤ n := by dsimp [n]; omega
  have hpf : (10 * n).primeFactors = n.primeFactors := by
    simpa [n, ← Nat.mul_assoc] using repeat_ten_pf (10*c)
  have hd (i : ℕ) : (10 * delDigit n i).primeFactors = (delDigit n i).primeFactors := by
    have he : n = 10 * (10 * c) := by dsimp [n]; omega
    obtain ⟨v,hv⟩ : 10 ∣ delDigit n i := by rw [he]; exact divisibility_after_deletion hc i
    rw [hv, repeat_ten_pf]
  change IsTerm (10*n) ↔ IsTerm n
  constructor
  · rintro ⟨_,h⟩
    refine ⟨hlow, fun i hi => ?_⟩
    have hj : i+1 < (Nat.digits 10 (10*n)).length := by
      simpa [Nat.digits_base_mul (by decide : 1 < 10) hn] using hi
    simpa only [del_ten_succ hn, hpf, hd] using h (i+1) hj
  · rintro ⟨_,h⟩
    refine ⟨by omega, fun i hi => ?_⟩
    rw [Nat.digits_base_mul (by decide : 1 < 10) hn, List.length_cons] at hi
    cases i with
    | zero => rw [del_ten_zero hn, hpf]
    | succ j => rw [del_ten_succ hn, hpf, hd]; exact h j (by omega)

theorem tail_stable {c : ℕ} (hc : 0 < c) (j : ℕ) :
    IsTerm (10^(j+2) * c) ↔ IsTerm (100*c) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h1 : 10^(j+1+2)*c = 10 * (100 * (10^j*c)) := by ring
    have h2 : 10^(j+2)*c = 100*(10^j*c) := by ring
    rw [h1, append_zero_stable (c := 10^j*c) (by positivity), ← h2, ih]

local instance (m : ℕ) : Decidable (IsTerm m) := by unfold IsTerm; infer_instance

theorem three_families (j : ℕ) :
    IsTerm (10^(j+2)*25) ∧ IsTerm (10^(j+2)*36) ∧ IsTerm (10^(j+2)*96) := by
  rw [tail_stable (c := 25) (by decide), tail_stable (c := 36) (by decide),
    tail_stable (c := 96) (by decide)]
  decide +kernel

theorem classification_of_core_cases
    (cases : ∀ c k : ℕ, 0 < c → c % 10 ≠ 0 → IsTerm (10^k*c) →
        ¬IsTerm c ∧ ¬IsTerm (10*c) ∧ (IsTerm (100*c) ↔ c = 25 ∨ c = 36 ∨ c = 96))
    (m : ℕ) : IsTerm m ↔ ∃ j : ℕ,
      m = 10^(j+2)*25 ∨ m = 10^(j+2)*36 ∨ m = 10^(j+2)*96 := by
  constructor
  · intro hm
    have hmpos := hm.1
    obtain ⟨k,c,hnod,heq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : m ≠ 0) 10 (by decide)
    have hc : 0 < c := by
      by_contra! hz
      apply hnod
      have hzero : c = 0 := by omega
      simp [hzero]
    have hmod : c % 10 ≠ 0 := fun h => hnod (Nat.dvd_of_mod_eq_zero h)
    rw [heq] at hm ⊢
    have hcases := cases c k hc hmod hm
    rcases k with _ | (_|j)
    · simp only [pow_zero, one_mul] at hm; exact (hcases.1 hm).elim
    · exact (hcases.2.1 (by simpa using hm)).elim
    · obtain h | h | h := hcases.2.2.mp ((tail_stable hc j).mp hm)
      · exact ⟨j, Or.inl (by rw [h])⟩
      · exact ⟨j, Or.inr (Or.inl (by rw [h]))⟩
      · exact ⟨j, Or.inr (Or.inr (by rw [h]))⟩
  · rintro ⟨j,h|h|h⟩
    · exact h ▸ (three_families j).1
    · exact h ▸ (three_families j).2.1
    · exact h ▸ (three_families j).2.2


end OMA.S_oeis_a307764

/-! Enumeration from the membership classification. That classification
is an explicit theorem hypothesis. -/
namespace OMA.S_oeis_a307764

private def listed (i : ℕ) : ℕ :=
  (if i % 3 = 0 then 25 else if i % 3 = 1 then 36 else 96) * 10 ^ (i / 3 + 2)

private theorem block_first (q : ℕ) : listed (3 * q) = 25 * 10 ^ (q + 2) := by
  simp [listed, show 3 * q % 3 = 0 by omega, show 3 * q / 3 = q by omega]

private theorem block_middle (q : ℕ) : listed (3 * q + 1) = 36 * 10 ^ (q + 2) := by
  simp [listed, show (3 * q + 1) % 3 = 1 by omega, show (3 * q + 1) / 3 = q by omega]

private theorem block_last (q : ℕ) : listed (3 * q + 2) = 96 * 10 ^ (q + 2) := by
  simp [listed, show (3 * q + 2) % 3 = 2 by omega, show (3 * q + 2) / 3 = q by omega]

private theorem block_cases (i : ℕ) :
    ∃ q, i = 3 * q ∨ i = 3 * q + 1 ∨ i = 3 * q + 2 := ⟨i / 3, by omega⟩

private theorem listed_strict : StrictMono listed := by
  apply strictMono_nat_of_lt_succ
  intro i
  obtain ⟨q, rfl | rfl | rfl⟩ := block_cases i
  · rw [block_first, block_middle]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  · rw [show 3 * q + 1 + 1 = 3 * q + 2 by omega, block_middle, block_last]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  · rw [show 3 * q + 2 + 1 = 3 * (q + 1) by omega, block_last, block_first,
        show q + 1 + 2 = q + 2 + 1 by omega, pow_succ (10 : ℕ) (q + 2)]
    have hp : 0 < (10 : ℕ) ^ (q + 2) := by positivity
    omega

/-- The index statement with exactly the conclusion of the upstream conjecture. -/
theorem main_of_membership
    (classification : ∀ m, IsTerm m ↔ ∃ q : ℕ, m = 25 * 10 ^ (q + 2) ∨
      m = 36 * 10 ^ (q + 2) ∨ m = 96 * 10 ^ (q + 2)) :
    ∀ n : ℕ, 1 ≤ n →
    a (3 * n - 2) = 25 * 10 ^ (n + 1) ∧ a (3 * n - 1) = 36 * 10 ^ (n + 1) ∧
      a (3 * n) = 96 * 10 ^ (n + 1) := by
  have maps : ∀ i, IsTerm (listed i) := by
    intro i
    apply (classification _).mpr
    obtain ⟨q, rfl | rfl | rfl⟩ := block_cases i
    · exact ⟨q, Or.inl (block_first q)⟩
    · exact ⟨q, Or.inr (Or.inl (block_middle q))⟩
    · exact ⟨q, Or.inr (Or.inr (block_last q))⟩
  have covers : ∀ m, IsTerm m → m ∈ Set.range listed := by
    intro m hm
    obtain ⟨q, rfl | rfl | rfl⟩ := (classification _).mp hm
    · exact ⟨3 * q, block_first q⟩
    · exact ⟨3 * q + 1, block_middle q⟩
    · exact ⟨3 * q + 2, block_last q⟩
  have infiniteTerms : (Set.ofPred IsTerm).Infinite :=
    Set.infinite_of_injective_forall_mem listed_strict.injective maps
  have enumeration (i : ℕ) : Nat.nth IsTerm i = listed i := by
    have h := Nat.nth_comp_of_strictMono (n := i) listed_strict covers
      (fun hf => (infiniteTerms hf).elim)
    have key : Nat.nth (fun j => IsTerm (listed j)) i = i :=
      Nat.nth_of_forall (fun j _ => maps j)
    rw [key] at h
    exact h.symm
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = q + 1 := ⟨n - 1, by omega⟩
  simp only [a, enumeration]
  rw [show 3 * (q + 1) - 2 - 1 = 3 * q by omega,
      show 3 * (q + 1) - 1 - 1 = 3 * q + 1 by omega,
      show 3 * (q + 1) - 1 = 3 * q + 2 by omega,
      block_first, block_middle, block_last]
  exact ⟨rfl, rfl, rfl⟩


end OMA.S_oeis_a307764

namespace OMA.S_oeis_a307764

private theorem four_factorization {c : ℕ} (hc : 0 < c)
    (hs : ∀ p : ℕ, p.Prime → p ∣ c → p ≤ 7) :
    c = 2 ^ c.factorization 2 * 3 ^ c.factorization 3 *
        5 ^ c.factorization 5 * 7 ^ c.factorization 7 := by
  have sub : c.primeFactors ⊆ ({2,3,5,7} : Finset ℕ) := by
    intro p h
    have hp := Nat.prime_of_mem_primeFactors h
    have h7 := hs p hp (Nat.dvd_of_mem_primeFactors h)
    interval_cases p <;> norm_num at *
  calc
    c = ∏ p ∈ c.primeFactors, p ^ c.factorization p := Nat.prod_primeFactors_pow_factorization hc.ne'
    _ = ∏ p ∈ ({2,3,5,7} : Finset ℕ), p ^ c.factorization p := by
      apply Finset.prod_subset sub
      intro p _ h
      have hz : c.factorization p = 0 := Finsupp.notMem_support_iff.mp h
      simp [hz]
    _ = _ := by simp [Finset.prod_insert, mul_assoc]

private theorem exponent_bounds {c : ℕ} (hb : c ≤ 100000000) :
    c.factorization 2 < 28 ∧ c.factorization 3 < 18 ∧
    c.factorization 5 < 13 ∧ c.factorization 7 < 11 :=
  ⟨Nat.lt_succ_of_le (Nat.factorization_le_of_le_pow (hb.trans (by decide))),
   Nat.lt_succ_of_le (Nat.factorization_le_of_le_pow (hb.trans (by decide))),
   Nat.lt_succ_of_le (Nat.factorization_le_of_le_pow (hb.trans (by decide))),
   Nat.lt_succ_of_le (Nat.factorization_le_of_le_pow (hb.trans (by decide)))⟩

private theorem dvd_smooth_cap {c : ℕ} (hc : 0 < c) (hb : c ≤ 100000000)
    (hs : ∀ p : ℕ, p.Prime → p ∣ c → p ≤ 7) : c ∣ 210^27 := by
  obtain ⟨h2,h3,h5,h7⟩ := exponent_bounds hb
  have he := four_factorization hc hs
  nth_rw 1 [he]
  rw [show 210 = 2*3*5*7 from rfl, mul_pow, mul_pow, mul_pow]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega)))
      (pow_dvd_pow _ (by omega))) (pow_dvd_pow _ (by omega))

local instance (m : ℕ) : Decidable (IsTerm m) := by unfold IsTerm; infer_instance

private def coreResult (c : ℕ) : Prop :=
  ¬IsTerm c ∧ ¬IsTerm (10*c) ∧ (IsTerm (100*c) ↔ c = 25 ∨ c = 36 ∨ c = 96)

local instance (c : ℕ) : Decidable (coreResult c) := by unfold coreResult; infer_instance

private def testCore (c : ℕ) : Bool :=
  if c ≤ 100000000 ∧ c % 10 ≠ 0 ∧ (c < 10 ∨ c/10 ∣ 210^27) then decide (coreResult c) else true

private def exponentGrid : Bool :=
  (List.range 28).all fun a => (List.range 18).all fun b =>
    (List.range 13).all fun d => (List.range 11).all fun e =>
      testCore (2^a * 3^b * 5^d * 7^e)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem grid_passes : exponentGrid = true := by decide +kernel

theorem bounded_kernel_cases {c : ℕ} (hc : 0 < c) (hb : c ≤ 100000000) (hd : c % 10 ≠ 0)
    (hs : ∀ p : ℕ, p.Prime → p ∣ c → p ≤ 7)
    (hq : 0 < c / 10 → ∀ p : ℕ, p.Prime → p ∣ c / 10 → p ≤ 7) :
    ¬IsTerm c ∧ ¬IsTerm (10*c) ∧ (IsTerm (100*c) ↔ c = 25 ∨ c = 36 ∨ c = 96) := by
  obtain ⟨h2,h3,h5,h7⟩ := exponent_bounds hb
  have a := List.all_eq_true.mp grid_passes _ (List.mem_range.mpr h2)
  have b := List.all_eq_true.mp a _ (List.mem_range.mpr h3)
  have d := List.all_eq_true.mp b _ (List.mem_range.mpr h5)
  have e := List.all_eq_true.mp d _ (List.mem_range.mpr h7)
  rw [← four_factorization hc hs] at e
  have hpre : c < 10 ∨ c/10 ∣ 210^27 := by
    by_cases hh : c < 10
    · exact Or.inl hh
    · exact Or.inr (dvd_smooth_cap (by omega) (by omega) (hq (by omega)))
  unfold testCore at e
  rw [if_pos ⟨hb, hd, hpre⟩] at e
  exact of_decide_eq_true e


end OMA.S_oeis_a307764

namespace OMA.S_oeis_a307764

theorem main_from_elementary_core_bound
    (bound : ∀ c k : ℕ, 0 < c → c % 10 ≠ 0 → IsTerm (10^k*c) → c ≤ 100000000) :
    ∀ n : ℕ, 1 ≤ n →
    a (3*n-2) = 25*10^(n+1) ∧ a (3*n-1) = 36*10^(n+1) ∧ a (3*n) = 96*10^(n+1) := by
  apply main_of_membership
  intro m
  apply Iff.trans (classification_of_core_cases (fun c k hc hmod ht => ?_) m)
  · simp only [Nat.mul_comm]
  · obtain ⟨hs,hq⟩ := core_and_prefix_smooth hc ht
    exact bounded_kernel_cases hc (bound c k hc hmod ht) hmod hs hq


end OMA.S_oeis_a307764

namespace OMA.S_oeis_a307764

theorem appended_del {c : ℕ} (hc : 0 < c) (i k : ℕ) :
    delDigit (10^k*c) (k+i) = 10^k * delDigit c i := by
  simp [delDigit, Nat.digits_base_pow_mul (by decide : 1 < 10) hc,
    List.eraseIdx_append_of_length_le (show (List.replicate k (0:ℕ)).length ≤ k+i by simp),
    Nat.ofDigits_append, Nat.ofDigits_replicate_zero]

theorem shared_off_ten {c k i p : ℕ} (hc : 0<c) (h : IsTerm (10^k*c))
    (hi : i < (Nat.digits 10 c).length) (hp : p.Prime) (hp10 : ¬p ∣ 10)
    (hy : delDigit c i ≠ 0) : p ∣ c ↔ p ∣ delDigit c i := by
  have hh : k+i < (Nat.digits 10 (10^k*c)).length := by
    simp [Nat.digits_base_pow_mul (by decide : 1<10) hc, hi]
  have he := h.2 _ hh
  rw [appended_del hc] at he
  have hn : ¬p ∣ 10^k := fun f => hp10 (hp.dvd_of_dvd_pow f)
  have hpf (v : ℕ) (hv : v ≠ 0) :
      p ∈ (10^k*v).primeFactors ↔ p ∣ v := by
    rw [Nat.mem_primeFactors_of_ne_zero (by positivity), hp.dvd_mul]
    simp [hp, hn]
  rw [← hpf c (by omega), ← hpf _ hy, he]

theorem short_prefix_data {c k : ℕ} (hc : 100 ≤ c) (h : IsTerm (10^k*c)) :
    (∀ p : ℕ, p.Prime → ¬p ∣ 10 → (p ∣ c ↔ p ∣ c/10)) ∧
    (3 ∣ c → 3 ∣ (c/10)%10) := by
  have hpos : 0<c := by omega
  have hq : 0<c/10 := by omega
  have hds := Nat.digits_def' (by decide : 1<10) hpos
  have hqs := Nat.digits_def' (by decide : 1<10) hq
  have hz : delDigit c 0 = c/10 := by simp [delDigit, hds, Nat.ofDigits_digits]
  have ho : delDigit c 1 = c%10 + 10*(c/100) := by
    simp [delDigit, hds, hqs, Nat.ofDigits_cons, Nat.ofDigits_digits, Nat.div_div_eq_div_mul]
  constructor
  · intro p hp h10
    rw [← hz]
    exact shared_off_ten hpos h (by simp [hds]) hp h10 (by omega)
  · intro hd
    have hy := (shared_off_ten (i:=1) hpos h (by simp [hds,hqs])
      (by decide : Nat.Prime 3) (by decide) (by rw [ho]; omega)).mp hd
    rw [ho] at hy
    have heq : c / 10 / 10 = c / 100 := by rw [Nat.div_div_eq_div_mul]
    have hre := Nat.mod_add_div (c/10) 10
    have hce := Nat.mod_add_div c 10
    rw [heq] at hre
    have hsum : c%10 + 10*(c/100) + (90*(c/100) + 10*((c/10)%10)) = c := by omega
    have hs := (Nat.dvd_add_iff_right hy).mpr (hsum.symm ▸ hd)
    have h90 : 3 ∣ 90*(c/100) := dvd_mul_of_dvd_left (by decide : 3 ∣ 90) _
    have h10 := (Nat.dvd_add_iff_right h90).mpr hs
    exact ((by decide : Nat.Prime 3).dvd_mul.mp h10).resolve_left (by decide)

/-- A deletion retaining the leading and last digits of a core with at least three digits. -/
theorem second_digit_data {c : ℕ} (hc : 100 ≤ c) :
    ∃ i s t y : ℕ, i < (Nat.digits 10 c).length ∧ y = delDigit c i ∧
      y%10=c%10 ∧ 10^s ≤ y ∧ c=y+t*10^s ∧ 0<t ∧ t≤90 ∧ c<100*10^s := by
  let ds := Nat.digits 10 c
  have hne : ds ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  let h := ds.getLast hne
  let pre := ds.dropLast
  have he : Nat.digits 10 c = pre ++ [h] := (List.dropLast_concat_getLast hne).symm
  have hpos : h ≠ 0 := Nat.getLast_digit_ne_zero 10 (by omega)
  have hlt : h < 10 := Nat.digits_lt_base (by decide) (List.getLast_mem hne)
  have hlen := Nat.lt_base_pow_length_digits (m:=c) (by decide : 1<10)
  have hpre : pre ≠ [] := by intro hx; rw [he,hx] at hlen; simp at hlen; omega
  let u := pre.getLast hpre
  let low := pre.dropLast
  have he2 : pre = low ++ [u] := (List.dropLast_concat_getLast hpre).symm
  have he3 : Nat.digits 10 c = low ++ [u,h] := by simp [he,he2]
  have hu : u<10 := Nat.digits_lt_base (m:=c) (by decide) (by simp [he3])
  have hlow : ∀ z ∈ low, z<10 := by
    intro z hz
    exact Nat.digits_lt_base (m:=c) (by decide) (by simp [he3,hz])
  have h0 : low ≠ [] := by intro hx; rw [he3,hx] at hlen; norm_num at hlen; omega
  let s := low.length
  let v := Nat.ofDigits 10 low
  let y := v+10^s*h
  have hv : v<10^s := Nat.ofDigits_lt_base_pow_length (by decide) hlow
  have cy : c=v+10^s*(u+10*h) := by
    simpa [he3, Nat.ofDigits_append, Nat.ofDigits_cons, Nat.ofDigits_digits, s,v] using
      (Nat.ofDigits_digits 10 c).symm
  have s0 : s ≠ 0 := by simpa [s] using h0
  have hz : 10 ∣ 10^s := dvd_pow_self 10 s0
  have hy : y=delDigit c s := by
    simp [delDigit,he3,y,v,s,List.eraseIdx_append_of_length_le (le_refl low.length),
      Nat.ofDigits_append]
  refine ⟨s,s,9*h+u,y,by simp [he3,s],hy,?_,?_,?_,by omega,by omega,?_⟩
  · rw [cy]; dsimp [y]
    simp [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hz]
  · dsimp [y]; have := Nat.le_mul_of_pos_right (10^s) (by omega : 0<h); omega
  · rw [cy]; dsimp [y]; ring
  · have hh : u+10*h ≤ 99 := by omega
    have := Nat.mul_le_mul_left (10^s) hh
    omega

end OMA.S_oeis_a307764

namespace OMA.S_oeis_a307764

private theorem pure_part_le {p r b h s : ℕ} (hp : 0 < p) (hr : p.Coprime r)
    (hh : 0 < h) (hd : p^b ∣ h * (p*r)^s) : p^b ≤ h * p^s := by
  by_cases hb : b ≤ s
  · exact (Nat.pow_le_pow_right hp hb).trans (Nat.le_mul_of_pos_left _ hh)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (by omega : s ≤ b)
  rw [pow_add, mul_pow] at hd
  have hmul : p^s * p^t ∣ p^s * (h * r^s) := by convert hd using 1 <;> ring
  have ht := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < p^s) hmul
  have hle := Nat.le_of_dvd hh ((Nat.Coprime.pow t s hr).dvd_of_dvd_mul_right ht)
  rw [pow_add, mul_comm h]
  exact Nat.mul_le_mul_left _ hle

/-- If the two powers occur at the original and the second-digit deletion, s
is the number of lower digits. Common final digits make them powers of the
same prime. This lemma needs no theorem on S-unit equations. -/
theorem pure_second_digit_bound {p a b h s : ℕ}
    (hp : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7) (hh : 0 < h) (h90 : h ≤ 90)
    (eqn : p^a = p^b + h * 10^s) (hsize : 10^s ≤ p^b) : s ≤ 6 := by
  have hp0 : 0 < p := by rcases hp with rfl|rfl|rfl|rfl <;> decide
  have hab : b ≤ a := by
    by_contra! hn
    have := Nat.pow_le_pow_right hp0 (Nat.le_of_lt hn)
    have : 0 < h*10^s := by positivity
    omega
  have hdiv : p^b ∣ h * 10^s := (Nat.dvd_add_iff_right (dvd_refl _)).mpr
    (eqn ▸ Nat.pow_dvd_pow p hab)
  have hle : p^b ≤ 90*5^s := by
    rcases hp with rfl|rfl|rfl|rfl
    · have h := pure_part_le (p:=2) (r:=5) (by decide) (by decide) hh hdiv
      exact h.trans (Nat.mul_le_mul h90 (Nat.pow_le_pow_left (by decide) s))
    · have h := (Nat.Coprime.pow b s (by decide : Nat.Coprime 3 10)).dvd_of_dvd_mul_right hdiv
      exact (Nat.le_of_dvd hh h).trans (h90.trans (Nat.le_mul_of_pos_right _ (by positivity)))
    · exact (pure_part_le (p:=5) (r:=2) (by decide) (by decide) hh hdiv).trans
        (Nat.mul_le_mul_right _ h90)
    · have h := (Nat.Coprime.pow b s (by decide : Nat.Coprime 7 10)).dvd_of_dvd_mul_right hdiv
      exact (Nat.le_of_dvd hh h).trans (h90.trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have ht : 5^s * 2^s ≤ 5^s * 90 := by
    rw [← mul_pow, mul_comm _ 90]
    exact hsize.trans hle
  have hs := Nat.le_of_mul_le_mul_left ht (by positivity)
  by_contra! hn
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ s)
  omega

theorem pure_core_small (c y p s h A B : ℕ) (hp : p = 2 ∨ p = 5)
    (hC : c = p^A) (hY : y = p^B) (hy : 10^s ≤ y)
    (eqn : c = y + h*10^s) (hh : 0 < h) (h90 : h ≤ 90)
    (hc : c < 100*10^s) : c < 10^8 := by
  subst c
  subst y
  have hp' : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by tauto
  have hs := pure_second_digit_bound hp' hh h90 eqn hy
  have hmax := Nat.pow_le_pow_right (by decide : 0 < 10) hs
  omega


end OMA.S_oeis_a307764

namespace OMA.S_oeis_a307764

/-- Deleting the second digit preserves both terminal divisibility tests.
All other primes agree by the membership hypothesis, even with appended zeros. -/
theorem non_three_small {c k : ℕ} (hc : 100 ≤ c) (hd : c%10 ≠ 0)
    (h : IsTerm (10^k*c)) (h3 : ¬3 ∣ c) : c < 10^8 := by
  obtain ⟨i,s,t,y,hi,hy,hmod,hsize,eqn,ht,ht90,hlt⟩ := second_digit_data hc
  have hpos : 0 < c := by omega
  have hypos : 0 < y := lt_of_lt_of_le (by positivity : 0 < 10^s) hsize
  have hsupp (p : ℕ) (hp : p.Prime) : p ∣ y → p ∣ c := by
    by_cases hp10 : p ∣ 10
    · rcases hp.dvd_mul.mp (show p ∣ 2*5 from hp10) with h2 | h5
      · have hp2 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp h2
        subst p; omega
      · have hp5 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5
        subst p; omega
    · rw [hy]
      exact (shared_off_ten hpos h hi hp hp10 (hy ▸ hypos.ne')).mpr
  have hsmall (p : ℕ) (hp : p.Prime) (hdvd : p ∣ c) :
      p=2 ∨ p=5 ∨ p=7 := by
    have h7 := (core_and_prefix_smooth hpos h).1 p hp hdvd
    have hp3 : p ≠ 3 := fun he => h3 (he ▸ hdvd)
    interval_cases p <;> norm_num at hp <;> omega
  obtain ⟨p,hp,hprime⟩ :
      ∃ p : ℕ, (p=2 ∨ p=3 ∨ p=5 ∨ p=7) ∧ (∀ d, d.Prime → d ∣ c → d=p) := by
    by_cases h7 : 7 ∣ c
    · have hq := ((short_prefix_data hc h).1 7 (by decide) (by decide)).mp h7
      have hlast : c%10 = 7 := by omega
      refine ⟨7, by simp, ?_⟩
      intro d hp hdc
      rcases hsmall d hp hdc with rfl | rfl | rfl <;> omega
    · by_cases h2 : 2 ∣ c
      · refine ⟨2, by simp, ?_⟩
        intro d hp hdc
        rcases hsmall d hp hdc with rfl | rfl | rfl <;> omega
      · refine ⟨5, by simp, ?_⟩
        intro d hp hdc
        rcases hsmall d hp hdc with rfl | rfl | rfl <;> omega
  have hC := Nat.eq_prime_pow_of_unique_prime_dvd hpos.ne' (p:=p)
    (fun {d} hpd hdvd => hprime d hpd hdvd)
  have hY := Nat.eq_prime_pow_of_unique_prime_dvd hypos.ne' (p:=p)
    (fun {d} hpd hdvd => hprime d hpd (hsupp d hpd hdvd))
  have heqn : p^c.primeFactorsList.length = p^y.primeFactorsList.length + t*10^s := by
    simpa only [← hC, ← hY] using eqn
  have hs := pure_second_digit_bound hp ht ht90 heqn (hY ▸ hsize)
  have hmax := Nat.pow_le_pow_right (by decide : 0 < 10) hs
  omega


end OMA.S_oeis_a307764

namespace EraseOneDigit

private def geom (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => a * geom a t + 1

private theorem fact (a t : ℕ) : (a+1)^t = a * geom (a+1) t + 1 := by
  induction t with
  | zero => simp [geom]
  | succ t ih => rw [pow_succ, ih, geom]; ring

private theorem geom_mod (a t m : ℕ) (ha : a % m = 1) :
    geom a t % m = t % m := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [geom, Nat.add_mod, Nat.mul_mod, ha, ih, one_mul, Nat.mod_mod,
      ← Nat.add_mod]

private theorem geom_gt_one (a t : ℕ) (ha : 0 < a) (ht : 1 < t) : 1 < geom a t := by
  obtain ⟨t,rfl⟩ : ∃ u, t = u+2 := ⟨t-2, by omega⟩
  rw [geom, geom]
  exact Nat.succ_lt_succ (Nat.mul_pos ha (Nat.succ_pos _))

private theorem divides_factor {a n p : ℕ} (hap : p ∣ a) :
    p ∣ (a+1)^n - 1 := by
  rw [fact, Nat.add_sub_cancel]
  exact dvd_mul_of_dvd_left hap _

private theorem periodic4 {a : ℕ} (ha : a^4 % 5 = 1) (n : ℕ) :
    a^n %5 = a^(n%4) % 5 := by
  conv_lhs => rw [← Nat.mod_add_div n 4, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod (a^4), ha, one_pow]
  simp

private theorem exponent4 {a e : ℕ} (ha : a=2 ∨ a=3) (h : a^e % 5 = 1) :
    e % 4 = 0 := by
  have hi : e % 4 < 4 := Nat.mod_lt _ (by decide)
  rcases ha with rfl | rfl
  · rw [periodic4 (by decide : 2^4%5=1)] at h
    interval_cases x : e%4 <;> simp_all <;> norm_num at *
  · rw [periodic4 (by decide : 3^4%5=1)] at h
    interval_cases x : e%4 <;> simp_all <;> norm_num at *

/-- The only positive exponent with 3^e-1 divisible by 5 and supported on 2 and 5. -/
theorem three_pow_sub_one_exp {e : ℕ} (hpos : 0 < e) (h5 : 5 ∣ 3^e-1)
    (hs : ∀ p : ℕ, p.Prime → p ∣ 3^e-1 → p=2 ∨ p=5) : e=4 := by
  have hpow : 0 < 3^e := Nat.pow_pos (by decide)
  have hrem : 3^e % 5 = 1 := by rw [Nat.dvd_iff_mod_eq_zero] at h5; omega
  obtain ⟨t,rfl⟩ := Nat.dvd_of_mod_eq_zero (exponent4 (Or.inr rfl) hrem)
  have heven : ¬2 ∣ t := by
    rintro ⟨j,rfl⟩
    have hd : 41 ∣ 3^(4*(2*j))-1 := by
      rw [← Nat.mul_assoc, pow_mul]
      exact divides_factor (a := 6560) (by decide)
    have := hs 41 (by decide) hd; omega
  have hf : ¬5 ∣ t := by
    rintro ⟨j,rfl⟩
    have hd : 11 ∣ 3^(4*(5*j))-1 := by
      rw [← Nat.mul_assoc, pow_mul]
      exact divides_factor (a := 3486784400) (by decide)
    have := hs 11 (by decide) hd; omega
  by_contra! hne
  have hg := geom_gt_one 81 t (by decide) (by omega)
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : geom 81 t ≠ 1)
  have hall : p ∣ 3^(4*t)-1 := by
    rw [pow_mul]
    change p ∣ (80+1)^t - 1
    rw [fact, Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_right hd _
  rcases hs p hp hall with rfl | rfl
  · rw [Nat.dvd_iff_mod_eq_zero, geom_mod 81 t 2 (by decide)] at hd
    exact heven (Nat.dvd_of_mod_eq_zero hd)
  · rw [Nat.dvd_iff_mod_eq_zero, geom_mod 81 t 5 (by decide)] at hd
    exact hf (Nat.dvd_of_mod_eq_zero hd)

theorem two_pow_five_three {e b : ℕ} (h : 2^e = 5*3^b+1) : e=4 := by
  have hrem : 2^e % 5 = 1 := by omega
  obtain ⟨t,rfl⟩ := Nat.dvd_of_mod_eq_zero (exponent4 (Or.inl rfl) hrem)
  have hpow : 3 * geom 16 t = 3^b := by
    rw [pow_mul] at h
    change (15+1)^t = _ at h
    rw [fact] at h
    change 15*geom 16 t + 1 = _ at h
    omega
  have hthree : ¬3 ∣ t := by
    rintro ⟨j,rfl⟩
    have hd : 7 ∣ 2^(4*(3*j))-1 := by
      rw [← Nat.mul_assoc, pow_mul]
      exact divides_factor (a := 4095) (by decide)
    rw [h, Nat.add_sub_cancel] at hd
    rcases (by decide : Nat.Prime 7).dvd_mul.mp hd with h5 | h3
    · exact (by decide : ¬7 ∣ 5) h5
    · exact (by decide : ¬7 ∣ 3) ((by decide : Nat.Prime 7).dvd_of_dvd_pow h3)
  by_contra! hne
  have ht : t ≠ 0 := fun ht => hthree (ht ▸ dvd_zero 3)
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd
    (Nat.ne_of_gt (geom_gt_one 16 t (by decide) (by omega)))
  have hd3 : p ∣ 3^b := hpow ▸ dvd_mul_of_dvd_right hd 3
  have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow hd3)
  subst p
  rw [Nat.dvd_iff_mod_eq_zero, geom_mod 16 t 3 (by decide)] at hd
  exact hthree (Nat.dvd_of_mod_eq_zero hd)

end EraseOneDigit

namespace EraseOneDigit

private abbrev Smooth235 (n : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n → p=2 ∨ p=3 ∨ p=5

private theorem power_three_exp {e q : ℕ} (he : 0 < e) (h5 : 5 ∣ 3^e-1)
    (hd : 3^e-1 ∣ 10*q) (hq : Smooth235 q) : e=4 := by
  apply three_pow_sub_one_exp he h5
  intro p hp h
  have h3 : ¬3 ∣ 3^e-1 := by
    obtain ⟨u,rfl⟩ : ∃ u, e=u+1 := ⟨e-1,by omega⟩
    rw [pow_succ]; have := Nat.pow_pos (by decide : 0<3) (n := u); omega
  rcases hp.dvd_mul.mp (h.trans hd) with hten | hq'
  · rcases hp.dvd_mul.mp (show p ∣ 2*5 from hten) with ht | hf
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp ht)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hf)
  · rcases hq p hp hq' with rfl | rfl | rfl
    · simp
    · exact (h3 h).elim
    · simp

private theorem odd_three_bound {c d e : ℕ} (he : 0<e) (hc : c=d*3^e)
    (hd : d=3 ∨ d=9) (hlast : c%10=d) (hsq : Smooth235 (c/10)) : c<10^8 := by
  have hpow : 0<3^e := Nat.pow_pos (by decide)
  have hm : d*(3^e-1)=10*(c/10) := by
    rcases hd with rfl | rfl <;> omega
  have hdv : 3^e-1 ∣ 10*(c/10) := hm ▸ dvd_mul_left .. 
  have h5p : 5 ∣ d*(3^e-1) := by rw [hm]; omega
  have h5 : 5 ∣ 3^e-1 := ((by decide : Nat.Prime 5).dvd_mul.mp h5p).resolve_left (by
    rcases hd with rfl | rfl <;> decide)
  have hh := power_three_exp he h5 hdv hsq
  subst e
  rcases hd with rfl | rfl <;> omega

private theorem even_three_bound {c q : ℕ} (he : c=10*q+6) (hq : 0<q) (hq3 : 3∣q)
    (htens : 3∣q%10) (hsc : Smooth235 c) (hsq : Smooth235 q) : c<10^8 := by
  obtain ⟨v,rfl⟩ := hq3
  let w := 5*v+1
  have hcw : c=6*w := by dsimp [w]; omega
  have hsw : Smooth235 w := fun p hp hd => hsc p hp (hd.trans ⟨6, by rw [hcw, Nat.mul_comm]⟩)
  have hsv : Smooth235 v := fun p hp hd => hsq p hp (dvd_mul_of_dvd_right hd _)
  by_cases hv2 : 2 ∣ v
  · obtain ⟨e,hp⟩ : ∃ e, w=3^e := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd
      (by dsimp [w]; omega) (by
        intro p hp hd
        rcases hsw p hp hd with rfl | rfl | rfl <;> dsimp [w] at hd <;> omega)⟩
    have hpow : 3^e-1 = 5*v := by dsimp [w] at hp; omega
    have hd : 3^e-1 ∣ 10*(3*v) := by rw [hpow]; exact ⟨6, by ring⟩
    have hh := power_three_exp (q := 3*v) (e := e)
      (by
        by_contra! ht
        have hz : e=0 := by omega
        simp [hz,w] at hp
        omega)
      (by rw [hpow]; exact dvd_mul_right ..) hd hsq
    subst e; omega
  · obtain ⟨b,hv⟩ : ∃ b, v=3^b := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd
      (by omega) (by
        intro p hp hd
        rcases hsv p hp hd with rfl | rfl | rfl <;> omega)⟩
    cases b with
    | zero => simp at hv; omega
    | succ b =>
      have hv3 : 3 ∣ v := by rw [hv,pow_succ]; exact dvd_mul_left ..
      obtain ⟨e,hp⟩ : ∃ e, w=2^e := ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd
        (by dsimp [w]; omega) (by
          intro p hp hd
          rcases hsw p hp hd with rfl | rfl | rfl <;> dsimp [w] at hd <;> omega)⟩
      have hh := two_pow_five_three (b:=b+1) (e:=e) (by rw [←hp, ←hv])
      subst e; omega

/-- Every 3-divisible decimal core meeting the digit and prime restrictions is small. -/
theorem three_core_small {c : ℕ} (hc : 10 ≤ c) (hd : c%10 ≠ 0) (hc3 : 3∣c)
    (hunit : 3∣c%10) (htens : 3∣(c/10)%10)
    (hsc : ∀ p : ℕ, p.Prime → p ∣ c → p=2 ∨ p=3 ∨ p=5)
    (hsq : ∀ p : ℕ, p.Prime → p ∣ c/10 → p=2 ∨ p=3 ∨ p=5) : c < 10^8 := by
  by_cases h6 : c%10=6
  · exact even_three_bound (q:=c/10) (by omega) (by omega) (by omega) htens hsc hsq
  have h39 : c%10=3 ∨ c%10=9 := by omega
  obtain ⟨a,ha⟩ : ∃ a, c=3^a := ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (by
    intro p hp hd
    rcases hsc p hp hd with rfl | rfl | rfl <;> omega)⟩
  have ha3 : 3 ≤ a := by
    by_contra! h
    interval_cases a <;> simp_all <;> norm_num at *
  obtain ⟨u,rfl⟩ : ∃ u, a=u+3 := ⟨a-3,by omega⟩
  rcases h39 with h | h
  · apply odd_three_bound (d:=3) (e:=u+2) (by omega) _ (Or.inl rfl) h hsq
    rw [ha, show u+3=(u+2)+1 by omega, pow_succ, Nat.mul_comm]
  · apply odd_three_bound (d:=9) (e:=u+1) (by omega) _ (Or.inr rfl) h hsq
    rw [ha, show u+3=(u+1)+2 by omega, pow_add]; ring

end EraseOneDigit

namespace OMA.S_oeis_a307764

theorem elementary_core_bound (c k : ℕ) (hc : 0<c) (hd : c%10 ≠ 0)
    (ht : IsTerm (10^k*c)) : c ≤ 100000000 := by
  by_cases hl : 100 ≤ c
  · by_cases h3 : 3 ∣ c
    · obtain ⟨hiff,htens⟩ := short_prefix_data hl ht
      have hq := (hiff 3 (by decide) (by decide)).mp h3
      have hu : 3 ∣ c%10 := by omega
      have h7 : ¬7 ∣ c := by
        intro h7
        have h7q := (hiff 7 (by decide) (by decide)).mp h7
        have h7u : 7 ∣ c%10 := by omega
        have h9 : c%10 < 10 := Nat.mod_lt c (by decide)
        have hlast : c%10 = 7 := by omega
        rw [hlast] at hu
        norm_num at hu
      obtain ⟨hs,hsq⟩ := core_and_prefix_smooth hc ht
      have reduce (n p : ℕ) (hp : p.Prime) (hp7 : p ≤ 7) (hpn : p ∣ n)
          (hn7 : ¬7 ∣ n) : p = 2 ∨ p = 3 ∨ p = 5 := by
        interval_cases p <;> norm_num at * <;> omega
      have small := EraseOneDigit.three_core_small (c:=c) (by omega) hd h3 hu (htens h3)
        (fun p hp hpc => reduce c p hp (hs p hp hpc) hpc h7)
        (fun p hp hpq => reduce _ p hp (hsq (by omega) p hp hpq) hpq
          (fun f => h7 ((hiff 7 (by decide) (by decide)).mpr f)))
      omega
    · exact Nat.le_of_lt (non_three_small hl hd ht h3)
  · omega

theorem elementary_result : ∀ n : ℕ, 1 ≤ n →
    a (3*n-2) = 25*10^(n+1) ∧ a (3*n-1) = 36*10^(n+1) ∧
      a (3*n) = 96*10^(n+1) := main_from_elementary_core_bound elementary_core_bound


end OMA.S_oeis_a307764

theorem OMA.solution : type_of% @OMA.S_oeis_a307764.main :=
  OMA.S_oeis_a307764.elementary_result
