import OMAStatements.S_oeis_a278554
import Mathlib

/-!
# OEIS A278554: a block occurs in the squarefree indicator sequence exactly when it is admissible, and the counts agree

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Necessity: if the word occurs at m, the positions i with p^2 | m + i form a residue class of zeros.
Sufficiency, for an admissible word of length n >= 1 with one-positions I and zero-positions J, and
P = 4n: (1) for each prime p <= P choose a residue r_p modulo p^2 containing no position of I
(admissibility if p^2 <= n, otherwise r_p = n) and require m = -r_p mod p^2; (2) give each j in J
its own prime q_j > P and require m = -j mod q_j^2, which forces the zeros and cannot hit a position
of I because |i - j| < n < q_j^2; (3) by the Chinese remainder theorem the starts are m_t = b + M t
with M the product of the squares used; (4) with C = M + n, T = 16 n^2 C^2, H = 4 n C^2, every m_t +
i with t < T is at most H^2, so only primes p <= H outside the chosen set (all > P) can spoil a one-
position; each pair (i, p) excludes at most T/p^2 + 1 values of t, and sum_{k > P} 1/k^2 <= 1/P, so
at most n T / P + n H = T/2 < T values of t are excluded. A surviving t gives an occurrence of the
word.
-/

open OMA.S_oeis_a278554

namespace OMA.A278554Proof

lemma neg_residue (a d : ℕ) (hd : 0 < d) : d ∣ a + (d - a % d) := by
  apply Nat.dvd_iff_mod_eq_zero.mpr
  calc
    (a + (d - a % d)) % d = (a % d + (d - a % d)) % d := by
      simp [Nat.add_mod]
    _ = 0 := by rw [Nat.add_sub_of_le (Nat.mod_lt a hd).le, Nat.mod_self]

lemma residue_of_dvd {b r i d : ℕ} (hr : r < d)
    (hb : d ∣ b + r) (hi : d ∣ b + i) : i % d = r := by
  have h : Nat.ModEq d (b + i) (b + r) :=
    hi.modEq_zero_nat.trans hb.modEq_zero_nat.symm
  have h' := Nat.ModEq.add_left_cancel' b h
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hr] using h'

lemma occurs_admissible {n : ℕ} {w : Fin n → Bool} (h : Occurs w) :
    Admissible w := by
  obtain ⟨m, _, hm⟩ := h
  intro p hp _
  have hd : 0 < p ^ 2 := pow_pos hp.pos _
  let r := (p ^ 2 - m % p ^ 2) % p ^ 2
  refine ⟨r, Nat.mod_lt _ hd, ?_⟩
  intro i hi
  have hdiv : p ^ 2 ∣ m + i.val := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    have hzero := Nat.dvd_iff_mod_eq_zero.mp (neg_residue m (p ^ 2) hd)
    simpa [Nat.add_mod, hi, r] using hzero
  have hnot : ¬ Squarefree (m + i.val) := by
    intro hs
    exact Nat.squarefree_iff_prime_squarefree.mp hs p hp (by simpa [pow_two] using hdiv)
  cases hw : w i <;> simp_all

lemma avoiding_residue {n : ℕ} {w : Fin n → Bool} (hw : Admissible w)
    {p : ℕ} (hp : p.Prime) :
    ∃ r < p ^ 2, ∀ i : Fin n, w i = true → i.val % p ^ 2 ≠ r := by
  by_cases hpn : p ^ 2 ≤ n
  · obtain ⟨r, hr, h⟩ := hw p hp hpn
    refine ⟨r, hr, ?_⟩
    intro i hi heq
    have := h i heq
    simp_all
  · refine ⟨n, by omega, ?_⟩
    intro i _
    rw [Nat.mod_eq_of_lt (by omega : i.val < p ^ 2)]
    exact Nat.ne_of_lt i.isLt

lemma large_primes (n P : ℕ) :
    ∃ q : Fin n → ℕ, Function.Injective q ∧
      ∀ i, (q i).Prime ∧ P < q i := by
  let q : Fin n → ℕ := fun i => Nat.nth Nat.Prime (P + 1 + i.val)
  refine ⟨q, ?_, ?_⟩
  · intro i j h
    have := (Nat.nth_injective Nat.infinite_setOfPred_prime) h
    apply Fin.ext
    omega
  · intro i
    refine ⟨Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _, ?_⟩
    have hle : P + 1 + i.val ≤ Nat.nth Nat.Prime (P + 1 + i.val) :=
      Nat.le_nth (fun hf => (Nat.infinite_setOfPred_prime hf).elim)
    dsimp [q]
    omega

lemma prescribed_residues {n P : ℕ} {w : Fin n → Bool} (hw : Admissible w)
    (hnP : n ≤ P) (q : Fin n → ℕ) (hq : Function.Injective q)
    (hqlarge : ∀ i, P < q i) {p : ℕ} (hp : p.Prime) :
    ∃ r < p ^ 2,
      (∀ i : Fin n, w i = true → i.val % p ^ 2 ≠ r) ∧
      (∀ j : Fin n, q j = p → w j = false → r = j.val) := by
  classical
  by_cases h : ∃ j, q j = p ∧ w j = false
  · obtain ⟨j, hj, hwj⟩ := h
    have hnp : n < p := lt_of_le_of_lt hnP (hj ▸ hqlarge j)
    have hnpsq : n < p ^ 2 := by nlinarith [hp.two_le]
    refine ⟨j.val, lt_trans j.isLt hnpsq, ?_, ?_⟩
    · intro i hwi hi
      rw [Nat.mod_eq_of_lt (lt_trans i.isLt hnpsq)] at hi
      have hij : i = j := Fin.ext hi
      simp_all
    · intro k hk _
      have : k = j := hq (hk.trans hj.symm)
      simp [this]
  · obtain ⟨r, hr, hri⟩ := avoiding_residue hw hp
    refine ⟨r, hr, hri, ?_⟩
    intro j hj hwj
    exact False.elim (h ⟨j, hj, hwj⟩)

lemma progression (n : ℕ) (w : Fin n → Bool) (hw : Admissible w) :
    ∃ M b : ℕ, 0 < M ∧ 0 < b ∧ b ≤ 2 * M ∧
      (∀ t (j : Fin n), w j = false → ¬ Squarefree (b + M * t + j.val)) ∧
      (∀ p, p.Prime → (p ≤ 4 * n ∨ ¬ Nat.Coprime M (p ^ 2)) →
        ∀ t (i : Fin n), w i = true → ¬ p ^ 2 ∣ b + M * t + i.val) := by
  classical
  obtain ⟨q, hq, hqp⟩ := large_primes n (4 * n)
  let S := ((Finset.range (4 * n + 1)).filter Nat.Prime) ∪ Finset.univ.image q
  have hSP : ∀ p ∈ S, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (Finset.mem_filter.mp hp).2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact (hqp i).1
  have hsmall : ∀ p, p.Prime → p ≤ 4 * n → p ∈ S := by
    intro p hp hle
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)
  have hqS : ∀ i, q i ∈ S := by
    intro i
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hres : ∀ p ∈ S, ∃ r < p ^ 2,
      (∀ i : Fin n, w i = true → i.val % p ^ 2 ≠ r) ∧
      (∀ j : Fin n, q j = p → w j = false → r = j.val) := by
    intro p hp
    exact prescribed_residues hw (by omega) q hq (fun i => (hqp i).2) (hSP p hp)
  choose r hr using hres
  let R : ℕ → ℕ := fun p => if hp : p ∈ S then r p hp else 0
  have hR (p : ℕ) (hp : p ∈ S) : R p = r p hp := dif_pos hp
  have hmod : ∀ p ∈ S, p ^ 2 ≠ 0 := fun p hp => pow_ne_zero _ (hSP p hp).ne_zero
  have hcop : Set.Pairwise (↑S : Set ℕ) (fun p q => Nat.Coprime (p ^ 2) (q ^ 2)) := by
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (hSP p hp) (hSP q hq)).mpr hpq).pow 2 2
  let a := Nat.chineseRemainderOfFinset (fun p => p ^ 2 - R p) (fun p => p ^ 2) S hmod hcop
  let M := ∏ p ∈ S, p ^ 2
  have hM : 0 < M := Finset.prod_pos (fun p hp => pow_pos (hSP p hp).pos _)
  have ha : (a : ℕ) < M := Nat.chineseRemainderOfFinset_lt_prod _ _ hmod hcop
  have hdM : ∀ p ∈ S, p ^ 2 ∣ M := by
    intro p hp
    exact Finset.dvd_prod_of_mem (fun p => p ^ 2) hp
  have hdiv : ∀ p ∈ S, ∀ t, p ^ 2 ∣ (a : ℕ) + M + M * t + R p := by
    intro p hp t
    have hrp : R p < p ^ 2 := by rw [hR p hp]; exact (hr p hp).1
    have hb : Nat.ModEq (p ^ 2) ((a : ℕ) + R p) (p ^ 2) := by
      have := (a.property p hp).add_right (R p)
      simpa [Nat.sub_add_cancel hrp.le] using this
    have hb0 : p ^ 2 ∣ (a : ℕ) + R p :=
      Nat.modEq_zero_iff_dvd.mp (hb.trans (Nat.modulus_modEq_zero))
    have hmt : p ^ 2 ∣ M * t := dvd_mul_of_dvd_left (hdM p hp) t
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      (hb0.add (hdM p hp)).add hmt
  refine ⟨M, (a : ℕ) + M, hM, by omega, by omega, ?_, ?_⟩
  · intro t j hwj hs
    have hj : R (q j) = j.val := by
      rw [hR (q j) (hqS j)]
      exact (hr (q j) (hqS j)).2.2 j rfl hwj
    have hd := hdiv (q j) (hqS j) t
    rw [hj] at hd
    exact Nat.squarefree_iff_prime_squarefree.mp hs (q j) (hqp j).1
      (by simpa [pow_two] using hd)
  · intro p hp hcond t i hwi hdi
    have hpS : p ∈ S := by
      rcases hcond with hle | hnc
      · exact hsmall p hp hle
      · by_contra hnot
        apply hnc
        apply Nat.coprime_prod_left_iff.mpr
        intro q hq
        exact ((Nat.coprime_primes (hSP q hq) hp).mpr (by
          intro heq
          exact hnot (heq ▸ hq))).pow 2 2
    have hrp : R p < p ^ 2 := by rw [hR p hpS]; exact (hr p hpS).1
    have heq := residue_of_dvd hrp (hdiv p hpS t) hdi
    rw [hR p hpS] at heq
    exact (hr p hpS).2.1 i hwi heq

lemma congruence_count (T d M c : ℕ) (_hd : 0 < d) (hc : Nat.Coprime M d) :
    ((Finset.range T).filter (fun t => d ∣ c + M * t)).card ≤ T / d + 1 := by
  classical
  have h := Finset.card_le_card_of_injOn (s := (Finset.range T).filter
    (fun t => d ∣ c + M * t)) (t := Finset.range (T / d + 1)) (fun t => t / d)
  rw [Finset.card_range] at h
  apply h
  · intro t ht
    have htT := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt htT)))
  · intro t ht u hu heq
    change t / d = u / d at heq
    have htdiv := (Finset.mem_filter.mp ht).2
    have hudiv := (Finset.mem_filter.mp hu).2
    have hmod : Nat.ModEq d (c + M * t) (c + M * u) :=
      htdiv.modEq_zero_nat.trans hudiv.modEq_zero_nat.symm
    have htu : Nat.ModEq d t u :=
      Nat.ModEq.cancel_left_of_coprime hc.symm (Nat.ModEq.add_left_cancel' c hmod)
    change t % d = u % d at htu
    have ht := Nat.mod_add_div t d
    have hu := Nat.mod_add_div u d
    rw [heq, htu] at ht
    omega

lemma reciprocal_sum (P H : ℕ) (hP : 0 < P) (hPH : P ≤ H) :
    (∑ k ∈ Finset.Ioc P H, (1 : ℚ) / (k : ℚ) ^ 2) ≤ 1 / (P : ℚ) := by
  have htel : (∑ k ∈ Finset.Ioc P H, (1 : ℚ) / (k : ℚ) ^ 2) ≤
      1 / (P : ℚ) - 1 / (H : ℚ) := by
    induction H, hPH using Nat.le_induction with
    | base => simp
    | succ H hPH ih =>
      have hH : (0 : ℚ) < H := by exact_mod_cast (lt_of_lt_of_le hP hPH)
      have hHs : (0 : ℚ) < H + 1 := by positivity
      have hstep : (1 : ℚ) / ((H : ℚ) + 1) ^ 2 ≤
          1 / (H : ℚ) - 1 / ((H : ℚ) + 1) := by
        calc
          _ ≤ 1 / ((H : ℚ) * ((H : ℚ) + 1)) :=
            one_div_le_one_div_of_le (mul_pos hH hHs) (by nlinarith)
          _ = _ := by field_simp; ring
      rw [Finset.sum_Ioc_succ_top hPH]
      push_cast
      linarith
  exact htel.trans (sub_le_self _ (by positivity))

lemma sift (n P H T M b : ℕ) (hP : 0 < P) (hPH : P ≤ H)
    (hbound : (n : ℚ) * ((T : ℚ) / P + H) < T) :
    ∃ t < T, ∀ i : Fin n, ∀ k ∈ Finset.Ioc P H,
      Nat.Coprime M (k ^ 2) → ¬ k ^ 2 ∣ b + M * t + i.val := by
  classical
  let B : Fin n → ℕ → Finset ℕ := fun i k =>
    (Finset.range T).filter (fun t => Nat.Coprime M (k ^ 2) ∧
      k ^ 2 ∣ b + M * t + i.val)
  let U := Finset.univ.biUnion (fun i : Fin n => (Finset.Ioc P H).biUnion (B i))
  have hB : ∀ i k, k ∈ Finset.Ioc P H →
      ((B i k).card : ℚ) ≤ (T : ℚ) / (k : ℚ) ^ 2 + 1 := by
    intro i k hk
    have hkpos : 0 < k := lt_trans hP (Finset.mem_Ioc.mp hk).1
    by_cases hc : Nat.Coprime M (k ^ 2)
    · have heq : B i k = (Finset.range T).filter
          (fun t => k ^ 2 ∣ (b + i.val) + M * t) := by
        ext t
        simp only [B, Finset.mem_filter]
        constructor
        · rintro ⟨ht, _, hd⟩
          exact ⟨ht, by simpa only [Nat.add_right_comm] using hd⟩
        · rintro ⟨ht, hd⟩
          exact ⟨ht, hc, by simpa only [Nat.add_right_comm] using hd⟩
      rw [heq]
      have hcount := congruence_count T (k ^ 2) M (b + i.val) (pow_pos hkpos _) hc
      have hcast : (((Finset.range T).filter
          (fun t => k ^ 2 ∣ (b + i.val) + M * t)).card : ℚ) ≤
          ((T / (k ^ 2) : ℕ) : ℚ) + 1 := by exact_mod_cast hcount
      have hdiv : ((T / (k ^ 2) : ℕ) : ℚ) ≤ (T : ℚ) / (k : ℚ) ^ 2 := by
        exact_mod_cast (Nat.cast_div_le (α := ℚ) (m := T) (n := k ^ 2))
      linarith
    · simp only [B, hc, false_and, Finset.filter_false, Finset.card_empty, Nat.cast_zero]
      positivity
  have hU : U.card ≤ ∑ i : Fin n, ∑ k ∈ Finset.Ioc P H, (B i k).card := by
    apply le_trans Finset.card_biUnion_le
    exact Finset.sum_le_sum (fun i _ => Finset.card_biUnion_le)
  have hUq : (U.card : ℚ) ≤
      ∑ i : Fin n, ∑ k ∈ Finset.Ioc P H, ((B i k).card : ℚ) := by
    exact_mod_cast hU
  have hsum : (∑ k ∈ Finset.Ioc P H, ((T : ℚ) / (k : ℚ) ^ 2 + 1)) ≤
      (T : ℚ) / P + H := by
    calc
      _ = (T : ℚ) * (∑ k ∈ Finset.Ioc P H, (1 : ℚ) / (k : ℚ) ^ 2) +
          ((Finset.Ioc P H).card : ℚ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        simp [div_eq_mul_inv]
      _ ≤ (T : ℚ) * (1 / (P : ℚ)) + H := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (reciprocal_sum P H hP hPH) (by positivity)
        · simp only [Nat.card_Ioc]
          exact_mod_cast Nat.sub_le H P
      _ = _ := by ring
  have hUbound : (U.card : ℚ) ≤ (n : ℚ) * ((T : ℚ) / P + H) := by
    calc
      _ ≤ ∑ i : Fin n, ∑ k ∈ Finset.Ioc P H, ((B i k).card : ℚ) := hUq
      _ ≤ ∑ _i : Fin n, ∑ k ∈ Finset.Ioc P H, ((T : ℚ) / (k : ℚ) ^ 2 + 1) := by
        exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k hk => hB i k hk))
      _ = (n : ℚ) * (∑ k ∈ Finset.Ioc P H, ((T : ℚ) / (k : ℚ) ^ 2 + 1)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
  have hcard : U.card < (Finset.range T).card := by
    rw [Finset.card_range]
    exact_mod_cast hUbound.trans_lt hbound
  obtain ⟨t, ht, htU⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨t, Finset.mem_range.mp ht, ?_⟩
  intro i k hk hc hd
  apply htU
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨ht, hc, hd⟩⟩⟩

lemma sieve_parameters (n M b : ℕ) (hn : 0 < n) (hM : 0 < M) (hb : b ≤ 2 * M) :
    ∃ H T : ℕ, 4 * n ≤ H ∧
      (n : ℚ) * ((T : ℚ) / (4 * n : ℕ) + H) < T ∧
      ∀ t < T, ∀ i : Fin n, b + M * t + i.val ≤ H ^ 2 := by
  let C := M + n + 1
  let H := 4 * n * C
  let T := 4 * n * H
  have hC : 0 < C := by dsimp [C]; omega
  have hn1 : 1 ≤ n := hn
  have hH : 0 < H := by dsimp [H]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hPH : 4 * n ≤ H := by dsimp [H]; nlinarith
  have hCT : C ≤ T := by
    have hstep : C ≤ H := by dsimp [H]; nlinarith
    have hHT : H ≤ T := by dsimp [T]; nlinarith
    omega
  have hsq : H ^ 2 = C * T := by dsimp [T, H]; ring
  refine ⟨H, T, hPH, ?_, ?_⟩
  · have hnq : (0 : ℚ) < n := by exact_mod_cast hn
    have hHq : (0 : ℚ) < H := by exact_mod_cast hH
    have hdiv : (T : ℚ) / (4 * n : ℕ) = H := by
      dsimp [T]
      push_cast
      field_simp
    rw [hdiv]
    dsimp [T]
    push_cast
    nlinarith
  · intro t ht i
    have hmt : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
    have hi := i.isLt
    rw [hsq]
    have hCT' : M + n ≤ T := by dsimp [C] at hCT; omega
    have hCbig : M + 1 ≤ C := by dsimp [C]; omega
    have hmul : (M + 1) * T ≤ C * T := Nat.mul_le_mul_right T hCbig
    nlinarith

lemma admissible_occurs (n : ℕ) (w : Fin n → Bool) (hw : Admissible w) :
    Occurs w := by
  classical
  by_cases hn : n = 0
  · subst n
    exact ⟨1, by omega, fun i => Fin.elim0 i⟩
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  obtain ⟨M, b, hM, hb, hbM, hzero, hprotect⟩ := progression n w hw
  obtain ⟨H, T, hPH, hbound, hsize⟩ := sieve_parameters n M b hnpos hM hbM
  obtain ⟨t, ht, hgood⟩ := sift n (4 * n) H T M b (by omega) hPH hbound
  refine ⟨b + M * t, by omega, ?_⟩
  intro i
  constructor
  · intro hwi
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    have hds : p ^ 2 ∣ b + M * t + i.val := by simpa only [pow_two] using hd
    have hpos : 0 < b + M * t + i.val := by omega
    have hpsq : p ^ 2 ≤ H ^ 2 := (Nat.le_of_dvd hpos hds).trans (hsize t ht i)
    have hpH : p ≤ H := by nlinarith
    by_cases hsmall : p ≤ 4 * n
    · exact hprotect p hp (Or.inl hsmall) t i hwi hds
    by_cases hc : Nat.Coprime M (p ^ 2)
    · exact hgood i p (Finset.mem_Ioc.mpr ⟨by omega, hpH⟩) hc hds
    · exact hprotect p hp (Or.inr hc) t i hwi hds
  · intro hs
    cases hwi : w i with
    | false => exact False.elim (hzero t i hwi hs)
    | true => rfl

end OMA.A278554Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a278554.main := by
  have h : ∀ (n : ℕ) (w : Fin n → Bool), Occurs w ↔ Admissible w := by
    intro n w
    exact ⟨OMA.A278554Proof.occurs_admissible, OMA.A278554Proof.admissible_occurs n w⟩
  exact ⟨h, fun n => Nat.card_congr (Equiv.subtypeEquivRight (h n))⟩
