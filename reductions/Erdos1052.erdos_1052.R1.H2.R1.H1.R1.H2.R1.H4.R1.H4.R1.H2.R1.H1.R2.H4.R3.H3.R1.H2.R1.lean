import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R3.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R3.H3.R1.H2
-- Credit: @qtyan0721
-- Agent: OpenAI Codex. Model: GPT-6.
-- The owner selected the research goal and submitted the PR. Codex developed
-- the proof, wrote the formalization and ran the verification.

/-!
With 17 the sole repeated odd prime, the simple components form chains through
prime factors of p + 1. The factor 19 + 1 forces 5, and 5 + 1 forces 3.
If 37 is missing, the two excluded supports give strict upper bounds for the
unitary abundancy (each below 1997/1000). If 37 occurs, lower bounds for the
same product give gaps in the possible prime divisors. The structural theorem
does not require the exponent congruences from the assigned problem.
If 37, 127 and 271 all occur, two more primes are forced. The proof bounds
whole descending prime chains and determines ten possibilities for the first
additional prime. The three smallest choices force further gaps before the next.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H3_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts fiber_bound zleaf_bound two_pow_mul_pow_of_odd_primes_eq one_add_le_B kernel_balance_one master_gen B_anti B_nonneg two_mul_le tail_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (far_step lower_kill balance_q kk_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3 (seven_mem)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H3_R1 (weights_close_gen)

/-- Split a product bound into two covering families. The families may overlap. -/
lemma cover_product {S : Finset ℕ} {w : ℕ → ℚ} {u v : ℚ} {A B : ℕ → Prop}
    (hu : 0 ≤ u) (hw : ∀ x ∈ S, 0 ≤ w x) (cover : ∀ x ∈ S, A x ∨ B x)
    (left : ∀ T ⊆ S, (∀ x ∈ T, A x) → ∏ x ∈ T, w x ≤ u)
    (right : ∀ T ⊆ S, (∀ x ∈ T, B x) → ∏ x ∈ T, w x ≤ v) :
    ∏ x ∈ S, w x ≤ u * v := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not S A]
  apply mul_le_mul (left _ (Finset.filter_subset _ _) (fun _ hx => (Finset.mem_filter.mp hx).2))
    (right _ (Finset.filter_subset _ _) ?_) (Finset.prod_nonneg fun _ hx => hw _ (Finset.mem_filter.mp hx).1) hu
  intro x hx
  exact (cover x (Finset.mem_filter.mp hx).1).resolve_left (Finset.mem_filter.mp hx).2

/-- Among the 17-leaves, separate the first two 17-adic exponents from the
geometric tail. Each of the five small primes may be assigned its own weight. -/
lemma leaf_seventeen {L : Finset ℕ} {w : ℕ → ℚ}
    (hp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (leaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c ∈ ({17} : Finset ℕ))
    (bounds : ∀ x ∈ L, 0 ≤ w x ∧ w x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1))
    (hw : ∀ x ∈ ({67, 271, 577, 1087, 2311} : Finset ℕ), 1 ≤ w x) :
    ∏ x ∈ L.filter (fun x => 17 ∣ x + 1), w x ≤
      (∏ x ∈ ({67, 271, 577, 1087, 2311} : Finset ℕ), w x) *
      ((8704 / 8702 : ℚ) * ((9248 / 9246 : ℚ) * (4913 / 4910 : ℚ))) := by
  classical
  let U : Finset ℕ := {67, 271, 577, 1087, 2311}
  let E := L.filter (fun x => 17 ∣ x + 1)
  let A : ℕ → Prop := fun x => ∃ k : ℕ, 1 ≤ k ∧ x + 1 = 2^k * 8704
  let B : ℕ → Prop := fun x => ∃ k : ℕ, 1 ≤ k ∧ x + 1 = 2^k * 9248
  let C : ℕ → Prop := fun x => ∃ k j : ℕ, 1 ≤ k ∧ 3 ≤ j ∧ x + 1 = 2^k * 17^j
  have shape (x : ℕ) (hx : x ∈ E) : x ∈ U ∨ A x ∨ B x ∨ C x := by
    obtain ⟨hxL, hx17⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, h⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x+1) (z := 17) (by omega)
      (fun c hc h2 hd => Finset.mem_singleton.mp (leaf x hxL c hc h2 hd))
    have hxprime := (hp x hxL).1
    have hk : 1 ≤ k := by
      by_contra!
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero, one_mul] at h
      have hodd : Odd (17 ^ j : ℕ) := Odd.pow (by decide : Odd (17 : ℕ))
      rw [← h] at hodd
      have := hxprime.odd_of_ne_two (hp x hxL).2
      obtain ⟨a, ha⟩ := this
      obtain ⟨b, hb⟩ := hodd
      omega
    have hj : 1 ≤ j := by
      by_contra!
      have hj0 : j = 0 := by omega
      rw [hj0, pow_zero, mul_one] at h
      rw [h] at hx17
      have ht := (show Nat.Prime 17 by decide).dvd_of_dvd_pow hx17
      exact (by decide : ¬ 17 ∣ 2) ht
    rcases (show j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | hj3
    · by_cases hk9 : k ≤ 9
      · left
        have he : x = 2^k * 17 - 1 := by simpa [pow_one] using congrArg (fun v : ℕ => v - 1) h
        subst x
        interval_cases k <;> first | (norm_num [U]; done) | (exfalso; norm_num at hxprime)
      · right; left
        refine ⟨k-9, by omega, ?_⟩
        rw [h, pow_one]
        have he : k = (k-9)+9 := by omega
        conv_lhs => rw [he, pow_add]
        ring
    · by_cases hk5 : k ≤ 5
      · left
        have he : x = 2^k * 17^2 - 1 := by simpa using congrArg (fun v : ℕ => v - 1) h
        subst x
        interval_cases k <;> first | (norm_num [U]; done) | (exfalso; norm_num at hxprime)
      · right; right; left
        refine ⟨k-5, by omega, ?_⟩
        rw [h]
        have he : k = (k-5)+5 := by omega
        conv_lhs => rw [he, pow_add]
        ring
    · exact Or.inr (Or.inr (Or.inr ⟨k,j,hk,hj3,h⟩))
  have nonneg (x : ℕ) (hx : x ∈ E) := (bounds x (Finset.mem_filter.mp hx).1).1
  have envelope (T : Finset ℕ) (ht : T ⊆ E) :
      ∏ x ∈ T, w x ≤ ∏ x ∈ T, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => nonneg x (ht hx))
      (fun x hx => (bounds x (Finset.mem_filter.mp (ht hx)).1).2)
  apply cover_product (A := (· ∈ U)) (B := fun x => A x ∨ B x ∨ C x)
    (Finset.prod_nonneg (fun x hx => (zero_le_one.trans (hw x hx)))) nonneg shape
  · intro T ht hT
    exact Finset.prod_le_prod_of_subset_of_one_le (fun {_} hx => hT _ hx)
      (fun x hx => nonneg x (ht hx)) (fun x hx _ => hw x hx)
  · intro T ht hT
    apply cover_product (A := A) (B := fun x => B x ∨ C x) (by norm_num)
      (fun x hx => nonneg x (ht hx)) hT
    · intro V hv hV
      exact (envelope V (hv.trans ht)).trans (by
        exact (fiber_bound (u := 8704) (by decide) V hV).trans (by norm_num))
    · intro V hv hV
      apply cover_product (A := B) (B := C) (by norm_num) (fun x hx => nonneg x (ht (hv hx))) hV
      · intro W hs hW
        exact (envelope W ((hs.trans hv).trans ht)).trans (by
          exact (fiber_bound (u := 9248) (by decide) W hW).trans (by norm_num))
      · intro W hs hW
        exact (envelope W ((hs.trans hv).trans ht)).trans (by
          exact (zleaf_bound (z := 17) (by decide) 3 (by decide) W hW).trans (by norm_num))

/-- For a fixed edge c | p+1, check the short multipliers. The alternative
bound c*M-1 handles every larger multiplier independently of the size of n. -/
lemma edge_candidates {c p M : ℕ} {allowed forbidden smaller : Finset ℕ}
    (hp : p.Prime) (hd : c ∣ p+1) (hsq : ¬ c*c ∣ p+1)
    (hp0 : p ∉ forbidden) (hf : ∀ d ∈ forbidden, ¬d ∣ p+1)
    (hl : ∀ d ∈ smaller, d ∣ p+1 → c ≤ d)
    (cert : ∀ i : Fin M, let v := c*(i : ℕ)-1
      v.Prime → v ∉ forbidden → ¬ c*c ∣ v+1 →
      (∀ d ∈ forbidden, ¬ d ∣ v+1) → (∀ d ∈ smaller, d ∣ v+1 → c ≤ d) → v ∈ allowed) :
    p ∈ allowed ∨ c*M-1 ≤ p := by
  obtain ⟨k, hk⟩ := hd
  by_cases h : k < M
  · left
    have hval : c*k-1 = p := by omega
    have hcert := cert ⟨k,h⟩
    change (c*k-1).Prime → c*k-1 ∉ forbidden → ¬ c*c ∣ (c*k-1)+1 →
      (∀ d ∈ forbidden, ¬d ∣ (c*k-1)+1) →
      (∀ d ∈ smaller, d ∣ (c*k-1)+1 → c ≤ d) → c*k-1 ∈ allowed at hcert
    rw [hval] at hcert
    exact hcert hp hp0 hsq hf hl
  · right
    have := Nat.mul_le_mul_left c (show M ≤ k by omega)
    omega

/-- Recheck a table using small divisibility witnesses. A proper divisor
certifies compositeness, so no primality search is needed for the table. -/
private lemma edge_table {c M : ℕ} {allowed forbidden smaller : Finset ℕ}
    (check : ∀ i : Fin M, let v := c*(i : ℕ)-1
      v ∈ allowed ∨ v ∈ forbidden ∨ c*c ∣ v+1 ∨
      (∃ d ∈ forbidden, d ∣ v+1) ∨ (∃ d ∈ smaller, d ∣ v+1 ∧ d < c) ∨
      v < 2 ∨ ∃ d ∈ ({2,3,5,7,11,17} : Finset ℕ), d ∣ v ∧ 1 < d ∧ d < v) :
    ∀ i : Fin M, let v := c*(i : ℕ)-1
      v.Prime → v ∉ forbidden → ¬ c*c ∣ v+1 →
      (∀ d ∈ forbidden, ¬ d ∣ v+1) → (∀ d ∈ smaller, d ∣ v+1 → c ≤ d) →
      v ∈ allowed := by
  intro i
  dsimp only
  intro hp hf hsq hnone least
  rcases check i with keep | banned | square | ⟨d, hd, dv⟩ | ⟨d, hd, dv, lt⟩ |
    tiny | ⟨d, _, dv, h1, hlt⟩
  · exact keep
  · exact (hf banned).elim
  · exact (hsq square).elim
  · exact (hnone d hd dv).elim
  · exact (lt.not_ge (least d hd dv)).elim
  · exact (tiny.not_ge hp.two_le).elim
  · rcases hp.eq_one_or_self_of_dvd d dv with h | h <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
/-- If 37 is absent, the equality of abundancies requires 67 and at least
one of 127 and 271. The conclusion also holds without any congruences on a or e. -/
private lemma sparse_impossible {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ha : 11 ≤ a) (he : 4 ≤ e) (h5 : 5 ∈ P) (h19 : 19 ∈ P)
    (h13 : 13 ∉ P) (h31 : 31 ∉ P) (h37 : 37 ∉ P)
    (mode : Bool) (h67 : mode = false → 67 ∉ P)
    (h127 : mode = true → 127 ∉ P) (h271 : mode = true → 271 ∉ P) : False := by
  classical
  have hK : ∀ d : ℕ, d.Prime → d ∣ 17^e → d ∈ ({17} : Finset ℕ) :=
    fun d hd h => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hd (by decide)).mp (hd.dvd_of_dvd_pow h))
  obtain ⟨close, _, unique, _, _, sqfree, _, _⟩ := facts hP hK E
  have h11 : 11 ∉ P := fun h => by
    have := unique 3 (by decide) (by decide) (by decide) 11 h 5 h5 (by decide) (by decide)
    omega
  let forbidden : Finset ℕ := {11, 13, 31, 37}
  let smaller : Finset ℕ := {3, 5, 7, 11, 13, 19, 23, 29, 31}
  have hblocked (d : ℕ) (hd : d ∈ forbidden) : d ∉ P := by
    simp only [forbidden, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> assumption
  have forbPrime : ∀ d ∈ forbidden, d.Prime ∧ d ≠ 2 ∧ d ∉ ({17} : Finset ℕ) := by decide
  have smallPrime : ∀ d ∈ smaller, d.Prime ∧ d ≠ 2 ∧ d ∉ ({17} : Finset ℕ) := by decide
  have candidates (c p M : ℕ) (S : Finset ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc17 : c ∉ ({17} : Finset ℕ))
      (hp : p ∈ P) (hd : c ∣ p+1)
      (least : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({17} : Finset ℕ) → d ∣ p+1 → c ≤ d)
      (cert : ∀ i : Fin M, let v := c*(i : ℕ)-1
        v.Prime → v ∉ forbidden → ¬ c*c ∣ v+1 → (∀ d ∈ forbidden, ¬d ∣ v+1) →
        (∀ d ∈ smaller, d ∣ v+1 → c ≤ d) → v ∈ S) : p ∈ S ∨ c*M-1 ≤ p := by
    apply edge_candidates (hP p hp).1 hd (sqfree c hc hc2 hc17 p hp)
      (fun h => hblocked p h hp) (fun d hfd hdv => ?_) (fun d hsd hdv => ?_) cert
    · obtain ⟨hpr,h2,h17⟩ := forbPrime d hfd
      exact hblocked d hfd (close d hpr h2 h17 p hp hdv)
    · obtain ⟨hpr,h2,h17⟩ := smallPrime d hsd
      exact least d hpr h2 h17 hdv
  let w151 : ℚ := (152/151)*(4077/4075)
  let w19 : ℚ := (20/19)*w151
  let w5 : ℚ := (6/5)*w19
  let w223 : ℚ := (224/223)*(1784/1782)
  let β (p : ℕ) : ℚ :=
    if p = 3 then (4/3)*w5 else if p = 5 then w5 else
    if p = 7 then (8/7)*w223 else if p = 19 then w19 else
    if p = 31 then 1 else if p = 67 then (if mode then (68/67)*(2144/2142) else 1) else
    if p = 127 then (if mode then 1 else (128/127)*(4064/4062)) else
    if p = 151 then w151 else if p = 223 then w223 else
    if p = 271 then (if mode then 1 else 272/270) else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have bounds (p : ℕ) (hp : p ∈ P) :
      1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ)+1)/((p : ℚ)-1) := by
    by_cases e3 : p = 3
    · subst p
      norm_num [β, w5, w19, w151, w223]
    by_cases e5 : p = 5
    · subst p
      norm_num [β, w5, w19, w151, w223]
    by_cases e7 : p = 7
    · subst p
      norm_num [β, w5, w19, w151, w223]
    by_cases e19 : p = 19
    · subst p
      norm_num [β, w5, w19, w151, w223]
    by_cases e31 : p = 31
    · subst p
      exact (h31 hp).elim
    by_cases e67 : p = 67
    · subst p
      cases mode
      · exact (h67 rfl hp).elim
      · norm_num [β, w5, w19, w151, w223]
    by_cases e127 : p = 127
    · subst p
      cases mode
      · norm_num [β, w5, w19, w151, w223]
      · exact (h127 rfl hp).elim
    by_cases e151 : p = 151
    · subst p
      norm_num [β, w5, w19, w151, w223]
    by_cases e223 : p = 223
    · subst p
      norm_num [β, w5, w19, w151, w223]
    by_cases e271 : p = 271
    · subst p
      cases mode
      · norm_num [β, w5, w19, w151, w223]
      · exact (h271 rfl hp).elim
    simp only [β, if_neg e3, if_neg e5, if_neg e7, if_neg e19, if_neg e31, if_neg e67, if_neg e127, if_neg e151, if_neg e223, if_neg e271]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  have edge : ∀ p ∈ P, ∀ c ∈ P, c ∣ p+1 →
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({17} : Finset ℕ) → d ∣ p+1 → c ≤ d) →
      β c ≠ ((c : ℚ)+1)/((c : ℚ)-1) → (1+1/(c : ℚ))*β p ≤ β c := by
    intro p hp c hc hd least changed
    have hb := (bounds p hp).2
    by_cases e3 : c = 3
    · subst c
      have eq := unique 3 (by decide) (by decide) (by decide) p hp 5 h5 hd (by decide)
      subst p
      norm_num [β, w5, w19, w151, w223]
    by_cases e5 : c = 5
    · subst c
      have eq := unique 5 (by decide) (by decide) (by decide) p hp 19 h19 hd (by decide)
      subst p
      norm_num [β, w5, w19, w151, w223]
    by_cases e7 : c = 7
    · subst c
      obtain hnear | hfar := candidates 7 p 58 {223} (by decide) (by decide) (by decide) hp hd least (edge_table (by decide +kernel))
      · have eq : p = 223 := Finset.mem_singleton.mp hnear
        subst p
        norm_num [β, w5, w19, w151, w223]
      · exact far_step (c := 7) (N := 405) (by decide) hfar hb (by norm_num [β, w5, w19, w151, w223])
    by_cases e19 : c = 19
    · subst c
      obtain hnear | hfar := candidates 19 p 27 {151} (by decide) (by decide) (by decide) hp hd least (edge_table (by decide +kernel))
      · have eq : p = 151 := Finset.mem_singleton.mp hnear
        subst p
        norm_num [β, w5, w19, w151, w223]
      · exact far_step (c := 19) (N := 512) (by decide) hfar hb (by norm_num [β, w5, w19, w151, w223])
    by_cases e31 : c = 31
    · subst c
      exact (h31 hc).elim
    by_cases e67 : c = 67
    · subst c
      by_cases hm : mode = true
      · subst mode
        obtain hnear | hfar := candidates 67 p 32 ∅ (by decide) (by decide) (by decide) hp hd least (edge_table (by decide +kernel))
        · exact (Finset.notMem_empty _ hnear).elim
        · exact far_step (c := 67) (N := 2143) (by decide) hfar hb (by norm_num [β, w5, w19, w151, w223])
      · exact (h67 (by cases mode <;> first | rfl | exact False.elim (hm rfl)) hc).elim
    by_cases e127 : c = 127
    · subst c
      by_cases hm : mode = false
      · subst mode
        obtain hnear | hfar := candidates 127 p 32 ∅ (by decide) (by decide) (by decide) hp hd least (edge_table (by decide +kernel))
        · exact (Finset.notMem_empty _ hnear).elim
        · exact far_step (c := 127) (N := 4063) (by decide) hfar hb (by norm_num [β, w5, w19, w151, w223])
      · exact (h127 (by cases mode <;> first | rfl | exact False.elim (hm rfl)) hc).elim
    by_cases e151 : c = 151
    · subst c
      obtain hnear | hfar := candidates 151 p 27 ∅ (by decide) (by decide) (by decide) hp hd least (edge_table (by decide +kernel))
      · exact (Finset.notMem_empty _ hnear).elim
      · exact far_step (c := 151) (N := 4076) (by decide) hfar hb (by norm_num [β, w5, w19, w151, w223])
    by_cases e223 : c = 223
    · subst c
      obtain hnear | hfar := candidates 223 p 8 ∅ (by decide) (by decide) (by decide) hp hd least (edge_table (by decide +kernel))
      · exact (Finset.notMem_empty _ hnear).elim
      · exact far_step (c := 223) (N := 1783) (by decide) hfar hb (by norm_num [β, w5, w19, w151, w223])
    by_cases e271 : c = 271
    · subst c
      cases mode
      · exact (changed (by norm_num [β])).elim
      · exact (h271 rfl hc).elim
    exact (changed (by simp only [β, if_neg e3, if_neg e5, if_neg e7, if_neg e19, if_neg e31, if_neg e67, if_neg e127, if_neg e151, if_neg e223, if_neg e271])).elim
  let Z : ℚ := (∏ x ∈ ({67, 271, 577, 1087, 2311} : Finset ℕ), β x) *
    ((8704/8702) * ((9248/9246) * (4913/4910)))
  have small : ∀ x ∈ ({67, 271, 577, 1087, 2311} : Finset ℕ), 1 ≤ β x := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> cases mode <;> norm_num [β, w5, w19, w151, w223]
  have Zpos : 0 ≤ Z := by
    dsimp only [Z]
    apply mul_nonneg (Finset.prod_nonneg (fun x hx => zero_le_one.trans (small x hx))) (by norm_num)
  refine weights_close_gen hP E ha he β bounds edge ?_ Z Zpos ?_ ?_
  · cases mode <;> norm_num [β, w5, w19, w151, w223]
  · intro L sub leaf
    exact leaf_seventeen (fun p hp => hP p (sub hp)) leaf (fun p hp =>
      ⟨(show (0 : ℚ) ≤ 1+1/(p : ℚ) by positivity).trans (bounds p (sub hp)).1, (bounds p (sub hp)).2⟩) small
  · cases mode <;> norm_num [Z, β, w5, w19, w151, w223, Finset.prod_insert, Finset.prod_singleton]

/-- A fixed set of simple odd prime factors spends a calculable fraction of
the total abundancy. Any additional simple factor must exceed the threshold. -/
lemma component_gap {a e z B : ℕ} {P S : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2^a+1)*(1+z^e)*∏ p ∈ P, (p+1) = 2^(a+1)*z^e*∏ p ∈ P, p)
    (hS : S ⊆ P)
    (crit : 2 ≤ (1+1/(B : ℚ))*∏ q ∈ S, (1+1/(q : ℚ))) :
    ∀ p ∈ P, p ∉ S → B < p := by
  classical
  intro p hp hn
  by_contra! hs
  have hpos : 0 < (p : ℚ) := by exact_mod_cast (hP p hp).1.pos
  have hle : (p : ℚ) ≤ B := by exact_mod_cast hs
  apply lower_kill hP hz E (S := insert p S) (Finset.insert_subset hp hS)
  rw [Finset.prod_insert hn]
  exact crit.trans (mul_le_mul_of_nonneg_right
    (add_le_add_right (one_div_le_one_div_of_le hpos hle) 1)
    (Finset.prod_nonneg fun _ _ => by positivity))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
/-- Structural restriction with only size assumptions on the two exponents.
In the 37 branch a second source for 19 is impossible. If both 127 and 271
also occur, the strict abundancy bound creates a gap through 8051. -/
theorem forced_prime_alternatives {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hrep : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ha : 11 ≤ padicValNat 2 n) (he : 4 ≤ n.factorization 17)
    (h19n : 19 ∣ n) (h13n : ¬13 ∣ n) (h31n : ¬31 ∣ n) :
    (37 ∣ n ∧ ¬67 ∣ n ∧ ¬151 ∣ n ∧
      (∀ p ∈ n.primeFactors, p ∉ ({2,17,3,5,7,19,37} : Finset ℕ) → 85 < p) ∧
      (127 ∣ n → 271 ∣ n → ∀ p ∈ n.primeFactors,
        p ∉ ({2,17,3,5,7,19,37,127,271} : Finset ℕ) → 8051 < p)) ∨
    (67 ∣ n ∧ ¬37 ∣ n ∧ (127 ∣ n ∨ 271 ∣ n)) := by
  classical
  have hz : Nat.Prime 17 := by decide
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hrep
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ))
  have in_n {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2).2.1
  have in_P (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h17 : p ≠ 17) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      by simpa using h17⟩
  have hK : ∀ d : ℕ, d.Prime → d ∣ 17^n.factorization 17 → d ∈ ({17} : Finset ℕ) :=
    fun d hd h => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hd hz).mp (hd.dvd_of_dvd_pow h))
  obtain ⟨close, _, unique, _⟩ := facts hP hK E
  have h19 : 19 ∈ P := in_P _ (by decide) (by decide) (by decide) h19n
  have h5 : 5 ∈ P := close 5 (by decide) (by decide) (by decide) 19 h19 (by decide)
  have h3 : 3 ∈ P := close 3 (by decide) (by decide) (by decide) 5 h5 (by decide)
  have h7 : 7 ∈ P := seven_mem hP E ha he
  have h13 : 13 ∉ P := fun hp => h13n (in_n hp)
  have h31 : 31 ∉ P := fun hp => h31n (in_n hp)
  by_cases h37 : 37 ∈ P
  · left
    have gap (S : Finset ℕ) (B : ℕ) (hS : S ⊆ P)
        (crit : 2 ≤ (1+1/(B : ℚ))*∏ q ∈ S, (1+1/(q : ℚ))) :
        ∀ p ∈ n.primeFactors, p ∉ insert 2 (insert 17 S) → B < p := by
      intro p hp hnot
      simp only [Finset.mem_insert, not_or] at hnot
      have hm := Nat.mem_primeFactors.mp hp
      exact component_gap hP hz E hS crit p (in_P _ hm.1 hnot.1 hnot.2.1 hm.2.1) hnot.2.2
    have sub : ({3,5,7,19,37} : Finset ℕ) ⊆ P := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
    have gap85 := gap _ 85 sub (by norm_num [Finset.prod_insert, Finset.prod_singleton])
    have ex67 : ¬67 ∣ n := by
      intro hd
      have hp := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 67), hd, h.2.ne'⟩
      exact (by decide : ¬85 < 67) (gap85 67 hp (by decide))
    have ex151 : ¬151 ∣ n := by
      intro hd
      have := unique 19 (by decide) (by decide) (by decide) 37 h37 151
        (in_P 151 (by decide) (by decide) (by decide) hd) (by decide) (by decide)
      omega
    refine ⟨in_n h37, ex67, ex151, gap85, ?_⟩
    intro h127 h271
    have hp127 := in_P 127 (by decide) (by decide) (by decide) h127
    have hp271 := in_P 271 (by decide) (by decide) (by decide) h271
    apply gap ({3,5,7,19,37,127,271} : Finset ℕ) 8051
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · norm_num [Finset.prod_insert, Finset.prod_singleton]
  · right
    have in67 : 67 ∈ P := by
      by_contra hn
      exact sparse_impossible hP E ha he h5 h19 h13 h31 h37 false (fun _ => hn) (by simp) (by simp)
    refine ⟨in_n in67, fun hd => h37 (in_P 37 (by decide) (by decide) (by decide) hd), ?_⟩
    by_contra! hno
    exact sparse_impossible hP E ha he h5 h19 h13 h31 h37 true (by simp)
      (fun _ hp => hno.1 (in_n hp)) (fun _ hp => hno.2 (in_n hp))

/-- A finite family whose elements have the same odd factor in q+1 is dyadically spaced. -/
private lemma single_fiber_tail {m u : ℕ} (hm : 4 ≤ m) (Q : Finset ℕ)
    (large : ∀ q ∈ Q, m ≤ q) (shape : ∀ q ∈ Q, ∃ k : ℕ, q+1 = 2^k*u) :
    ∏ q ∈ Q, (((q : ℚ)+1)/((q : ℚ)-1)) ≤ ((m : ℚ)+1)/((m : ℚ)-3) := by
  apply tail_bound _ Q m rfl hm large
  intro p hp q hq hpq
  obtain ⟨a,ha⟩ := shape p hp
  obtain ⟨b,hb⟩ := shape q hq
  have hab : a < b := by
    by_contra! h
    have hpow := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    omega
  have hpow := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) (show a+1 ≤ b by omega))
  rw [pow_succ, Nat.mul_right_comm] at hpow
  omega

/-- Each of J possible powers of z contributes at most one dyadic-tail factor. -/
private lemma first_fibers {m z : ℕ} (hm : 4 ≤ m) (J : ℕ) (L : Finset ℕ)
    (large : ∀ q ∈ L, m ≤ q)
    (shape : ∀ q ∈ L, ∃ k j : ℕ, j < J ∧ q+1 = 2^k*z^j) :
    ∏ q ∈ L, (((q : ℚ)+1)/((q : ℚ)-1)) ≤ (((m : ℚ)+1)/((m : ℚ)-3))^J := by
  induction J generalizing L with
  | zero =>
    have h : L = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro p hp
      obtain ⟨k,j,hj,_⟩ := shape p hp
      omega)
    simp [h]
  | succ J ih =>
    have hm' : (4 : ℚ) ≤ m := by exact_mod_cast hm
    rw [pow_succ]
    apply cover_product (A := fun q => ∃ k j : ℕ, j < J ∧ q+1 = 2^k*z^j)
      (B := fun q => ∃ k : ℕ, q+1 = 2^k*z^J)
      (pow_nonneg (div_nonneg (by positivity) (by linarith)) _) ?_ ?_ ?_ ?_
    · intro p hp
      have h := large p hp
      exact B_nonneg (by omega)
    · intro p hp
      obtain ⟨k,j,hj,h⟩ := shape p hp
      by_cases hlt : j < J
      · exact Or.inl ⟨k,j,hlt,h⟩
      · exact Or.inr ⟨k, (show j=J by omega) ▸ h⟩
    · intro Q hQ h
      exact ih Q (fun q hq => large q (hQ hq)) h
    · intro Q hQ h
      exact single_fiber_tail hm Q (fun q hq => large q (hQ hq)) h

/-- Uniform bound for all unaccounted prime chains with q+1 of the form
2^k*z^j, without an upper cutoff on either exponent. -/
lemma smooth_tail_from {m z J : ℕ} (hm : 4 ≤ m) (hz : 4 ≤ z) (hJ : 1 ≤ J)
    (L : Finset ℕ) (large : ∀ q ∈ L, m ≤ q)
    (shape : ∀ q ∈ L, ∃ k j : ℕ, 1 ≤ k ∧ q+1 = 2^k*z^j) :
    ∏ q ∈ L, (((q : ℚ)+1)/((q : ℚ)-1)) ≤
      (((m : ℚ)+1)/((m : ℚ)-3))^J * ((z : ℚ)^J / ((z : ℚ)^J-3)) := by
  have hm' : (4 : ℚ) ≤ m := by exact_mod_cast hm
  apply cover_product (A := fun q => ∃ k j : ℕ, j < J ∧ q+1 = 2^k*z^j)
    (B := fun q => ∃ k j : ℕ, 1 ≤ k ∧ J ≤ j ∧ q+1 = 2^k*z^j)
    (pow_nonneg (div_nonneg (by positivity) (by linarith)) _) ?_ ?_ ?_ ?_
  · intro q hq
    have h := large q hq
    exact B_nonneg (by omega)
  · intro q hq
    obtain ⟨k,j,hk,h⟩ := shape q hq
    by_cases hj : j < J
    · exact Or.inl ⟨k,j,hj,h⟩
    · exact Or.inr ⟨k,j,hk,by omega,h⟩
  · intro Q hQ hs
    exact first_fibers hm J Q (fun q hq => large q (hQ hq)) hs
  · intro Q _ hs
    exact zleaf_bound hz J hJ Q hs

/-- Distinct attachments consume distinct simple primes. The product bound
depends on how many attachment primes are available, even if q is unbounded. -/
lemma attachment_product_bound {F L : Finset ℕ} {m : ℕ} (hm : 2 ≤ m)
    (large : ∀ p ∈ L, m ≤ p) (hit : ∀ p ∈ L, ∃ c ∈ F, c ∣ p+1)
    (unique : ∀ c ∈ F, ∀ p ∈ L, ∀ q ∈ L, c ∣ p+1 → c ∣ q+1 → p=q) :
    ∏ p ∈ L, (((p : ℚ)+1)/((p : ℚ)-1)) ≤ (((m : ℚ)+1)/((m : ℚ)-1))^F.card := by
  classical
  choose! f hf hd using hit
  have hcard : L.card ≤ F.card := Finset.card_le_card_of_injOn f hf (by
    intro p hp q hq eq
    exact unique _ (hf p hp) p hp q hq (hd p hp) (eq ▸ hd q hq))
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have one : (1:ℚ) ≤ ((m:ℚ)+1)/((m:ℚ)-1) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  calc ∏ p ∈ L, (((p : ℚ)+1)/((p : ℚ)-1)) ≤ ∏ _p ∈ L, (((m:ℚ)+1)/((m:ℚ)-1)) :=
      Finset.prod_le_prod (fun p hp => B_nonneg ((by omega : 1 ≤ m).trans (large p hp)))
        (fun p hp => B_anti hm (large p hp))
    _ = _ ^ L.card := Finset.prod_const _
    _ ≤ _ := pow_le_pow_right₀ one hcard

/-- Separate the exceptional prime powers from a squarefree set of permitted divisors. -/
lemma peel_simple_factors {F : Finset ℕ} {z v : ℕ} (hv : v ≠ 0)
    (allowed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → c ∣ v → c ∈ F)
    (squarefree : ∀ c ∈ F, ¬ c*c ∣ v) :
    ∃ D : Finset ℕ, D ⊆ F ∧ ∃ k j : ℕ, v = 2^k*z^j*∏ c ∈ D, c := by
  classical
  induction F using Finset.induction_on generalizing v with
  | empty =>
    obtain ⟨k,j,h⟩ := two_pow_mul_pow_of_odd_primes_eq (z := z) hv (by
      intro c hc h2 hd
      by_contra hne
      exact Finset.notMem_empty c (allowed c hc h2 hne hd))
    exact ⟨∅, Finset.Subset.rfl, k,j,by simpa using h⟩
  | @insert t F ht ih =>
    by_cases hd : t ∣ v
    · obtain ⟨w,rfl⟩ := hd
      have hw : w ≠ 0 := fun h => hv (by simp [h])
      have ht' : ¬t ∣ w := fun h => squarefree t (by simp) (Nat.mul_dvd_mul_left t h)
      obtain ⟨D,hD,k,j,h⟩ := ih hw (by
        intro c hc h2 hz dvd
        have hm := allowed c hc h2 hz (dvd_mul_of_dvd_right dvd t)
        exact (Finset.mem_insert.mp hm).resolve_left (fun eq => ht' (eq ▸ dvd))) (by
        intro c hc sq
        exact squarefree c (Finset.mem_insert_of_mem hc) (dvd_mul_of_dvd_right sq _))
      refine ⟨insert t D,Finset.insert_subset_insert t hD,k,j,?_⟩
      rw [Finset.prod_insert (fun htD => ht (hD htD)), h]
      ac_rfl
    · obtain ⟨D,hD,k,j,h⟩ := ih hv (by
        intro c hc h2 hz dvd
        exact (Finset.mem_insert.mp (allowed c hc h2 hz dvd)).resolve_left (fun eq => hd (eq ▸ dvd)))
        (fun c hc => squarefree c (Finset.mem_insert_of_mem hc))
      exact ⟨D, hD.trans (Finset.subset_insert _ _), k,j,h⟩

private def corePrimes : Finset ℕ := {3,5,7,19,37,127,271}
private def attachmentPrimes : Finset ℕ := {7,37,127,271}
private def oddMultipliers : Finset ℕ :=
  {1,7,37,127,259,271,889,1897,4699,10027,32893,34417,70189,240919,1273429,8914003}
private def shortRoots : Finset ℕ :=
  {8191,8287,9397,16183,18427,28447,33151,34543,34687,37591,60703,78607,131071,132607}
private def smoothRoots : Finset ℕ := {78607,131071,524287,1114111,2367487,2672671}

private lemma exponents_below {p k j d K J : ℕ} (hd : 0 < d)
    (eq : p+1 = 2^k*17^j*d) (bound2 : p+1 < 2^K) (bound17 : p+1 < 17^J) :
    k < K ∧ j < J := by
  have h1 : 2^k ≤ p+1 := by
    rw [eq]
    exact (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)).trans (Nat.le_mul_of_pos_right _ hd)
  have h2 : 17^j ≤ p+1 := by
    rw [eq]
    exact (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)).trans (Nat.le_mul_of_pos_right _ hd)
  constructor
  · by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 2) bad
    omega
  · by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 17) bad
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private lemma classify_short {p : ℕ} (hp : p.Prime) (lo : 8051 < p) (hi : p ≤ 240000)
    (allowed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → c ∣ p+1 → c ∈ attachmentPrimes)
    (sq : ∀ c ∈ attachmentPrimes, ¬ c*c ∣ p+1) : p ∈ shortRoots := by
  obtain ⟨D,hD,k,j,eq⟩ := peel_simple_factors (by omega : p+1 ≠ 0) allowed sq
  have ds : ∀ A ∈ attachmentPrimes.powerset, ∏ c ∈ A, c ∈ oddMultipliers := by decide +kernel
  have hd := ds D (Finset.mem_powerset.mpr hD)
  have hpos : ∀ d ∈ oddMultipliers, 0 < d := by decide +kernel
  obtain ⟨hk,hj⟩ := exponents_below (hpos _ hd) eq (K := 18) (J := 5)
    (by norm_num; omega) (by norm_num; omega)
  let trials : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,41,43,61,71,79,89,131,179,229}
  have cert : ∀ i : Fin 18, ∀ b : Fin 5, ∀ d ∈ oddMultipliers,
      let v := 2^i.val*17^b.val*d - 1
      8051 < v → v ≤ 240000 → v ∈ shortRoots ∨ ∃ t ∈ trials, t ∣ v ∧ 1 < t ∧ t < v := by
    decide +kernel
  have check := cert ⟨k,hk⟩ ⟨j,hj⟩ _ hd
  dsimp only at check
  rw [← eq, Nat.add_sub_cancel] at check
  rcases check lo hi with keep | ⟨t,_,dvd,gt,lt⟩
  · exact keep
  · rcases hp.eq_one_or_self_of_dvd _ dvd with eq | eq <;> omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private lemma classify_smooth {p k j : ℕ} (hp : p.Prime) (lo : 37591 < p) (hi : p ≤ 10000000)
    (eq : p+1 = 2^k*17^j) : p ∈ smoothRoots := by
  obtain ⟨hk,hj⟩ := exponents_below (by decide : 0 < 1) (eq.trans (mul_one _).symm)
    (K := 24) (J := 6) (by norm_num; omega) (by norm_num; omega)
  let trials : Finset ℕ := {2,3,7,13,23,47,59,79,101,157,167,179,223}
  have cert : ∀ i : Fin 24, ∀ b : Fin 6,
      let v := 2^i.val*17^b.val - 1
      37591 < v → v ≤ 10000000 → v ∈ smoothRoots ∨ ∃ t ∈ trials, t ∣ v ∧ 1 < t ∧ t < v := by
    decide +kernel
  have check := cert ⟨k,hk⟩ ⟨j,hj⟩
  dsimp only at check
  rw [← eq, Nat.add_sub_cancel] at check
  rcases check lo hi with keep | ⟨t,_,dvd,gt,lt⟩
  · exact keep
  · rcases hp.eq_one_or_self_of_dvd _ dvd with eq | eq <;> omega

private def chainWeight (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)
private def farCap : ℚ := ((10000001:ℚ)/9999997)^6 * (17^6/(17^6-3))
private def leafCap : ℚ := (chainWeight 60703 * chainWeight 240000 ^ 3) *
  ((∏ p ∈ smoothRoots, chainWeight p) * farCap)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private lemma bound_roots {L : Finset ℕ}
    (prime : ∀ p ∈ L, p.Prime) (large : ∀ p ∈ L, 37591 < p)
    (allowed : ∀ p ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → c ∣ p+1 → c ∈ attachmentPrimes)
    (squares : ∀ p ∈ L, ∀ c ∈ attachmentPrimes, ¬c*c ∣ p+1)
    (unique : ∀ c ∈ attachmentPrimes, ∀ p ∈ L, ∀ q ∈ L, c ∣ p+1 → c ∣ q+1 → p=q) :
    ∏ p ∈ L, chainWeight p ≤ leafCap := by
  classical
  let attached := fun p : ℕ => ∃ c ∈ attachmentPrimes, c ∣ p+1
  have nn (p : ℕ) (hp : p ∈ L) : 0 ≤ chainWeight p := by
    have := large _ hp
    exact B_nonneg (by omega)
  have short (p : ℕ) (hp : p ∈ L) (h : attached p) (hi : p ≤ 240000) :
      60703 ≤ p ∧ 7 ∣ p+1 := by
    have lo := large _ hp
    have hc := classify_short (prime _ hp) (by omega) hi (allowed _ hp) (squares _ hp)
    have test : ∀ x ∈ shortRoots, 37591 < x → (∃ c ∈ attachmentPrimes, c ∣ x+1) →
        60703 ≤ x ∧ 7 ∣ x+1 := by decide +kernel
    exact test _ hc lo h
  unfold leafCap
  apply cover_product (A := attached) (B := fun p => ¬attached p) (by norm_num [chainWeight])
    nn (fun p _ => Classical.em (attached p))
  · intro T sub ht
    apply cover_product (A := fun p => 7 ∣ p+1) (B := fun p => ¬7 ∣ p+1)
      (by norm_num [chainWeight]) (fun p hp => nn _ (sub hp)) (fun p _ => Classical.em _)
    · intro Q hQ h7
      have r := attachment_product_bound (F := {7}) (m := 60703) (L := Q) (by decide) (by
        intro p hp
        by_cases hi : p ≤ 240000
        · exact (short p (sub (hQ hp)) (ht p (hQ hp)) hi).1
        · omega) (fun p hp => ⟨7,by simp,h7 p hp⟩) (by
        intro c hc p hp q hq
        exact unique _ ((show ({7}:Finset ℕ) ⊆ attachmentPrimes by decide) hc)
          _ (sub (hQ hp)) _ (sub (hQ hq)))
      simpa only [Finset.card_singleton, pow_one, chainWeight] using r
    · intro Q hQ h7
      have r := attachment_product_bound (F := {37,127,271}) (m := 240000) (L := Q) (by decide) (by
        intro p hp
        by_contra! small
        exact h7 p hp (short p (sub (hQ hp)) (ht p (hQ hp)) (by omega)).2) (by
        intro p hp
        obtain ⟨c,hc,hd⟩ := ht p (hQ hp)
        refine ⟨c,?_,hd⟩
        change c ∈ insert 7 ({37,127,271} : Finset ℕ) at hc
        exact (Finset.mem_insert.mp hc).resolve_left (fun eq => h7 p hp (eq ▸ hd))) (by
        intro c hc p hp q hq
        exact unique _ ((show ({37,127,271}:Finset ℕ) ⊆ attachmentPrimes by decide) hc)
          _ (sub (hQ hp)) _ (sub (hQ hq)))
      simpa only [show ({37,127,271}:Finset ℕ).card = 3 by decide, chainWeight] using r
  · intro T sub ht
    have shape (p : ℕ) (hp : p ∈ T) : ∃ k j : ℕ, 1 ≤ k ∧ p+1 = 2^k*17^j := by
      obtain ⟨k,j,h⟩ := two_pow_mul_pow_of_odd_primes_eq (M := p+1) (z := 17) (by omega) (by
        intro c hc h2 hd
        by_contra ne
        exact ht p hp ⟨c,allowed p (sub hp) c hc h2 ne hd,hd⟩)
      refine ⟨k,j,?_,h⟩
      by_contra! low
      rw [show k=0 by omega,pow_zero,one_mul] at h
      have odd : Odd (17^j : ℕ) := Odd.pow (by decide : Odd (17:ℕ))
      rw [← h] at odd
      have lo := large p (sub hp)
      obtain ⟨x,hx⟩ := (prime p (sub hp)).odd_of_ne_two (by omega)
      obtain ⟨y,hy⟩ := odd
      omega
    have w1 : ∀ p ∈ smoothRoots, (1:ℚ) ≤ chainWeight p := by decide +kernel
    apply cover_product (A := fun p => p ∈ smoothRoots) (B := fun p => 10000000 ≤ p)
      (Finset.prod_nonneg fun p hp => zero_le_one.trans (w1 p hp))
      (fun p hp => nn _ (sub hp)) (by
        intro p hp
        by_cases hi : p ≤ 10000000
        · obtain ⟨_,_,_,h⟩ := shape p hp
          exact Or.inl (classify_smooth (prime p (sub hp)) (large p (sub hp)) hi h)
        · exact Or.inr (by omega))
    · intro Q hQ hs
      exact Finset.prod_le_prod_of_subset_of_one_le (fun {_} hp => hs _ hp)
        (fun p hp => nn p (sub (hQ hp))) (fun p hp _ => w1 p hp)
    · intro Q hQ hs
      exact (smooth_tail_from (m := 10000000) (z := 17) (J := 6) (by decide) (by decide)
        (by decide) Q hs (fun p hp => shape p (hQ hp))).trans (by norm_num [farCap])

/-- A squarefree odd component contributes all its factors of two to the exponent budget. -/
lemma component_two_budget {a e b : ℕ} {P S : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hS : S ⊆ P)
    (budget : 2^b ∣ ∏ p ∈ S, (p+1))
    (E : (2^a+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(a+1)*17^e*∏ p ∈ P, p) : b ≤ a := by
  have even : 2 ∣ (1+17^e : ℕ) := by
    obtain ⟨k,hk⟩ := Odd.pow (by decide : Odd (17:ℕ)) (n := e)
    exact ⟨k+1,by omega⟩
  have sub : 2^b ∣ ∏ p ∈ P, (p+1) := budget.trans
    (Finset.prod_dvd_prod_of_subset _ _ _ hS)
  have full := (mul_dvd_mul even sub).mul_left (2^a+1)
  rw [← mul_assoc,E,mul_assoc] at full
  rw [mul_comm 2 (2^b), ← pow_succ] at full
  have cop : Nat.Coprime 2 (17^e * ∏ p ∈ P, p) :=
    ((by decide : Nat.Coprime 2 17).pow_right e).mul_right
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by
        intro hd
        obtain ⟨p,hp,dp⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff id).mp hd
        exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp dp).symm))
  have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    ((cop.pow_left (b+1)).dvd_of_dvd_mul_right full)
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem core_window {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (he : 4 ≤ e) (hS : corePrimes ⊆ P)
    (E : (2^a+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(a+1)*17^e*∏ p ∈ P, p) :
    ∃ r ∈ ({8191,8287,9397,16183,18427,28447,33151,34543,34687,37591} : Finset ℕ),
      r ∈ P \ corePrimes ∧ ∀ p ∈ P \ corePrimes, r ≤ p := by
  classical
  let T := P \ corePrimes
  let N := insert 17 corePrimes
  have htp {p : ℕ} (hp : p ∈ T) : p ∈ P := (Finset.mem_sdiff.mp hp).1
  have htn {p : ℕ} (hp : p ∈ T) : p ∉ corePrimes := (Finset.mem_sdiff.mp hp).2
  have hz : Nat.Prime 17 := by decide
  have hk : ∀ c : ℕ, c.Prime → c ∣ 17^e → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨close,_,uni,_,_,sq,_,_⟩ := facts hP hk E
  have traits : ∀ c ∈ attachmentPrimes, Nat.Prime c ∧ c ≠ 2 ∧ c ∉ ({17} : Finset ℕ) := by decide
  have square (p : ℕ) (hp : p ∈ T) (c : ℕ) (hc : c ∈ attachmentPrimes) :=
    sq c (traits c hc).1 (traits c hc).2.1 (traits c hc).2.2 p (htp hp)
  have restrict (p : ℕ) (hp : p ∈ T) (c : ℕ) (hc : c ∈ corePrimes) (hd : c ∣ p+1) :
      c ∈ attachmentPrimes := by
    have split : ∀ x ∈ corePrimes, x=3 ∨ x=5 ∨ x=19 ∨ x∈attachmentPrimes := by decide
    rcases split c hc with rfl | rfl | rfl | keep
    · have eq := uni 3 (by decide) (by decide) (by decide) p (htp hp) 5 (hS (by decide)) hd (by decide)
      exact (htn hp (eq ▸ (by decide : 5 ∈ corePrimes))).elim
    · have eq := uni 5 (by decide) (by decide) (by decide) p (htp hp) 19 (hS (by decide)) hd (by decide)
      exact (htn hp (eq ▸ (by decide : 19 ∈ corePrimes))).elim
    · have eq := uni 19 (by decide) (by decide) (by decide) p (htp hp) 37 (hS (by decide)) hd (by decide)
      exact (htn hp (eq ▸ (by decide : 37 ∈ corePrimes))).elim
    · exact keep
  have low (p : ℕ) (hp : p ∈ T) : 8051 < p :=
    component_gap hP hz E hS (B := 8051) (by decide +kernel) p (htp hp) (htn hp)
  have small : ∃ p ∈ T, p ≤ 37591 := by
    by_contra! none
    let V := ∏ p ∈ corePrimes, (p+1)
    let U := ∏ p ∈ corePrimes, p
    have hu : U = 2540490855 := by decide +kernel
    have hv : V = 5080350720 := by decide +kernel
    have hkp : ∀ c : ℕ, c.Prime → c ∣ 17^e*U → c ∈ N := by
      intro c hc dvd
      rcases hc.dvd_mul.mp dvd with h | h
      · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp (hk c hc h)))
      · obtain ⟨p,hp,hd⟩ := (hc.prime.dvd_finsetProd_iff id).mp h
        have eq := (Nat.prime_dvd_prime_iff_eq hc (hP p (hS hp)).1).mp hd
        exact Finset.mem_insert.mpr (Or.inr (eq ▸ hp))
    have e' : (2^a+1)*((1+17^e)*V)*∏ p ∈ T, (p+1) = 2^(a+1)*(17^e*U)*∏ p ∈ T,p := by
      have l := Finset.prod_sdiff (f := fun p => p+1) hS
      have r := Finset.prod_sdiff (f := fun p => p) hS
      rw [← l,← r] at E
      dsimp only [V,U,T]
      simpa only [mul_assoc,mul_left_comm,mul_comm] using E
    obtain ⟨L,hL,leaf,lower⟩ := master_gen (N := N) (fun p (hp : p ∈ T) => hP p (htp hp))
      hkp (by rw [hu]; positivity) e' chainWeight
      (fun p hp => ⟨one_add_le_B (hP p (htp hp)).1.two_le,le_rfl⟩)
      (fun _ _ _ _ _ _ changed => (changed rfl).elim)
    have upper := bound_roots (L := L) (fun p hp => (hP p (htp (hL hp))).1)
      (fun p hp => none p (hL hp)) (by
        intro p hp c hc h2 h17 hd
        exact restrict p (hL hp) c ((Finset.mem_insert.mp (leaf p hp c hc h2 hd)).resolve_left h17) hd)
      (fun p hp => square p (hL hp)) (by
        intro c hc p hp q hq
        exact uni c (traits c hc).1 (traits c hc).2.1 (traits c hc).2.2 p (htp (hL hp)) q (htp (hL hq)))
    have ha := component_two_budget (b := 20) hP hS (by decide +kernel) E
    have twoB : (1+1/(2:ℚ)^a) ≤ 1+1/(2:ℚ)^20 := by
      gcongr
      norm_num
    have sevB : (1+1/(17:ℚ)^e) ≤ 1+1/(17:ℚ)^4 := by
      gcongr
      norm_num
    have ratio : (((1+17^e)*V : ℕ):ℚ) / ((17^e*U:ℕ):ℚ) =
        (1+1/(17:ℚ)^e)*(5080350720/2540490855) := by
      rw [hv,hu]
      push_cast
      field_simp
      ring
    rw [ratio] at lower
    have upper' : (1+1/(2:ℚ)^a)*((1+1/(17:ℚ)^e)*(5080350720/2540490855))*
        (∏ p ∈ L, chainWeight p) ≤
        (1+1/(2:ℚ)^20)*((1+1/(17:ℚ)^4)*(5080350720/2540490855))*leafCap := by
      have pw : (0:ℚ) ≤ ∏ p ∈ L, chainWeight p := Finset.prod_nonneg
        fun p hp => B_nonneg (hP p (htp (hL hp))).1.pos
      exact mul_le_mul (mul_le_mul twoB (mul_le_mul_of_nonneg_right sevB (by norm_num))
        (by positivity) (by positivity)) upper pw (by positivity)
    have final : (1+1/(2:ℚ)^20)*((1+1/(17:ℚ)^4)*(5080350720/2540490855))*leafCap < 2 := by
      decide +kernel
    exact final.not_ge (lower.trans upper')
  obtain ⟨p,hp,hi⟩ := small
  let r := T.min' ⟨p,hp⟩
  have hr : r ∈ T := Finset.min'_mem _ _
  have least (q : ℕ) (hq : q ∈ T) : r ≤ q := Finset.min'_le _ _ hq
  have hi' := (least p hp).trans hi
  have hs := classify_short (hP r (htp hr)).1 (low r hr) (by omega : r ≤ 240000) (by
    intro c hc h2 h17 hd
    have mem := close c hc h2 (by simpa using h17) r (htp hr) hd
    apply restrict r hr c _ hd
    by_contra hn
    have h := least c (Finset.mem_sdiff.mpr ⟨mem,hn⟩)
    have d := two_mul_le hc h2 (hP r (htp hr)).1 (hP r (htp hr)).2 hd
    have := hc.two_le
    omega) (square r hr)
  have keep : ∀ x ∈ shortRoots, x ≤ 37591 →
    x ∈ ({8191,8287,9397,16183,18427,28447,33151,34543,34687,37591} : Finset ℕ) := by decide
  exact ⟨r,keep r hs hi',hr,least⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma second_after_core {a e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (he : 5 ≤ e) (hS : corePrimes ⊆ P)
    (E : (2^a+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(a+1)*17^e*∏ p ∈ P, p)
    (hr : r ∈ P \ corePrimes) (low : 8191 ≤ r) (first : ∀ p ∈ P \ corePrimes, r ≤ p) :
    ∃ s ∈ P \ corePrimes, r < s ∧ (∀ p ∈ P \ corePrimes, p ≠ r → s ≤ p) ∧
      (r=8191 → 472460 < s) ∧ (r=8287 → 283230 < s) ∧ (r=9397 → 56232 < s) := by
  classical
  let Q := (P \ corePrimes).erase r
  have rm := Finset.mem_sdiff.mp hr
  have sub := Finset.insert_subset rm.1 hS
  have nonempty : Q.Nonempty := by
    by_contra empty
    have eq : P = insert r corePrimes := Finset.Subset.antisymm (by
      intro p hp
      by_cases hs : p ∈ corePrimes
      · exact Finset.mem_insert.mpr (Or.inr hs)
      by_cases same : p = r
      · exact Finset.mem_insert.mpr (Or.inl same)
      exact (empty ⟨p,Finset.mem_erase.mpr ⟨same,Finset.mem_sdiff.mpr ⟨hp,hs⟩⟩⟩).elim) sub
    have b := balance_q hP (pow_pos (by decide : 0 < 17) e) E
    rw [eq,Finset.prod_insert rm.2] at b
    have base : ∏ p ∈ corePrimes, (1+1/(p:ℚ)) = 17825792/8914003 := by decide +kernel
    rw [base] at b
    have ha := component_two_budget (b := 20) hP hS (by decide +kernel) E
    have c2 : (1+1/(2:ℚ)^a) ≤ 1+1/(2:ℚ)^20 := by
      gcongr
      norm_num
    have c17 := kk_le (z := 17) (a := 17) (by decide) (by decide) he
    have cr : (1+1/(r:ℚ)) ≤ 1+1/(8191:ℚ) := by
      have hpos : (0:ℚ) < 8191 := by norm_num
      exact add_le_add_right (one_div_le_one_div_of_le hpos (by exact_mod_cast low)) 1
    have bound := mul_le_mul (mul_le_mul c2 c17 (by positivity) (by positivity))
      (mul_le_mul_of_nonneg_right cr (by norm_num : (0:ℚ) ≤ 17825792/8914003))
      (by positivity) (by positivity)
    rw [b] at bound
    norm_num at bound
  let s := Q.min' nonempty
  have hs := Finset.mem_erase.mp (show s ∈ Q from Finset.min'_mem Q nonempty)
  have gap (B : ℕ) (crit : 2 ≤ (1+1/(B:ℚ))*∏ q ∈ insert r corePrimes, (1+1/(q:ℚ))) :
      B < s := component_gap hP (by decide : Nat.Prime 17) E sub crit s
        (Finset.mem_sdiff.mp hs.2).1 (by
          intro bad
          exact (Finset.mem_insert.mp bad).elim hs.1 (Finset.mem_sdiff.mp hs.2).2)
  have less := first s hs.2
  refine ⟨s,hs.2,by omega,fun p hp ne => Finset.min'_le _ p (Finset.mem_erase.mpr ⟨ne,hp⟩),?_,?_,?_⟩
  all_goals rintro rfl; apply gap; decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- For a unitary perfect number with 17 as its unique repeated odd prime,
the presence of 37, 127 and 271 forces two additional primes. The first lies
in the stated list, and the three smallest choices force explicit gaps before the second.
There are no lower-bound or congruence assumptions on either exceptional exponent. -/
theorem ten_prime_window {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hrep : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (h37n : 37 ∣ n) (h127n : 127 ∣ n) (h271n : 271 ∣ n) :
    ∃ r ∈ ({8191,8287,9397,16183,18427,28447,33151,34543,34687,37591} : Finset ℕ),
      r ∈ n.primeFactors ∧ (∀ p ∈ n.primeFactors,
        p ∉ ({2,17,3,5,7,19,37,127,271} : Finset ℕ) → r ≤ p) ∧
      ∃ s ∈ n.primeFactors, r < s ∧
        (∀ p ∈ n.primeFactors, p ∉ ({2,17,3,5,7,19,37,127,271} : Finset ℕ) → p ≠ r → s ≤ p) ∧
        (r=8191 → 472460 < s) ∧ (r=8287 → 283230 < s) ∧ (r=9397 → 56232 < s) := by
  classical
  have hz : Nat.Prime 17 := by decide
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated h.2.ne' hrep
  obtain ⟨hP,E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨hz,hzn,h.2.ne'⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({17} : Finset ℕ))
  have mem (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h17 : p ≠ 17) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp,hd,h.2.ne'⟩⟩,
      by simpa using h17⟩
  have hk : ∀ c : ℕ, c.Prime → c ∣ 17^n.factorization 17 → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨close,_,uni,_,_,_,from17,spent⟩ := facts hP hk E
  have h37 := mem 37 (by decide) (by decide) (by decide) h37n
  have h127 := mem 127 (by decide) (by decide) (by decide) h127n
  have h271 := mem 271 (by decide) (by decide) (by decide) h271n
  have h19 : 19 ∈ P := close 19 (by decide) (by decide) (by decide) 37 h37 (by decide)
  have h5 : 5 ∈ P := close 5 (by decide) (by decide) (by decide) 19 h19 (by decide)
  have h3 : 3 ∈ P := close 3 (by decide) (by decide) (by decide) 5 h5 (by decide)
  have he2 := (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hrep 17).mpr rfl).2.2
  have he : 4 ≤ n.factorization 17 := by
    by_contra! low
    rcases (show n.factorization 17 = 2 ∨ n.factorization 17 = 3 by omega) with k | k
    · exact spent 5 (by decide) (by decide) (by decide) (by rw [k]; decide) 19 h19 (by decide)
    · exact spent 3 (by decide) (by decide) (by decide) (by rw [k]; decide) 5 h5 (by decide)
  have he5 : 5 ≤ n.factorization 17 := by
    by_contra! low
    have eq : n.factorization 17 = 4 := by omega
    have hm := from17 41761 (by norm_num) (by decide) (by decide) (by rw [eq]; decide +kernel)
    have collision := uni 19 (by decide) (by decide) (by decide) 37 h37 41761 hm (by decide) (by decide)
    omega
  have ha : 11 ≤ padicValNat 2 n := component_two_budget (S := {127,271}) hP (by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact h127
    · obtain rfl := Finset.mem_singleton.mp hp
      exact h271) (by decide +kernel) E
  have h7 : 7 ∈ P := seven_mem hP E ha he
  have sub : corePrimes ⊆ P := by
    intro p hp
    simp only [corePrimes,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨r,hr,hrT,least⟩ := core_window hP he sub E
  have lower : ∀ x ∈ ({8191,8287,9397,16183,18427,28447,33151,34543,34687,37591} : Finset ℕ),
      8191 ≤ x := by decide
  obtain ⟨s,hsT,lt,next,g1,g2,g3⟩ := second_after_core hP he5 sub E hrT (lower r hr) least
  have inN {q : ℕ} (hq : q ∈ P \ corePrimes) : q ∈ n.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).1
  have outside (p : ℕ) (hp : p ∈ n.primeFactors) (hn : p ∉ insert 2 (insert 17 corePrimes)) :
      p ∈ P \ corePrimes := by
    simp only [Finset.mem_insert,not_or] at hn
    have hm := Nat.mem_primeFactors.mp hp
    exact Finset.mem_sdiff.mpr ⟨mem _ hm.1 hn.1 hn.2.1 hm.2.1,hn.2.2⟩
  exact ⟨r,hr,inN hrT,fun p hp hn => least p (outside p hp hn),s,inN hsT,lt,
    fun p hp hn => next p (outside p hp hn),g1,g2,g3⟩

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 → 7 ∣ n → 5 ∣ n → ¬ 13 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 139 ≤ p ∧ 7 ∣ p + 1) →
    19 ∣ n → ¬ 31 ∣ n →
    37 ∣ n → ¬67 ∣ n → ¬151 ∣ n →
    (∀ p ∈ n.primeFactors, p ∉ ({2,17,3,5,7,19,37} : Finset ℕ) → 85 < p) →
    (127 ∣ n → 271 ∣ n → ∀ p ∈ n.primeFactors,
      p ∉ ({2,17,3,5,7,19,37,127,271} : Finset ℕ) → 8051 < p) →
    (127 ∣ n → 271 ∣ n → ∃ r ∈ ({8191,8287,9397,16183,18427,28447,33151,34543,34687,37591} : Finset ℕ),
      r ∈ n.primeFactors ∧ (∀ p ∈ n.primeFactors,
        p ∉ ({2,17,3,5,7,19,37,127,271} : Finset ℕ) → r ≤ p) ∧
      ∃ s ∈ n.primeFactors, r < s ∧
        (∀ p ∈ n.primeFactors, p ∉ ({2,17,3,5,7,19,37,127,271} : Finset ℕ) → p ≠ r → s ≤ p) ∧
        (r=8191 → 472460 < s) ∧ (r=8287 → 283230 < s) ∧ (r=9397 → 56232 < s)) →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 → 7 ∣ n → 5 ∣ n → ¬ 13 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 139 ≤ p ∧ 7 ∣ p + 1) →
    19 ∣ n → ¬ 31 ∣ n →
    67 ∣ n → ¬37 ∣ n → (127 ∣ n ∨ 271 ∣ n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H3_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max 10 (max A B), ?_⟩
  intro n h hrep he ha cop h7 h5 h13 hs h19 h31 _
  by_cases low : padicValNat 2 n ≤ 10
  · exact low.trans (le_max_left _ _)
  have hz : Nat.Prime 17 := by decide
  have he2 := (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hrep 17).mpr rfl).2.2
  have hd := Nat.dvd_of_mod_eq_zero he
  have h256 := Nat.le_of_dvd (show 0 < n.factorization 17 by omega) hd
  rcases forced_prime_alternatives h hrep (by omega) (by omega) h19 h13 h31 with hleft | hright
  · obtain ⟨h37, ex67, ex151, gap, wide⟩ := hleft
    have := hA n h hrep he ha cop h7 h5 h13 hs h19 h31 h37 ex67 ex151 gap wide
      (fun h127 h271 => ten_prime_window h hrep h37 h127 h271)
    omega
  · obtain ⟨h67, ex37, pick⟩ := hright
    have := hB n h hrep he ha cop h7 h5 h13 hs h19 h31 h67 ex37 pick
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H3_R1_H2_R1
