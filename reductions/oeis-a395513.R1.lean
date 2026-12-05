import OMAStatements.S_oeis_a395513

/-!
# Prime-signature density records in OEIS A395513

Seven of the nine proposed earliest maxima are proved here. For every e ≥ 2
the first maximum for prime e-th powers occurs at 2^e, since each prime base p
gives a distinct p - 1 and (p - 1) 2^e ≤ p^e.

For p²q and p³q with p and q distinct primes, split at p = 40. For small p use
15 π(t) ≤ 4t + 50, obtained by counting residues modulo 30. For larger p a
telescoping sum bounds the count. These bounds apply at all cutoffs from
3000 and 1700 respectively. Below them, Lean checks the counts at endpoints
of intervals and uses monotonicity between endpoints.

The remaining hypotheses concern products of two and three distinct primes.
Source: https://oeis.org/A395513
-/

namespace OMA.R_oeis_a395513_R1
open OMA.S_oeis_a395513

/-- Large cutoffs for products of two distinct primes. -/
def H1 : Prop := ∀ j : ℕ, 3000 < j → Q 6 j * 95 ≤ 30 * j

/-- Density and first attainment for products of three distinct primes. -/
def H2 : Prop := ∀ j : ℕ, 1 ≤ j →
  Q 30 j * 7109105 ≤ Q 30 7109105 * j ∧ (j < 7109105 → Q 30 j * 7109105 < Q 30 7109105 * j)

lemma record_of_bounds {N k c : ℕ} (hk : 0 < k) (hc : Q N k = c)
    (upper : ∀ j : ℕ, 1 ≤ j → Q N j * k ≤ c * j)
    (earlier : ∀ j : ℕ, 1 ≤ j → j < k → Q N j * k < c * j) :
    IsLeast {k : ℕ | 1 ≤ k ∧ ∀ j : ℕ, 1 ≤ j →
      (Q N j : ℚ) / j ≤ (Q N k : ℚ) / k} k := by
  refine ⟨⟨hk, ?_⟩, ?_⟩
  · intro j hj
    rw [div_le_div_iff₀ (by exact_mod_cast hj : (0 : ℚ) < j)
      (by exact_mod_cast hk : (0 : ℚ) < k), hc]
    exact_mod_cast upper j hj
  · intro j ⟨hj, hmax⟩
    by_contra! hlt
    have h := hmax k hk
    rw [div_le_div_iff₀ (by exact_mod_cast hk : (0 : ℚ) < k)
      (by exact_mod_cast hj : (0 : ℚ) < j), hc] at h
    have : c * j ≤ Q N j * k := by exact_mod_cast h
    exact (earlier j hj hlt).not_ge this

lemma sig_calc (m : ℕ) : sig m = m.primeFactors.val.map (fun p => m.primeFactorsList.count p) := by
  simp [sig]

lemma base_of_singleton {m e : ℕ} (hm : 0 < m) (h : sig m = {e}) :
    ∃ p : ℕ, p.Prime ∧ m = p ^ e := by
  have hc : m.primeFactors.card = 1 := by
    simpa [sig] using congrArg Multiset.card h
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
  have hmem : p ∈ m.primeFactors := by simp [hp]
  have hv : m.factorization p = e := by simpa [sig, hp] using h
  refine ⟨p, (Nat.mem_primeFactors.mp hmem).1, ?_⟩
  simpa [hp, hv] using Nat.prod_primeFactors_pow_factorization hm.ne'

lemma sig_two_pow {e : ℕ} (he : 0 < e) : sig (2 ^ e) = {e} := by
  simp [sig, Nat.primeFactors_prime_pow he.ne' Nat.prime_two,
    Nat.prime_two]

lemma scaled_base {p e : ℕ} (hp : 2 ≤ p) (he : 2 ≤ e) : (p - 1) * 2 ^ e ≤ p ^ e := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  have h : (2 + u - 1) * 2^2 ≤ (2 + u)^2 := by
    rw [show 2 + u - 1 = 1 + u by omega]
    nlinarith [Nat.zero_le (u * u)]
  rw [pow_add, pow_add]
  simpa only [← Nat.mul_assoc] using Nat.mul_le_mul h
    (Nat.pow_le_pow_left (by omega : 2 ≤ 2 + u) d)

lemma prime_power_bound {e : ℕ} (he : 2 ≤ e) (j : ℕ) :
    Q (2 ^ e) j ≤ j / 2 ^ e := by
  let s := Finset.Icc 1 (j / 2 ^ e)
  have sub : ((Finset.Icc 1 j).filter fun m => sig m = sig (2 ^ e)) ⊆
      s.image (fun i => (i+1)^e) := by
    intro m hm
    obtain ⟨hi, hs⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmj⟩ := Finset.mem_Icc.mp hi
    obtain ⟨p, hp, rfl⟩ := base_of_singleton hm1 (hs.trans (sig_two_pow (by omega)))
    refine Finset.mem_image.mpr ⟨p - 1, Finset.mem_Icc.mpr ⟨by have := hp.two_le; omega,
      (Nat.le_div_iff_mul_le (by positivity)).mpr ((scaled_base hp.two_le he).trans hmj)⟩, ?_⟩
    rw [Nat.sub_add_cancel hp.one_lt.le]
  exact (Finset.card_le_card sub).trans
    (Finset.card_image_le.trans (by simp [s]))

lemma power_record {e : ℕ} (he : 2 ≤ e) :
    IsLeast {k : ℕ | 1 ≤ k ∧ ∀ j : ℕ, 1 ≤ j →
      (Q (2 ^ e) j : ℚ) / j ≤ (Q (2 ^ e) k : ℚ) / k} (2^e) := by
  have hpos : 0 < 2^e := by positivity
  have upper (j : ℕ) : Q (2^e) j * 2^e ≤ j :=
    (Nat.le_div_iff_mul_le hpos).mp (prime_power_bound he j)
  have hk : Q (2^e) (2^e) = 1 := by
    have h1 : 0 < Q (2^e) (2^e) := Finset.card_pos.mpr
      ⟨2^e, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, le_rfl⟩, rfl⟩⟩
    have h2 := prime_power_bound he (2^e)
    rw [Nat.div_self hpos] at h2
    omega
  refine record_of_bounds hpos hk (fun j _ => by simpa using upper j) ?_
  intro j hj hjk
  have h := prime_power_bound he j
  rw [Nat.div_eq_of_lt hjk] at h
  simp [Nat.eq_zero_of_le_zero h]
  omega

lemma one_record :
    IsLeast {k : ℕ | 1 ≤ k ∧ ∀ j : ℕ, 1 ≤ j →
      (Q 1 j : ℚ) / j ≤ (Q 1 k : ℚ) / k} 1 := by
  refine record_of_bounds (c := 1) (by decide) (by simp only [Q, sig_calc]; decide +kernel) ?_ (by omega)
  intro j hj
  simpa [Q] using (Finset.card_filter_le (Finset.Icc 1 j) (fun m => sig m = sig 1))

lemma prime_record :
    IsLeast {k : ℕ | 1 ≤ k ∧ ∀ j : ℕ, 1 ≤ j →
      (Q 2 j : ℚ) / j ≤ (Q 2 k : ℚ) / k} 3 := by
  have hs : sig 2 = {1} := by rw [sig_calc]; decide +kernel
  have bound (j : ℕ) : Q 2 j ≤ 1 + (j-1)/2 := by
    let s := Finset.Icc 1 ((j-1)/2)
    have sub : ((Finset.Icc 1 j).filter fun m => sig m = sig 2) ⊆
        insert 2 (s.image (fun i => 2 * i + 1)) := by
      intro m hm
      obtain ⟨hi, h⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1, hmj⟩ := Finset.mem_Icc.mp hi
      obtain ⟨p, hp, hval⟩ := base_of_singleton hm1 (h.trans hs)
      rw [pow_one] at hval
      subst m
      rcases hp.eq_two_or_odd' with h2 | ho
      · simp [h2]
      · apply Finset.mem_insert_of_mem
        obtain ⟨u, hu⟩ := ho
        exact Finset.mem_image.mpr ⟨u, Finset.mem_Icc.mpr ⟨by have := hp.two_le; omega,
          by omega⟩, by omega⟩
    have b := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    have c := Finset.card_image_le (s := s) (f := fun i => 2*i+1)
    have d : s.card = (j-1)/2 := by simp [s]
    change ((Finset.Icc 1 j).filter fun m => sig m = sig 2).card ≤ _
    omega
  refine record_of_bounds (c := 2) (by decide) (by simp only [Q, sig_calc]; decide +kernel) ?_ ?_
  · intro j hj
    by_cases h : j < 3
    · interval_cases j <;> simp only [Q, sig_calc] <;> decide +kernel
    · have := bound j; omega
  · intro j hj h
    interval_cases j <;> simp only [Q, sig_calc] <;> decide +kernel


lemma mixed_factors {m e : ℕ} (hm : 0 < m) (h : sig m = {e, 1}) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p ^ e * q := by
  have hc : m.primeFactors.card = 2 := by simpa [sig] using congrArg Multiset.card h
  obtain ⟨p, q, hpq, hs⟩ := Finset.card_eq_two.mp hc
  have hp := (Nat.mem_primeFactors.mp (show p ∈ m.primeFactors by simp [hs])).1
  have hq := (Nat.mem_primeFactors.mp (show q ∈ m.primeFactors by simp [hs])).1
  have hh : ({m.factorization p, m.factorization q} : Multiset ℕ) = {e, 1} := by
    simpa [sig, hs, hpq] using h
  have hv := Nat.prod_primeFactors_pow_factorization hm.ne'
  rw [hs, Finset.prod_insert (by simpa using hpq), Finset.prod_singleton] at hv
  have hvp : m.factorization p = e ∨ m.factorization p = 1 := by
    have : m.factorization p ∈ ({e, 1} : Multiset ℕ) := hh ▸ (by simp)
    simpa using this
  rcases hvp with hpe | hp1
  · rw [hpe] at hh hv
    have hq1 : m.factorization q = 1 := by simpa using hh
    exact ⟨p, q, hp, hq, by simpa [hq1] using hv⟩
  · rw [hp1] at hh hv
    have hqe : m.factorization q = e := by
      rw [Multiset.pair_comm e 1] at hh
      simpa using hh
    exact ⟨q, p, hq, hp, by simpa [hqe, mul_comm] using hv⟩

lemma prime_upper (t : ℕ) : 15 * t.primeCounting ≤ 4 * t + 50 := by
  by_cases hsmall : t < 210
  · have cert : ∀ s : Fin 210, 15 * s.val.primeCounting ≤ 4 * s.val + 50 := by decide +kernel
    exact cert ⟨t, hsmall⟩
  · have h := Nat.primeCounting_add_le (a := 30) (k := 210) (by decide) (by decide) (t-210)
    rw [show 210 + (t-210) = t by omega, show Nat.primeCounting 210 = 46 by decide +kernel,
      show Nat.totient 30 = 8 by decide +kernel] at h
    omega

lemma tail_floor (k : ℕ) (hk : 0 < k) (j t : ℕ) :
    (∑ i ∈ Finset.range t, j / (k+i+1)^2) + j / (k+t) ≤ j / k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    let a := k+t
    have ha : 0 < a := by dsimp [a]; omega
    have b : (j / (a+1)^2) * a ≤ j / (a+1) := calc
      _ ≤ (j / (a+1)^2) * (a+1) := Nat.mul_le_mul_left _ (by omega)
      _ = ((j / (a+1)) / (a+1)) * (a+1) := by rw [Nat.div_div_eq_div_mul, pow_two]
      _ ≤ _ := Nat.div_mul_le_self _ _
    have hstep : j / (a+1)^2 + j / (a+1) ≤ j / a := by
      apply (Nat.le_div_iff_mul_le ha).mpr
      calc
        _ = (j / (a+1)^2) * a + (j / (a+1)) * a := Nat.add_mul _ _ _
        _ ≤ j/(a+1) + j/(a+1)*a := Nat.add_le_add_right b _
        _ = j/(a+1)*(a+1) := by ring
        _ ≤ j := Nat.div_mul_le_self _ _
    change (∑ i ∈ Finset.range t, j / (k+i+1)^2) + j / (a+1)^2 + j / (a+1) ≤ j / k
    change (∑ i ∈ Finset.range t, j / (k+i+1)^2) + j / a ≤ j / k at ih
    omega

lemma mixed_count {N e : ℕ} (hs : sig N = {e, 1}) (he : 2 ≤ e) (j : ℕ) :
    Q N j ≤ (∑ p ∈ Nat.primesLE 40, (j / p^e).primeCounting)
      + ∑ i ∈ Finset.range j, j / (40+i+1)^e := by
  let small (p : ℕ) := (j / p^e).primesLE.image (fun q => p^e * q)
  let large (i : ℕ) := (Finset.Icc 1 (j / (40+i+1)^e)).image (fun q => (40+i+1)^e * q)
  let s := (Nat.primesLE 40).biUnion small
  let t := (Finset.range j).biUnion large
  have sub : ((Finset.Icc 1 j).filter fun m => sig m = sig N) ⊆ s ∪ t := by
    intro m hm
    obtain ⟨hi, hsig⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmj⟩ := Finset.mem_Icc.mp hi
    obtain ⟨p,q,hp,hq,rfl⟩ := mixed_factors hm1 (hsig.trans hs)
    have hqj : q ≤ j / p ^ e := (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr
      (by simpa [Nat.mul_comm] using hmj)
    by_cases hsmall : p ≤ 40
    · apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨p, Nat.mem_primesLE.mpr ⟨hsmall, hp⟩,
        Finset.mem_image.mpr ⟨q, Nat.mem_primesLE.mpr ⟨hqj, hq⟩, rfl⟩⟩
    · apply Finset.mem_union_right
      have hpp : p ≤ p^e := calc
        p = p^1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right hp.pos (by omega)
      have hpj : p ≤ j := hpp.trans ((Nat.le_mul_of_pos_right _ hq.pos).trans hmj)
      refine Finset.mem_biUnion.mpr ⟨p-41, Finset.mem_range.mpr (by omega), ?_⟩
      dsimp [large]
      rw [show 40+(p-41)+1 = p by omega]
      exact Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq.pos, hqj⟩, rfl⟩
  have hsmall : s.card ≤ ∑ p ∈ Nat.primesLE 40, (j / p^e).primeCounting := by
    apply Finset.card_biUnion_le.trans
    exact Finset.sum_le_sum fun p _ => Finset.card_image_le.trans (Nat.primesLE_card_eq_primeCounting _).le
  have hlarge : t.card ≤ ∑ i ∈ Finset.range j, j / (40+i+1)^e := by
    apply Finset.card_biUnion_le.trans
    exact Finset.sum_le_sum fun i _ => Finset.card_image_le.trans (by simp)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le s t).trans (Nat.add_le_add hsmall hlarge))

lemma mixed_tail (j d : ℕ) :
    (∑ i ∈ Finset.range j, j / (40+i+1)^(d+2)) ≤ j / 40^(d+1) := by
  have h (i : ℕ) : j / (40+i+1)^(d+2) ≤ (j/40^d) / (40+i+1)^2 := by
    rw [Nat.div_div_eq_div_mul, pow_add]
    exact Nat.div_le_div_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) d)) (by positivity)
  have ht := tail_floor 40 (by decide) (j/40^d) j
  calc
    _ ≤ ∑ i ∈ Finset.range j, (j/40^d) / (40+i+1)^2 := Finset.sum_le_sum fun i _ => h i
    _ ≤ (j/40^d)/40 := (Nat.le_add_right _ _).trans ht
    _ = _ := by rw [Nat.div_div_eq_div_mul, pow_succ]

lemma cast_div_upper (x y : ℕ) (hy : 0 < y) : ((x / y : ℕ) : ℚ) ≤ (x : ℚ) / y := by
  apply (le_div_iff₀ (by exact_mod_cast hy)).mpr
  exact_mod_cast Nat.div_mul_le_self x y

lemma mixed_estimate {N d : ℕ} (hs : sig N = {d+2, 1}) (j : ℕ) :
    (Q N j : ℚ) ≤ (j : ℚ) * ((∑ p ∈ Nat.primesLE 40, (4/15:ℚ) / (p:ℚ)^(d+2))
      + 1 / (40:ℚ)^(d+1)) + 40 := by
  have h := (mixed_count hs (by omega) j).trans (Nat.add_le_add_left (mixed_tail j d) _)
  have hrat : (Q N j : ℚ) ≤
      (∑ p ∈ Nat.primesLE 40, ((j/p^(d+2)).primeCounting : ℚ)) + ((j/40^(d+1) : ℕ) : ℚ) := by
    exact_mod_cast h
  have hpi (p : ℕ) (hp : p ∈ Nat.primesLE 40) :
      ((j/p^(d+2)).primeCounting : ℚ) ≤ (j:ℚ) * ((4/15:ℚ) / (p:ℚ)^(d+2)) + 50/15 := by
    have h1 : (15:ℚ) * (j/p^(d+2)).primeCounting ≤ 4*((j/p^(d+2) : ℕ):ℚ) + 50 := by
      exact_mod_cast prime_upper (j/p^(d+2))
    have h2 := cast_div_upper j (p^(d+2)) (pow_pos (Nat.prime_of_mem_primesLE hp).pos _)
    push_cast at h2
    calc
      _ ≤ (4/15:ℚ)*((j/p^(d+2) : ℕ):ℚ) + 50/15 := by linarith
      _ ≤ (4/15:ℚ)*((j:ℚ)/(p:ℚ)^(d+2)) + 50/15 := by linarith
      _ = _ := by ring
  have htotal := Finset.sum_le_sum hpi
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    Nat.primesLE_card_eq_primeCounting] at htotal
  have htail := cast_div_upper j (40^(d+1)) (by positivity)
  push_cast at htail
  rw [show (40:ℕ).primeCounting = 12 by decide +kernel] at htotal
  apply (hrat.trans (add_le_add htotal htail)).trans_eq
  push_cast
  ring

set_option maxHeartbeats 1500000 in
lemma large_square (j : ℕ) (hj : 3000 ≤ j) : Q 12 j * 76 ≤ 12 * j := by
  have hs : sig 12 = {0+2, 1} := by rw [sig_calc]; decide +kernel
  have h := mixed_estimate (d := 0) hs j
  have hc : (∑ p ∈ Nat.primesLE 40, (4/15:ℚ) / (p:ℚ)^(0+2 : ℕ))
      + 1 / (40:ℚ)^(0+1 : ℕ) ≤ 13/90 := by decide +kernel
  have hb : (Q 12 j : ℚ) ≤ (j:ℚ) * (13/90) + 40 :=
    h.trans (add_le_add (mul_le_mul_of_nonneg_left hc (show (0 : ℚ) ≤ j by positivity)) le_rfl)
  have hj' : (3000:ℚ) ≤ j := by exact_mod_cast hj
  have hr : (Q 12 j:ℚ) * 76 ≤ 12 * (j:ℚ) := by linarith
  exact_mod_cast hr

set_option maxHeartbeats 1500000 in
lemma large_cube (j : ℕ) (hj : 1700 ≤ j) : Q 24 j * 56 ≤ 4 * j := by
  have hs : sig 24 = {1+2, 1} := by rw [sig_calc]; decide +kernel
  have h := mixed_estimate (d := 1) hs j
  have hc : (∑ p ∈ Nat.primesLE 40, (4/15:ℚ) / (p:ℚ)^(1+2 : ℕ))
      + 1 / (40:ℚ)^(1+1 : ℕ) ≤ 1/21 := by decide +kernel
  have hb : (Q 24 j : ℚ) ≤ (j:ℚ) * (1/21) + 40 :=
    h.trans (add_le_add (mul_le_mul_of_nonneg_left hc (show (0 : ℚ) ≤ j by positivity)) le_rfl)
  have hj' : (1700:ℚ) ≤ j := by exact_mod_cast hj
  have hr : (Q 24 j:ℚ) * 56 ≤ 4 * (j:ℚ) := by linarith
  exact_mod_cast hr

lemma q_mono (N : ℕ) {a b : ℕ} (h : a ≤ b) : Q N a ≤ Q N b :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h))

lemma intervals {N k c B : ℕ} (blocks : List (ℕ × ℕ))
    (covering : ∀ j : Fin (B+1), 0 < j.val →
      blocks.any (fun b => decide (b.1 ≤ j.val ∧ j.val ≤ b.2)) = true)
    (counts : ∀ b ∈ blocks, Q N b.2 * k ≤ c * b.1 ∧
      (b.1 < k → Q N b.2 * k < c * b.1)) :
    ∀ j : ℕ, 1 ≤ j → j ≤ B → Q N j * k ≤ c*j ∧ (j < k → Q N j*k < c*j) := by
  intro j hj hB
  obtain ⟨b,hb,hh⟩ := List.any_eq_true.mp (covering ⟨j, by omega⟩ hj)
  obtain ⟨hlo,hhi⟩ := of_decide_eq_true hh
  have hu := Nat.mul_le_mul_right k (q_mono N hhi)
  have hl := Nat.mul_le_mul_left c hlo
  obtain ⟨hc,he⟩ := counts b hb
  exact ⟨hu.trans (hc.trans hl), fun hjk => lt_of_le_of_lt hu
    (lt_of_lt_of_le (he (lt_of_le_of_lt hlo hjk)) hl)⟩

lemma cover_from_ends {j : ℕ} (ends : List ℕ) (l : ℕ) (hl : l ≤ j)
    (hu : ∃ y ∈ ends, j ≤ y) : ((l :: ends.map (· + 1)).zip ends).any
    (fun b => decide (b.1 ≤ j ∧ j ≤ b.2)) = true := by
  induction ends generalizing l with
  | nil => simp at hu
  | cons x xs ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.any_cons, Bool.or_eq_true]
    by_cases hx : j ≤ x
    · exact Or.inl (decide_eq_true ⟨hl,hx⟩)
    · apply Or.inr
      apply ih (x+1) (by omega)
      obtain ⟨y, hy, hj⟩ := hu
      exact ⟨y, (List.mem_cons.mp hy).resolve_left (by rintro rfl; exact hx hj), hj⟩

lemma endpoint_bounds {N k c B : ℕ} (ends : List ℕ) (last : B ∈ ends)
    (checks : ∀ b ∈ (1 :: ends.map (· + 1)).zip ends, Q N b.2*k ≤ c*b.1 ∧
      (b.1 < k → Q N b.2*k < c*b.1)) :
    ∀ j : ℕ, 1 ≤ j → j ≤ B → Q N j*k ≤ c*j ∧ (j < k → Q N j*k < c*j) :=
  intervals _ (fun j hj => cover_from_ends ends 1 hj ⟨B,last,by have := j.isLt; omega⟩) checks
set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
lemma finite_6 : ∀ j : ℕ, 1 ≤ j → j ≤ 3000 →
    Q 6 j * 95 ≤ 30*j ∧ (j < 95 → Q 6 j * 95 < 30*j) := by
  apply endpoint_bounds [5, 9, 14, 20, 25, 33, 37, 38, 45, 54, 61, 68, 76, 85, 92, 94, 105, 117, 128, 140, 145, 157, 165, 182, 201, 213, 218, 225, 236, 252, 266, 294, 318, 334, 357, 390, 416, 452, 492, 532, 565, 613, 678, 744, 806, 885, 972, 1080, 1198, 1332, 1476, 1660, 1873, 2118, 2428, 2810, 3000] (by decide)
  simp only [Q, sig_calc]
  decide +kernel


set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
lemma finite_12 : ∀ j : ℕ, 1 ≤ j → j ≤ 3000 →
    Q 12 j * 76 ≤ 12*j ∧ (j < 76 → Q 12 j * 76 < 12*j) := by
  apply endpoint_bounds [11, 17, 19, 27, 43, 49, 51, 62, 67, 74, 75, 91, 98, 115, 146, 171, 211, 267, 337, 435, 602, 872, 1358, 2283, 3000] (by decide)
  simp only [Q, sig_calc]
  decide +kernel


set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
lemma finite_24 : ∀ j : ℕ, 1 ≤ j → j ≤ 1700 →
    Q 24 j * 56 ≤ 4*j ∧ (j < 56 → Q 24 j * 56 < 4*j) := by
  apply endpoint_bounds [23, 39, 53, 55, 87, 134, 183, 249, 343, 487, 775, 1303, 1700] (by decide)
  simp only [Q, sig_calc]
  decide +kernel


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395513.main := by
  intro h1 h2 p hp
  simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_record
  · exact prime_record
  · exact power_record (e := 2) (by decide)
  · refine record_of_bounds (N := 6) (k := 95) (c := 30) (by decide)
      (by simp only [Q, sig_calc]; decide +kernel) ?_ ?_
    · intro j hj
      by_cases h : j ≤ 3000
      · exact (finite_6 j hj h).1
      · exact h1 j (by omega)
    · exact fun j hj h => (finite_6 j hj (by omega)).2 h
  · exact power_record (e := 3) (by decide)
  · refine record_of_bounds (N := 12) (k := 76) (c := 12) (by decide)
      (by simp only [Q, sig_calc]; decide +kernel) ?_ ?_
    · intro j hj
      by_cases h : j ≤ 3000
      · exact (finite_12 j hj h).1
      · exact large_square j (by omega)
    · exact fun j hj h => (finite_12 j hj (by omega)).2 h
  · exact power_record (e := 4) (by decide)
  · refine record_of_bounds (N := 24) (k := 56) (c := 4) (by decide)
      (by simp only [Q, sig_calc]; decide +kernel) ?_ ?_
    · intro j hj
      by_cases h : j ≤ 1700
      · exact (finite_24 j hj h).1
      · exact large_cube j (by omega)
    · exact fun j hj h => (finite_24 j hj (by omega)).2 h
  · exact record_of_bounds (c := Q 30 7109105) (by decide) rfl
      (fun j hj => (h2 j hj).1) (fun j hj => (h2 j hj).2)

end OMA.R_oeis_a395513_R1
