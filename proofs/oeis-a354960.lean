-- Adapted from lefttosolve2/open-math-agents proofs/oeis-a381420.lean (Apache-2.0), author @xor2k
import OMAStatements.S_oeis_a354960

namespace OMA.S_oeis_a354960

private noncomputable def b (k : ℕ) : ℕ := (terms k).headD 0

private noncomputable def d (k : ℕ) : ℕ := (b k).properDivisors.card

private theorem b_zero : b 0 = 2 := rfl

private theorem terms_succ (k : ℕ) : terms (k + 1) = b (k + 1) :: terms k := rfl

private theorem history (k x : ℕ) : x ∈ terms k ↔ x = 1 ∨ ∃ i ≤ k, b i = x := by
  induction k with
  | zero => simp [terms, b_zero, eq_comm, or_comm]
  | succ k ih =>
    rw [terms_succ, List.mem_cons, ih]
    constructor
    · rintro (h | h | ⟨i, hi, h⟩)
      · exact Or.inr ⟨k + 1, le_rfl, h.symm⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, h⟩
    · rintro (h | ⟨i, hi, h⟩)
      · exact Or.inr (Or.inl h)
      · by_cases e : i = k + 1
        · exact Or.inl (e ▸ h.symm)
        · exact Or.inr (Or.inr ⟨i, by omega, h⟩)

private theorem d_pos_of {k : ℕ} (h : 1 < b k) : 0 < d k :=
  Finset.card_pos.mpr ⟨1, Nat.one_mem_properDivisors_iff_one_lt.mpr h⟩

private theorem step_mem {k : ℕ} (hk : 1 < b k) :
    0 < b (k + 1) ∧ b (k + 1) ∉ terms k ∧ d k ∣ b (k + 1) := by
  have hd := d_pos_of hk
  have hne : {m : ℕ | 0 < m ∧ m ∉ terms k ∧ d k ∣ m}.Nonempty := by
    refine ⟨d k * ((terms k).sum + 1), Nat.mul_pos hd (Nat.succ_pos _), ?_, dvd_mul_right _ _⟩
    intro hm
    have h1 := List.le_sum_of_mem hm
    have h2 := Nat.le_mul_of_pos_left ((terms k).sum + 1) hd
    omega
  exact Nat.sInf_mem hne

private theorem b_gt (k : ℕ) : 1 < b k := by
  induction k with
  | zero => rw [b_zero]; decide
  | succ k ih =>
    have h := step_mem ih
    have h1 : b (k + 1) ≠ 1 := fun e => h.2.1 ((history _ _).2 (Or.inl e))
    have := h.1
    omega

private theorem step (k : ℕ) : 0 < b (k + 1) ∧ b (k + 1) ∉ terms k ∧ d k ∣ b (k + 1) :=
  step_mem (b_gt k)

private theorem d_pos (k : ℕ) : 0 < d k := d_pos_of (b_gt k)

private theorem candidate_le {k x : ℕ} (hx : 0 < x) (hf : x ∉ terms k) (hd : d k ∣ x) :
    b (k + 1) ≤ x :=
  Nat.sInf_le (s := {m : ℕ | 0 < m ∧ m ∉ terms k ∧ d k ∣ m}) ⟨hx, hf, hd⟩

private theorem b_injective : Function.Injective b := by
  have aux : ∀ i j, i < j → b i ≠ b j := by
    intro i j hlt he
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact (step k).2.1 ((history _ _).2 (Or.inr ⟨i, by omega, he⟩))
  intro i j h
  by_contra e
  rcases lt_or_gt_of_ne e with hlt | hlt
  · exact aux i j hlt h
  · exact aux j i hlt h.symm

private def Used (x : ℕ) : Prop := x = 1 ∨ ∃ i, b i = x

private def U (v M : ℕ) : Prop := ∀ j, 1 ≤ j → j ≤ M → Used (v * j)

private def All (v : ℕ) : Prop := ∀ j, 1 ≤ j → Used (v * j)

private theorem upto (i j : ℕ) (hj : 1 ≤ j) (h : d i * j ≤ b (i + 1)) : Used (d i * j) := by
  have hpos : 0 < d i * j := Nat.mul_pos (d_pos i) hj
  by_cases hm : d i * j ∈ terms i
  · rcases (history _ _).1 hm with e | ⟨k, _, e⟩
    · exact Or.inl e
    · exact Or.inr ⟨k, e⟩
  · have := candidate_le hpos hm (dvd_mul_right _ _)
    exact Or.inr ⟨i + 1, by omega⟩

private theorem many (g : ℕ) (hg : 0 < g) (I : Finset ℕ) (hI : ∀ i ∈ I, d i = g) :
    U g I.card := by
  intro j hj hjc
  have hex : ∃ i ∈ I, g * I.card ≤ b (i + 1) := by
    by_contra hcon
    have hsub : I.image (fun i => b (i + 1)) ⊆ (Finset.Ico 1 I.card).image (fun t => g * t) := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      have hlt : b (i + 1) < g * I.card := lt_of_not_ge fun h => hcon ⟨i, hi, h⟩
      obtain ⟨t, ht⟩ := (step i).2.2
      rw [hI i hi] at ht
      have hpos := (step i).1
      refine Finset.mem_image.2 ⟨t, Finset.mem_Ico.2 ⟨?_, ?_⟩, ht.symm⟩
      · rcases Nat.eq_zero_or_pos t with h0 | h0
        · rw [h0, Nat.mul_zero] at ht; omega
        · exact h0
      · rw [ht] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
    have hinj : Function.Injective (fun i => b (i + 1)) := by
      intro x y h
      have := b_injective h
      omega
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj] at h1
    have h2 := h1.trans Finset.card_image_le
    rw [Nat.card_Ico] at h2
    omega
  obtain ⟨i, hi, hle⟩ := hex
  have h := upto i j hj (by rw [hI i hi]; exact (Nat.mul_le_mul_left g hjc).trans hle)
  rwa [hI i hi] at h

private theorem recurrent (g : ℕ) (hg : 0 < g) (h : {k | d k = g}.Infinite) : All g := by
  intro j hj
  obtain ⟨I, hI, hc⟩ := h.exists_subset_card_eq j
  exact many g hg I (fun i hi => hI hi) j hj (by omega)

private theorem proper_card (n : ℕ) (hn : n ≠ 0) :
    n.divisors.card = n.properDivisors.card + 1 := by
  rw [← Nat.insert_self_properDivisors hn,
    Finset.card_insert_of_notMem Nat.self_notMem_properDivisors]

private theorem pow_card (p k : ℕ) (hp : p.Prime) : (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private theorem transfer (v M : ℕ) (hv : 0 < v) (hU : U v M) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ v ∧ p ≤ M) :
    U (2 * v.divisors.card - 1) S.card := by
  have hg : 0 < 2 * v.divisors.card - 1 := by
    have : 0 < v.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    omega
  have hex : ∀ p ∈ S, ∃ i, b i = v * p := by
    intro p hp
    obtain ⟨h1, _, h3⟩ := hS p hp
    rcases hU p h1.pos h3 with e | h
    · have := Nat.le_mul_of_pos_left p hv
      have := h1.two_le
      omega
    · exact h
  choose! f hf using hex
  have hinj : Set.InjOn f S := by
    intro x hx y hy h
    have e : v * x = v * y := by rw [← hf x hx, ← hf y hy, h]
    exact Nat.eq_of_mul_eq_mul_left hv e
  have hI : ∀ i ∈ S.image f, d i = 2 * v.divisors.card - 1 := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨h1, h2, _⟩ := hS p hp
    have hco : Nat.Coprime v p := (h1.coprime_iff_not_dvd.2 h2).symm
    have hc := Nat.Coprime.card_divisors_mul hco
    have h2c : p.divisors.card = 2 := by
      have := pow_card p 1 h1
      rwa [pow_one] at this
    rw [h2c, proper_card _ (Nat.mul_ne_zero (by omega) h1.ne_zero)] at hc
    unfold d
    rw [hf p hp]
    omega
  have := many _ hg _ hI
  rwa [Finset.card_image_of_injOn hinj] at this

private theorem all_step (v : ℕ) (hv : 0 < v) (h : All v) : All (2 * v.divisors.card - 1) := by
  intro j hj
  have hinf : ({p : ℕ | p.Prime} \ (v.primeFactors : Set ℕ)).Infinite :=
    Nat.infinite_setOf_prime.diff (Finset.finite_toSet _)
  obtain ⟨S, hS, hc⟩ := hinf.exists_subset_card_eq j
  have := transfer v (S.sup id) hv (fun i hi _ => h i hi) S (by
    intro p hp
    have hm := hS hp
    refine ⟨hm.1, fun hd => hm.2 ?_, Finset.le_sup (f := id) hp⟩
    exact Finset.mem_coe.2 (Nat.mem_primeFactors.2 ⟨hm.1, hd, by omega⟩))
  exact this j hj (by omega)

private theorem tau_le (v : ℕ) : v.divisors.card ≤ 2 * Nat.sqrt v := by
  have hsub : v.divisors ⊆ Finset.Icc 1 (Nat.sqrt v) ∪
      (Finset.Icc 1 (Nat.sqrt v)).image (fun t => v / t) := by
    intro x hx
    obtain ⟨hd, hv⟩ := Nat.mem_divisors.1 hx
    have hx0 : 0 < x := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hv)
    rw [Finset.mem_union]
    by_cases h : x ≤ Nat.sqrt v
    · exact Or.inl (Finset.mem_Icc.2 ⟨hx0, h⟩)
    · right
      refine Finset.mem_image.2 ⟨v / x, Finset.mem_Icc.2 ⟨?_, ?_⟩, Nat.div_div_self hd hv⟩
      · exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hv) hd) hx0
      · have h1 := Nat.lt_succ_sqrt v
        have h2 : v < (Nat.sqrt v + 1) * x :=
          lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ (by omega))
        have := (Nat.div_lt_iff_lt_mul hx0).2 h2
        omega
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_image_le (s := Finset.Icc 1 (Nat.sqrt v)) (f := fun t => v / t)
  rw [Nat.card_Icc] at h h2
  omega

private theorem cheb (h : ℕ) (hh : 4 ≤ h) :
    4 ^ h < h * (2 * h) ^ ((Finset.range (2 * h + 1)).filter Nat.Prime).card := by
  refine lt_of_lt_of_le (Nat.four_pow_lt_mul_centralBinom h hh) (Nat.mul_le_mul_left _ ?_)
  conv_lhs => rw [← Nat.prod_pow_factorization_centralBinom h]
  rw [← Finset.prod_filter_of_ne (p := Nat.Prime)]
  · apply Finset.prod_le_pow_card
    intro p _
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.pow_factorization_choose_le (by omega)
  · intro p _ hp
    by_contra hc
    apply hp
    rw [Nat.factorization_eq_zero_of_not_prime _ hc, pow_zero]

private theorem level (m n v : ℕ) (hm : 20 ≤ m) (hn : n ≤ 4 * m) (hv : 0 < v)
    (hvB : v ≤ 2 ^ (2 ^ (n + 1) + 4)) (hU : U v (2 ^ ((n + 1 + m) ^ 2))) :
    U (2 * v.divisors.card - 1) (2 ^ ((n + m) ^ 2)) := by
  obtain ⟨k, hk⟩ : ∃ k, k = n + m := ⟨_, rfl⟩
  have ex : (n + 1 + m) ^ 2 = k ^ 2 + 2 * k + 1 := by subst hk; ring
  have hsq : ∀ t, 20 ≤ t → (t + 1) ^ 2 ≤ 2 ^ t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ t ht ih =>
      rw [pow_succ 2 t]
      nlinarith
  have hxk : k ^ 2 + 2 * k + 1 ≤ 2 ^ k := by
    have := hsq k (by omega)
    nlinarith
  obtain ⟨x, hx⟩ : ∃ x, x = k ^ 2 + 2 * k + 1 := ⟨_, rfl⟩
  rw [ex, ← hx] at hU
  rw [← hk]
  have hx1 : 1 ≤ x := by omega
  have h2h : 2 * 2 ^ (x - 1) = 2 ^ x := by
    rw [← pow_succ']; congr 1; omega
  have h4 : 4 ≤ 2 ^ (x - 1) := by
    have : 2 ^ 2 ≤ 2 ^ (x - 1) := Nat.pow_le_pow_right (by decide) (by
      have : 20 ≤ k := by omega
      omega)
    simpa using this
  have hc := cheb _ h4
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, h2h, ← pow_mul, ← pow_add] at hc
  have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 hc
  obtain ⟨P, hP⟩ : ∃ P, P = (Finset.range (2 ^ x + 1)).filter Nat.Prime := ⟨_, rfl⟩
  rw [← hP] at hlt
  have hbig : 2 ^ (k ^ 2 + k + 1) < P.card + 1 := by
    have h1 : 2 ^ x < x * (P.card + 1) := by
      rw [Nat.mul_add, mul_one]; omega
    have h2 : 2 ^ (k ^ 2 + k + 1) * x ≤ 2 ^ x := by
      calc 2 ^ (k ^ 2 + k + 1) * x ≤ 2 ^ (k ^ 2 + k + 1) * 2 ^ k :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ x := by rw [← pow_add]; congr 1; omega
    have h3 : x * 2 ^ (k ^ 2 + k + 1) < x * (P.card + 1) := by
      rw [mul_comm]; exact lt_of_le_of_lt h2 h1
    exact Nat.lt_of_mul_lt_mul_left h3
  have hpf : v.primeFactors.card ≤ 2 ^ (n + 1) + 4 := by
    have h1 : 2 ^ v.primeFactors.card ≤ ∏ p ∈ v.primeFactors, p :=
      Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    have h2 := Nat.le_of_dvd hv (Nat.prod_primeFactors_dvd v)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 (h1.trans (h2.trans hvB))
  have hcount : 2 ^ (k ^ 2) ≤ (P \ v.primeFactors).card := by
    have h1 := Finset.le_card_sdiff v.primeFactors P
    have h2 : 2 ^ (n + 1) ≤ 2 ^ (k ^ 2) :=
      Nat.pow_le_pow_right (by decide) (by
        have : k ≤ k ^ 2 := Nat.le_self_pow (by decide) k
        omega)
    have h3 : 2 ^ (k ^ 2) * 8 ≤ 2 ^ (k ^ 2 + k + 1) := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have h5 : 2 ^ 3 ≤ 2 ^ (k ^ 2) := Nat.pow_le_pow_right (by decide) (by
      have : k ≤ k ^ 2 := Nat.le_self_pow (by decide) k
      omega)
    omega
  have ht := transfer v _ hv hU (P \ v.primeFactors) (by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hp
    rw [hP, Finset.mem_filter, Finset.mem_range] at h1
    refine ⟨h1.2, fun hd => h2 (Nat.mem_primeFactors.2 ⟨h1.2, hd, by omega⟩), by omega⟩)
  intro j hj hjk
  exact ht j hj (hjk.trans hcount)

private theorem exists_all : ∃ v, 0 < v ∧ All v := by
  by_contra hcon
  have hfin : ∀ v, 0 < v → {k | d k = v}.Finite := by
    intro v hv
    by_contra h
    exact hcon ⟨v, hv, recurrent v hv h⟩
  have hthr : ∀ L, ∃ M, ∀ v, 0 < v → v ≤ L → ¬ U v M := by
    intro L
    induction L with
    | zero => exact ⟨0, fun v h1 h2 => by omega⟩
    | succ L ih =>
      obtain ⟨M, hM⟩ := ih
      have : ∃ j, 1 ≤ j ∧ ¬ Used ((L + 1) * j) := by
        by_contra h
        apply hcon
        refine ⟨L + 1, Nat.succ_pos _, fun j hj => ?_⟩
        by_contra hu
        exact h ⟨j, hj, hu⟩
      obtain ⟨j, hj, hnu⟩ := this
      refine ⟨max M j, fun v h1 h2 hU => ?_⟩
      by_cases he : v = L + 1
      · subst he
        exact hnu (hU j hj (le_max_right _ _))
      · exact hM v h1 (by omega) (fun i hi him => hU i hi (him.trans (le_max_left _ _)))
  obtain ⟨M0, hM0⟩ := hthr (2 ^ 5)
  obtain ⟨m, hm⟩ : ∃ m, m = M0 + 20 := ⟨_, rfl⟩
  have hm20 : 20 ≤ m := by omega
  have desc : ∀ n, n ≤ 4 * m → ∀ v, 0 < v → v ≤ 2 ^ (2 ^ n + 4) →
      ¬ U v (2 ^ ((n + m) ^ 2)) := by
    intro n
    induction n with
    | zero =>
      intro _ v hv hvB hU
      refine hM0 v hv (by simpa using hvB) (fun j hj hjM => hU j hj ?_)
      have h1 : m < 2 ^ m := Nat.lt_pow_self (by decide)
      have h2 : 2 ^ m ≤ 2 ^ ((0 + m) ^ 2) :=
        Nat.pow_le_pow_right (by decide) (by
          rw [Nat.zero_add]; exact Nat.le_self_pow (by decide) m)
      omega
    | succ n ih =>
      intro hn v hv hvB hU
      have ht := level m n v hm20 (by omega) hv hvB hU
      have hτ : 0 < v.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      refine ih (by omega) _ (by omega) ?_ ht
      have hs : Nat.sqrt v ≤ 2 ^ (2 ^ n + 2) := by
        have h1 : v ≤ 2 ^ (2 ^ n + 2) * 2 ^ (2 ^ n + 2) := by
          rw [← pow_add]
          have e : 2 ^ n + 2 + (2 ^ n + 2) = 2 ^ (n + 1) + 4 := by rw [pow_succ]; omega
          rw [e]; exact hvB
        have h2 := Nat.sqrt_le_sqrt h1
        rwa [Nat.sqrt_eq] at h2
      have h3 := tau_le v
      have e : 2 ^ (2 ^ n + 4) = 4 * 2 ^ (2 ^ n + 2) := by
        rw [show 2 ^ n + 4 = (2 ^ n + 2) + 2 by omega, pow_add]; ring
      omega
  obtain ⟨r, hr⟩ : ∃ r, r = 4 * m := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = 2 ^ (2 ^ r + 4) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; exact Nat.one_le_pow _ _ (by decide)
  have hKfin : {k | d k ≤ E}.Finite := by
    have h : (⋃ v ∈ Set.Icc 1 E, {k | d k = v}).Finite :=
      (Set.finite_Icc 1 E).biUnion (fun v hv => hfin v hv.1)
    refine h.subset (fun k hk => ?_)
    exact Set.mem_biUnion (x := d k) ⟨d_pos k, hk⟩ rfl
  have h0 : d 0 ≤ E := by
    have : d 0 = 1 := by
      unfold d
      rw [b_zero]
      decide
    omega
  obtain ⟨t, ht, hmax⟩ := Set.exists_max_image _ id hKfin ⟨0, h0⟩
  have ht' : d t ≤ E := ht
  have hnext : E < d (t + 1) := by
    refine lt_of_not_ge (fun h => ?_)
    have := hmax (t + 1) h
    simp only [id_eq] at this
    omega
  have hxlow : 2 ^ (2 ^ r + 3) * 2 ^ (2 ^ r + 3) ≤ b (t + 1) := by
    have h1 := tau_le (b (t + 1))
    rw [proper_card _ (by have := (step t).1; omega)] at h1
    change d (t + 1) + 1 ≤ _ at h1
    have e : E = 2 * 2 ^ (2 ^ r + 3) := by rw [hE, ← pow_succ']
    have h2 : 2 ^ (2 ^ r + 3) ≤ Nat.sqrt (b (t + 1)) := by omega
    exact Nat.le_sqrt.1 h2
  have hG : 2 ^ ((r + m) ^ 2) ≤ 2 ^ (2 ^ r) := by
    apply Nat.pow_le_pow_right (by decide)
    have h1 : m < 2 ^ m := Nat.lt_pow_self (by decide)
    have h2 : (r + m) ^ 2 ≤ 2 ^ 5 * (2 ^ m * 2 ^ m) := by
      have e : (r + m) ^ 2 = 25 * (m * m) := by rw [hr]; ring
      rw [e]
      exact Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul h1.le h1.le)
    rw [← pow_add, ← pow_add] at h2
    exact h2.trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine desc r (by omega) (d t) (d_pos t) (hE ▸ ht') (fun j hj hjG => upto t j hj ?_)
  calc d t * j ≤ E * 2 ^ (2 ^ r) := Nat.mul_le_mul ht' (hjG.trans hG)
    _ ≤ 2 ^ (2 ^ r + 3) * 2 ^ (2 ^ r + 3) := by
      rw [hE, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ b (t + 1) := hxlow

private theorem three_one (h : All 3) : All 1 := by
  apply recurrent 1 (by decide)
  have hused : ({p : ℕ | p.Prime} \ Set.Iic 2) ⊆ b '' {k | d k = 1} := by
    rintro P ⟨hP, h2⟩
    have hP2 : 2 < P := not_le.1 h2
    have hP' : P.Prime := hP
    obtain ⟨j, hj⟩ := hP'.odd_of_ne_two (by omega)
    have h3 := h (2 ^ j) (Nat.one_le_pow _ _ (by decide))
    have hpow : 0 < 2 ^ j := Nat.pow_pos (by decide)
    rcases h3 with e | ⟨i, hi⟩
    · omega
    have hdi : d i = P := by
      have hco : Nat.Coprime 3 (2 ^ j) := Nat.Coprime.pow_right j (by decide)
      have hc := Nat.Coprime.card_divisors_mul hco
      rw [pow_card 2 j Nat.prime_two, show (Nat.divisors 3).card = 2 by decide,
        proper_card _ (by omega)] at hc
      unfold d
      rw [hi]
      omega
    have hu := upto i 1 le_rfl (by
      rw [mul_one]
      exact Nat.le_of_dvd (step i).1 (step i).2.2)
    rw [mul_one, hdi] at hu
    rcases hu with e | ⟨k, hk⟩
    · omega
    refine ⟨k, ?_, hk⟩
    show d k = 1
    unfold d
    rw [hk, Nat.Prime.properDivisors hP', Finset.card_singleton]
  have hinf : ({p : ℕ | p.Prime} \ Set.Iic 2).Infinite :=
    Nat.infinite_setOf_prime.diff (Set.finite_Iic 2)
  exact Set.Infinite.of_image b (hinf.mono hused)

private theorem all_one : All 1 := by
  have key : ∀ v, 0 < v → All v → All 1 := by
    intro v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro hv h
      have next_all := all_step v hv h
      by_cases hbig : 16 ≤ v
      · have h1 := tau_le v
        have h2 : 4 ≤ Nat.sqrt v := Nat.le_sqrt.2 (by omega)
        have h3 := Nat.sqrt_le v
        have h4 : 4 * Nat.sqrt v ≤ v := (Nat.mul_le_mul_right _ h2).trans h3
        have hτ : 0 < v.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
        exact ih (2 * v.divisors.card - 1) (by omega) (by omega) next_all
      · have c3 : All 3 → All 1 := three_one
        have via : ∀ w, 0 < w → 2 * w.divisors.card - 1 = 3 → All w → All 1 := by
          intro w hw e hA
          have := all_step w hw hA
          rw [e] at this
          exact c3 this
        have via2 : ∀ w u, 0 < w → 0 < u → 2 * w.divisors.card - 1 = u →
            2 * u.divisors.card - 1 = 3 → All w → All 1 := by
          intro w u hw hu e1 e2 hA
          have := all_step w hw hA
          rw [e1] at this
          exact via u hu e2 this
        have hlt : v < 16 := by omega
        interval_cases v
        · exact h
        · exact via 2 (by decide) (by decide) h
        · exact c3 h
        · exact via2 4 5 (by decide) (by decide) (by decide) (by decide) h
        · exact via 5 (by decide) (by decide) h
        · exact via2 6 7 (by decide) (by decide) (by decide) (by decide) h
        · exact via 7 (by decide) (by decide) h
        · exact via2 8 7 (by decide) (by decide) (by decide) (by decide) h
        · exact via2 9 5 (by decide) (by decide) (by decide) (by decide) h
        · exact via2 10 7 (by decide) (by decide) (by decide) (by decide) h
        · exact via 11 (by decide) (by decide) h
        · exact via2 12 11 (by decide) (by decide) (by decide) (by decide) h
        · exact via 13 (by decide) (by decide) h
        · exact via2 14 7 (by decide) (by decide) (by decide) (by decide) h
        · exact via2 15 7 (by decide) (by decide) (by decide) (by decide) h
  obtain ⟨v, hv, h⟩ := exists_all
  exact key v hv h

private theorem appears {x : ℕ} (hx : 1 < x) : ∃ i, b i = x := by
  rcases all_one x (by omega) with e | h
  · omega
  · simpa using h

private theorem terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms_succ, ih]

private theorem reverse_first (k : ℕ) : (terms k).reverse.getD 0 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [terms_succ, List.reverse_cons, List.getD_append, ih]
    simp [terms_length]

private theorem reverse_get {i k : ℕ} (h : i ≤ k) :
    (terms k).reverse.getD (i + 1) 0 = b i := by
  induction k with
  | zero =>
    have he : i = 0 := by omega
    subst i
    rfl
  | succ k ih =>
    rw [terms_succ, List.reverse_cons]
    by_cases hi : i ≤ k
    · rw [List.getD_append _ _ _ _ (by simp [terms_length]; omega), ih hi]
    · have he : i = k + 1 := by omega
      subst i
      rw [List.getD_append_right _ _ _ _ (by simp [terms_length])]
      rw [List.length_reverse, terms_length, show k + 1 + 1 = k + 2 by omega, Nat.sub_self]
      rfl

private theorem a_one : a 1 = 1 := by
  simpa [a] using reverse_first 1

private theorem a_shift (i : ℕ) : a (i + 2) = b i := by
  unfold a
  rw [if_neg (by omega : i + 2 ≠ 0)]
  exact reverse_get (by omega)

private theorem final : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  have split (n : ℕ) (hn : 1 ≤ n) : n = 1 ∨ ∃ i, n = i + 2 := by
    by_cases he : n = 1
    · exact Or.inl he
    · exact Or.inr ⟨n - 2, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rcases split n hn with rfl | ⟨i, rfl⟩
    · show 1 ≤ a 1
      rw [a_one]
    · show 1 ≤ a (i + 2)
      rw [a_shift]; exact (b_gt i).le
  · intro n hn m hm he
    rcases split n hn with rfl | ⟨i, rfl⟩ <;>
      rcases split m hm with rfl | ⟨j, rfl⟩
    · rfl
    · rw [a_one, a_shift] at he
      have := b_gt j
      omega
    · rw [a_one, a_shift] at he
      have := b_gt i
      omega
    · rw [a_shift, a_shift] at he
      rw [b_injective he]
  · intro x hx
    change 1 ≤ x at hx
    by_cases he : x = 1
    · subst x
      exact ⟨1, le_refl 1, a_one⟩
    · obtain ⟨i, hi⟩ := appears (show 1 < x by omega)
      exact ⟨i + 2, show 1 ≤ i + 2 by omega, (a_shift i).trans hi⟩

end OMA.S_oeis_a354960

open OMA.S_oeis_a354960

theorem OMA.solution : type_of% @OMA.S_oeis_a354960.main := by
  exact OMA.S_oeis_a354960.final
