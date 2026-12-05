import OMAStatements.S_oeis_a291834

namespace A291834Aux
open OMA.S_oeis_a291834

abbrev T5 := ℕ × ℕ × ℕ × ℕ × ℕ

def toMs (t : T5) : Multiset ℕ := ↑[t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2]

def ofMs (s : Multiset ℕ) : T5 :=
  ((s.sort (· ≤ ·)).getD 0 0, (s.sort (· ≤ ·)).getD 1 0, (s.sort (· ≤ ·)).getD 2 0,
    (s.sort (· ≤ ·)).getD 3 0, (s.sort (· ≤ ·)).getD 4 0)

def Srt (t : T5) : Prop :=
  t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2.1 ∧ t.2.2.2.1 ≤ t.2.2.2.2

lemma ofMs_spec {s : Multiset ℕ} (hs : Multiset.card s = 5) :
    toMs (ofMs s) = s ∧ Srt (ofMs s) := by
  have hl : (s.sort (· ≤ ·)).length = 5 := by rw [Multiset.length_sort, hs]
  have hp := Multiset.pairwise_sort s (· ≤ ·)
  have hc := Multiset.sort_eq s (· ≤ ·)
  unfold ofMs
  generalize s.sort (· ≤ ·) = l at hl hp hc ⊢
  match l, hl with
  | [a, b, c, d, e], _ =>
    subst hc
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil] at hp
    refine ⟨rfl, ?_⟩
    simp only [Srt, List.getD_cons_zero, List.getD_cons_succ]
    exact ⟨hp.1 b (by simp), hp.2.1 c (by simp), hp.2.2.1 d (by simp),
      hp.2.2.2.1 e (by simp)⟩

lemma toMs_inj {t t' : T5} (ht : Srt t) (ht' : Srt t') (h : toMs t = toMs t') : t = t' := by
  obtain ⟨a, b, c, d, e⟩ := t
  obtain ⟨a', b', c', d', e'⟩ := t'
  simp only [Srt] at ht ht'
  have hperm := Multiset.coe_eq_coe.1 h
  have hl := List.Perm.eq_of_pairwise' (r := (· ≤ ·))
    (by simp [List.pairwise_cons]; omega) (by simp [List.pairwise_cons]; omega) hperm
  simp only [List.cons.injEq] at hl
  obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := hl
  rfl

lemma prod_toMs (t : T5) :
    (toMs t).prod = t.1 * t.2.1 * t.2.2.1 * t.2.2.2.1 * t.2.2.2.2 := by
  simp [toMs]; ring

lemma card_toMs (t : T5) : Multiset.card (toMs t) = 5 := by simp [toMs]

lemma mem_tup {n : ℕ} {t : T5} : t ∈ ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ
    Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun t : ℕ × ℕ × ℕ × ℕ × ℕ =>
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2.1 ∧ t.2.2.2.1 ≤ t.2.2.2.2 ∧
      t.1 * t.2.1 * t.2.2.1 * t.2.2.2.1 * t.2.2.2.2 = n) ↔
    (∀ x ∈ toMs t, 1 ≤ x ∧ x ≤ n) ∧ Srt t ∧ (toMs t).prod = n := by
  rw [prod_toMs]
  obtain ⟨a, b, c, d, e⟩ := t
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Srt, toMs,
    Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  tauto

lemma transfer {m : ℕ} (hm : m ≠ 0) (h : ℕ → ℕ)
    (hmul : ∀ x y, x ≠ 0 → y ≠ 0 → h (x * y) = h x * h y)
    (hne : ∀ x, x ≠ 0 → h x ≠ 0) (hinj : Set.InjOn h {x | x ∣ m}) :
    A252665 m ≤ A252665 (h m) := by
  have hhm : h m ≠ 0 := hne m hm
  -- product of a multiset of nonzero numbers
  have hprod : ∀ s : Multiset ℕ, (∀ x ∈ s, x ≠ 0) → (s.map h).prod = h s.prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro _
      have h1 := hmul 1 1 one_ne_zero one_ne_zero
      simp only [mul_one] at h1
      have h0 := hne 1 one_ne_zero
      have : h 1 = 1 := by
        have : h 1 * 1 = h 1 * h 1 := by rw [mul_one]; exact h1
        exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h0) this).symm
      simp [this]
    | cons a s ih =>
      intro hs
      simp only [Multiset.map_cons, Multiset.prod_cons]
      rw [ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx)), hmul _ _
        (hs a (Multiset.mem_cons_self a s))]
      intro h0
      exact Multiset.prod_eq_zero_iff.1 h0 |> fun hz => hs 0 (Multiset.mem_cons_of_mem hz) rfl
  unfold A252665
  apply Finset.card_le_card_of_injOn (fun t => ofMs ((toMs t).map h))
  · intro t ht
    rw [Finset.mem_coe, mem_tup] at ht ⊢
    obtain ⟨h1, h2, h3⟩ := ht
    have hc : Multiset.card ((toMs t).map h) = 5 := by simp [card_toMs]
    obtain ⟨e1, e2⟩ := ofMs_spec hc
    have hp : ((toMs t).map h).prod = h m := by
      rw [hprod _ (fun x hx => by have := (h1 x hx).1; omega), h3]
    refine ⟨?_, e2, by rw [e1, hp]⟩
    intro y hy
    rw [e1] at hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    have hx0 : x ≠ 0 := by have := (h1 x hx).1; omega
    have hdvd : h x ∣ h m := hp ▸ Multiset.dvd_prod hy
    exact ⟨Nat.pos_of_ne_zero (hne x hx0), Nat.le_of_dvd (Nat.pos_of_ne_zero hhm) hdvd⟩
  · intro t ht t' ht' heq
    rw [Finset.mem_coe, mem_tup] at ht ht'
    simp only at heq
    have hc : Multiset.card ((toMs t).map h) = 5 := by simp [card_toMs]
    have hc' : Multiset.card ((toMs t').map h) = 5 := by simp [card_toMs]
    have e : (toMs t).map h = (toMs t').map h := by
      rw [← (ofMs_spec hc).1, ← (ofMs_spec hc').1, heq]
    -- elements divide m
    have hd : ∀ u : T5, ((∀ x ∈ toMs u, 1 ≤ x ∧ x ≤ m) ∧ Srt u ∧ (toMs u).prod = m) →
        ∀ x ∈ toMs u, x ∈ {x | x ∣ m} := by
      intro u hu x hx
      exact hu.2.2 ▸ Multiset.dvd_prod hx
    set g := Function.invFunOn h {x | x ∣ m}
    have hg : ∀ u : T5, ((∀ x ∈ toMs u, 1 ≤ x ∧ x ≤ m) ∧ Srt u ∧ (toMs u).prod = m) →
        ((toMs u).map h).map g = toMs u := by
      intro u hu
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id (toMs u)]
      apply Multiset.map_congr rfl
      intro x hx
      exact hinj.leftInvOn_invFunOn (hd u hu x hx)
    have e2 : toMs t = toMs t' := by rw [← hg t ht, ← hg t' ht', e]
    exact toMs_inj ht.2.1 ht'.2.1 e2

end A291834Aux

namespace A291834Aux
open OMA.S_oeis_a291834

/-- The number with exponent vector f (support assumed prime). -/
noncomputable def H (L : (ℕ →₀ ℕ) → (ℕ →₀ ℕ)) (x : ℕ) : ℕ := (L x.factorization).prod (· ^ ·)

lemma H_spec (L : (ℕ →₀ ℕ) → (ℕ →₀ ℕ)) (hadd : ∀ f g, L (f + g) = L f + L g)
    (hpr : ∀ f : ℕ →₀ ℕ, (∀ p ∈ f.support, p.Prime) → ∀ p ∈ (L f).support, p.Prime) :
    (∀ x y, x ≠ 0 → y ≠ 0 → H L (x * y) = H L x * H L y) ∧
    (∀ x, x ≠ 0 → H L x ≠ 0) ∧
    (∀ x, (H L x).factorization = L x.factorization) := by
  have hpr' : ∀ x : ℕ, ∀ p ∈ (L x.factorization).support, p.Prime :=
    fun x => hpr _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
  refine ⟨fun x y hx hy => ?_, fun x _ => ?_, fun x => ?_⟩
  · unfold H
    rw [Nat.factorization_mul hx hy, hadd]
    exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)
  · unfold H Finsupp.prod
    exact Finset.prod_ne_zero_iff.2 (fun p hp => pow_ne_zero _ (hpr' x p hp).ne_zero)
  · exact Nat.prod_pow_factorization_eq_self (hpr' x)

/-- Swap the exponents of p and q. -/
noncomputable def Lsw (p q : ℕ) (f : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  (f.erase p).erase q + Finsupp.single p (f q) + Finsupp.single q (f p)

lemma Lsw_apply {p q : ℕ} (hpq : p ≠ q) (f : ℕ →₀ ℕ) (a : ℕ) :
    Lsw p q f a = if a = p then f q else if a = q then f p else f a := by
  unfold Lsw
  simp only [Finsupp.add_apply, Finsupp.erase_apply, Finsupp.single_apply]
  split_ifs <;> subst_vars <;> omega

/-- Remove the exponent of p and add it, and once more the exponent of 2, to the exponent of 2. -/
noncomputable def Lsh (p : ℕ) (f : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  f.erase p + Finsupp.single 2 (f 2 + f p)

lemma Lsh_apply {p : ℕ} (hp : p ≠ 2) (f : ℕ →₀ ℕ) (a : ℕ) :
    Lsh p f a = if a = 2 then 2 * f 2 + f p else if a = p then 0 else f a := by
  unfold Lsh
  simp only [Finsupp.add_apply, Finsupp.erase_apply, Finsupp.single_apply]
  split_ifs <;> subst_vars <;> omega

lemma fact_ext {f g : ℕ →₀ ℕ} (h : ∀ a, f a = g a) : f = g := Finsupp.ext h

lemma no_record {m m' : ℕ} (hrec : IsRecordPos m) (h1 : 1 ≤ m') (h2 : m' < m)
    (h3 : A252665 m ≤ A252665 m') : False := by
  have := hrec.2 m' h1 h2
  omega

lemma swap_step {m p q : ℕ} (hrec : IsRecordPos m) (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (hlt : m.factorization q < m.factorization p) : False := by
  have hm : m ≠ 0 := by have := hrec.1; omega
  have hpq : p ≠ q := by omega
  have hadd : ∀ f g, Lsw p q (f + g) = Lsw p q f + Lsw p q g := by
    intro f g; apply fact_ext; intro a
    simp only [Finsupp.add_apply, Lsw_apply hpq]
    split_ifs <;> simp
  have hpr : ∀ f : ℕ →₀ ℕ, (∀ r ∈ f.support, r.Prime) → ∀ r ∈ (Lsw p q f).support, r.Prime := by
    intro f hf r hr
    rw [Finsupp.mem_support_iff, Lsw_apply hpq] at hr
    split_ifs at hr with h1 h2
    · exact h1 ▸ hp
    · exact h2 ▸ hq
    · exact hf r (Finsupp.mem_support_iff.2 hr)
  obtain ⟨hmul, hne, hfac⟩ := H_spec (Lsw p q) hadd hpr
  have hinj : Set.InjOn (H (Lsw p q)) {x | x ∣ m} := by
    intro x hx y hy hxy
    have hx0 : x ≠ 0 := fun h => hm (Nat.eq_zero_of_zero_dvd (h ▸ hx))
    have hy0 : y ≠ 0 := fun h => hm (Nat.eq_zero_of_zero_dvd (h ▸ hy))
    have e : Lsw p q x.factorization = Lsw p q y.factorization := by
      rw [← hfac, ← hfac, hxy]
    apply Nat.eq_of_factorization_eq hx0 hy0
    intro a
    by_cases h1 : a = p
    · have := congrArg (fun f => f q) e
      simp only [Lsw_apply hpq, if_neg (Ne.symm hpq), if_true] at this
      rw [h1]; exact this
    · by_cases h2 : a = q
      · have := congrArg (fun f => f p) e
        simp only [Lsw_apply hpq, if_true] at this
        rw [h2]; exact this
      · have := congrArg (fun f => f a) e
        simp only [Lsw_apply hpq, h1, h2, if_false] at this
        exact this
  have hle := transfer hm (H (Lsw p q)) hmul hne hinj
  set m' := H (Lsw p q) m
  have hm' : m' ≠ 0 := hne m hm
  have hp0 := hp.ne_zero
  have hq0 := hq.ne_zero
  have key : m' * p ^ m.factorization p * q ^ m.factorization q =
      m * p ^ m.factorization q * q ^ m.factorization p := by
    apply Nat.eq_of_factorization_eq (by simp [hm', hp0, hq0]) (by simp [hm, hp0, hq0])
    intro a
    rw [Nat.factorization_mul (by simp [hm', hp0]) (by simp [hq0]),
      Nat.factorization_mul (by simp [hm']) (by simp [hp0]),
      Nat.factorization_mul (by simp [hm, hp0]) (by simp [hq0]),
      Nat.factorization_mul (by simp [hm]) (by simp [hp0]),
      Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
      Nat.factorization_pow, hp.factorization, hq.factorization, hfac]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
      Lsw_apply hpq]
    split_ifs <;> subst_vars <;> omega
  set A := m.factorization p
  set B := m.factorization q
  obtain ⟨d, hd⟩ : ∃ d, A = B + d + 1 := ⟨A - B - 1, by omega⟩
  have key2 : m' * p ^ (d + 1) = m * q ^ (d + 1) := by
    rw [hd] at key
    have hpos : 0 < p ^ B * q ^ B := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc m' * p ^ (d + 1) * (p ^ B * q ^ B) = m' * p ^ (B + d + 1) * q ^ B := by ring
      _ = m * p ^ B * q ^ (B + d + 1) := key
      _ = m * q ^ (d + 1) * (p ^ B * q ^ B) := by ring
  have hqp' : q ^ (d + 1) < p ^ (d + 1) := Nat.pow_lt_pow_left hqp (by omega)
  have hlt' : m' < m := by
    by_contra hc
    push Not at hc
    have : m * p ^ (d + 1) ≤ m' * p ^ (d + 1) := Nat.mul_le_mul_right _ hc
    have : m * q ^ (d + 1) < m * p ^ (d + 1) := Nat.mul_lt_mul_of_pos_left hqp' (by omega)
    omega
  exact no_record hrec (Nat.pos_of_ne_zero hm') hlt' hle

lemma shift_step {m p : ℕ} (hrec : IsRecordPos m) (hp : p.Prime) (hp4 : 4 < p)
    (h2 : m.factorization 2 = 1) (h3 : m.factorization p = 1) : False := by
  have hm : m ≠ 0 := by have := hrec.1; omega
  have hp2 : p ≠ 2 := by omega
  have hadd : ∀ f g, Lsh p (f + g) = Lsh p f + Lsh p g := by
    intro f g; apply fact_ext; intro a
    simp only [Finsupp.add_apply, Lsh_apply hp2]
    split_ifs <;> ring
  have hpr : ∀ f : ℕ →₀ ℕ, (∀ r ∈ f.support, r.Prime) → ∀ r ∈ (Lsh p f).support, r.Prime := by
    intro f hf r hr
    rw [Finsupp.mem_support_iff, Lsh_apply hp2] at hr
    split_ifs at hr with h1 h2
    · exact h1 ▸ Nat.prime_two
    · exact absurd rfl hr
    · exact hf r (Finsupp.mem_support_iff.2 hr)
  obtain ⟨hmul, hne, hfac⟩ := H_spec (Lsh p) hadd hpr
  have hinj : Set.InjOn (H (Lsh p)) {x | x ∣ m} := by
    intro x hx y hy hxy
    have hx0 : x ≠ 0 := fun h => hm (Nat.eq_zero_of_zero_dvd (h ▸ hx))
    have hy0 : y ≠ 0 := fun h => hm (Nat.eq_zero_of_zero_dvd (h ▸ hy))
    have hxl := (Nat.factorization_le_iff_dvd hx0 hm).2 hx
    have hyl := (Nat.factorization_le_iff_dvd hy0 hm).2 hy
    have bx2 := hxl 2
    have bxp := hxl p
    have by2 := hyl 2
    have byp := hyl p
    have e : Lsh p x.factorization = Lsh p y.factorization := by
      rw [← hfac, ← hfac, hxy]
    have e2 := congrArg (fun f => f 2) e
    simp only [Lsh_apply hp2, if_true] at e2
    have q1 : x.factorization 2 = y.factorization 2 := by omega
    have q2 : x.factorization p = y.factorization p := by omega
    apply Nat.eq_of_factorization_eq hx0 hy0
    intro a
    by_cases h1 : a = 2
    · rw [h1]; exact q1
    · by_cases h2' : a = p
      · rw [h2']; exact q2
      · have := congrArg (fun f => f a) e
        simp only [Lsh_apply hp2, h1, h2', if_false] at this
        exact this
  have hle := transfer hm (H (Lsh p)) hmul hne hinj
  set m' := H (Lsh p) m
  have hm' : m' ≠ 0 := hne m hm
  have hp0 := hp.ne_zero
  have key : m' * p = 2 ^ 2 * m := by
    apply Nat.eq_of_factorization_eq (by simp [hm', hp0]) (by simp [hm])
    intro a
    rw [Nat.factorization_mul hm' hp0,
      Nat.factorization_mul (by norm_num) hm,
      Nat.factorization_pow, Nat.prime_two.factorization, hp.factorization, hfac]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
      Lsh_apply hp2]
    split_ifs <;> subst_vars <;> omega
  have hlt' : m' < m := by
    by_contra hc
    push Not at hc
    have : m * p ≤ m' * p := Nat.mul_le_mul_right _ hc
    have : 4 * m < m * p := by nlinarith [Nat.pos_of_ne_zero hm]
    omega
  exact no_record hrec (Nat.pos_of_ne_zero hm') hlt' hle

end A291834Aux

namespace A291834Aux
open OMA.S_oeis_a291834

lemma small2 : A252665 2 ≤ A252665 1 := by decide +kernel

lemma small6 : A252665 6 ≤ A252665 4 := by decide +kernel

lemma conj1 {m : ℕ} (hrec : IsRecordPos m) :
    ∀ p q : ℕ, p.Prime → q.Prime → q < p → p ∣ m → q ∣ m := by
  intro p q hp hq hqp hpm
  by_contra hqm
  have hm : m ≠ 0 := by have := hrec.1; omega
  have h0 : m.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqm
  have h1 : 0 < m.factorization p := hp.factorization_pos_of_dvd hm hpm
  exact swap_step hrec hp hq hqp (by omega)

lemma fact6 : (6 : ℕ).factorization = Finsupp.single 2 1 + Finsupp.single 3 1 := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.prime_two.factorization, Nat.prime_three.factorization]

lemma conj2 {m : ℕ} (hrec : IsRecordPos m) (h1 : m ≠ 1) : m.minFac ^ 2 ∣ m := by
  have hm : m ≠ 0 := by have := hrec.1; omega
  have hmp : m.minFac.Prime := Nat.minFac_prime h1
  have h2 : 2 ∣ m := by
    rcases Nat.lt_or_ge 2 m.minFac with h | h
    · exact conj1 hrec _ 2 hmp Nat.prime_two h (Nat.minFac_dvd m)
    · have : m.minFac = 2 := le_antisymm h hmp.two_le
      rw [← this]; exact Nat.minFac_dvd m
  rw [(Nat.minFac_eq_two_iff m).2 h2]
  by_contra h4
  have hf1 : 1 ≤ m.factorization 2 := Nat.prime_two.factorization_pos_of_dvd hm h2
  have hf2 : m.factorization 2 < 2 := by
    by_contra hc
    exact h4 ((Nat.prime_two.pow_dvd_iff_le_factorization hm).2 (by omega))
  have hf : m.factorization 2 = 1 := by omega
  by_cases hA : ∃ p, p.Prime ∧ p ≠ 2 ∧ 2 ≤ m.factorization p
  · obtain ⟨p, hp, hp2, hpf⟩ := hA
    have : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
    exact swap_step hrec hp Nat.prime_two this (by omega)
  push Not at hA
  by_cases hB : ∃ p, p.Prime ∧ 4 < p ∧ p ∣ m
  · obtain ⟨p, hp, hp4, hpm⟩ := hB
    have a1 : 0 < m.factorization p := hp.factorization_pos_of_dvd hm hpm
    have a2 := hA p hp (by omega)
    exact shift_step hrec hp hp4 hf (by omega)
  push Not at hB
  have h6 : m ∣ 6 := by
    rw [← Nat.factorization_le_iff_dvd hm (by norm_num), fact6]
    intro a
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    by_cases ha : a.Prime
    · by_cases ha2 : a = 2
      · subst ha2; simp [hf]
      · by_cases ha3 : a = 3
        · subst ha3; have := hA 3 Nat.prime_three (by norm_num); simp; omega
        · have ha4 : 4 < a := by
            have := ha.two_le
            rcases (show a = 2 ∨ a = 3 ∨ a = 4 ∨ 4 < a by omega) with h | h | h | h
            · exact absurd h ha2
            · exact absurd h ha3
            · subst h; exact absurd ha (by norm_num)
            · exact h
          have : m.factorization a = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (hB a ha ha4)
          rw [this]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime m ha]; exact Nat.zero_le _
  have hle : m ≤ 6 := Nat.le_of_dvd (by norm_num) h6
  have hm26 : m = 2 ∨ m = 6 := by
    interval_cases m
    · exact absurd rfl hm
    · exact absurd rfl h1
    · exact Or.inl rfl
    · exact absurd h2 (by decide)
    · exact absurd h6 (by decide)
    · exact absurd h2 (by decide)
    · exact Or.inr rfl
  rcases hm26 with rfl | rfl
  · exact absurd (hrec.2 1 le_rfl (by norm_num)) (not_lt.2 small2)
  · exact absurd (hrec.2 4 (by norm_num) (by norm_num)) (not_lt.2 small6)

end A291834Aux

open OMA.S_oeis_a291834 in
theorem OMA.solution : type_of% @OMA.S_oeis_a291834.main := by
  intro m hrec
  exact ⟨A291834Aux.conj1 hrec, A291834Aux.conj2 hrec⟩

-- The statement statements/oeis-a291834.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
