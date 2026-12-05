import OMAStatements.S_oeis_a133411
-- Problem: oeis-a133411
-- Credit: @drdedge

/-!
At index 20, A133411 has 7680 divisors. The divisor counts of A019505
increase strictly and pass from 6912 to 8064 at indices 47 and 48.
The finite computations below certify the minima in both OEIS recurrences.
-/
namespace A133411
open OMA.S_oeis_a133411
abbrev tau (n : ℕ) := n.divisors.card

-- Moving the prime factors onto the first consecutive primes preserves the
-- divisor count and can only decrease the represented integer.
def ps : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37]
def weight (ps es : List ℕ) : ℕ := ((ps.zip es).map fun pe => pe.1 ^ pe.2).prod
def count (es : List ℕ) : ℕ := (es.map (· + 1)).prod

private def noGap (lo : ℕ) : List ℕ → Prop
  | [] => True
  | p :: t => (∀ q : Fin p, lo ≤ q.val → ¬ q.val.Prime) ∧ noGap (p+1) t

private lemma canon_bounds (cs xs : List ℕ) (lo : ℕ) (f : ℕ → ℕ)
    (hg : noGap lo cs) (ho : xs.Pairwise (· < ·))
    (hx : ∀ x ∈ xs, lo ≤ x ∧ x.Prime ∧ 0 < f x) :
    weight cs (xs.map f) ≤ (xs.map fun x => x ^ f x).prod ∧
    (cs.length ≤ xs.length → cs.prod ≤ (xs.map fun x => x ^ f x).prod) := by
  induction cs generalizing xs lo with
  | nil =>
    have hpos : 0 < (xs.map fun x => x ^ f x).prod := by
      apply List.prod_pos
      intro z hz
      obtain ⟨x, hmem, rfl⟩ := List.mem_map.mp hz
      exact pow_pos (hx x hmem).2.1.pos _
    simp only [weight, List.zip_nil_left, List.map_nil, List.prod_nil, List.length_nil, Nat.zero_le, true_implies, and_self]
    exact hpos
  | cons p cs ih =>
    cases xs with
    | nil => simp [weight]
    | cons x xs =>
      obtain ⟨hgap, htail⟩ := hg
      obtain ⟨hl, hp, hf⟩ := hx x List.mem_cons_self
      have hpx : p ≤ x := by
        by_contra! hl'
        exact hgap ⟨x, hl'⟩ hl hp
      obtain ⟨hlt, hsorted⟩ := List.pairwise_cons.mp ho
      obtain ⟨hweight,hprod⟩ := ih xs (p+1) htail hsorted (by
        intro y hy
        obtain ⟨_,hpy,hfy⟩ := hx y (List.mem_cons_of_mem _ hy)
        exact ⟨by have := hlt y hy; omega, hpy,hfy⟩)
      constructor
      · exact Nat.mul_le_mul (Nat.pow_le_pow_left hpx _) hweight
      · intro hlen
        have he : p ≤ x ^ f x := hpx.trans (Nat.le_self_pow hf.ne' x)
        exact Nat.mul_le_mul he (hprod (Nat.le_of_succ_le_succ hlen))

lemma compress {n : ℕ} (hn : 0 < n) (hu : n ≤ 2300000000000) :
    ∃ es : List ℕ, es.length ≤ ps.length ∧ (∀ e ∈ es, 0 < e) ∧
      weight ps es ≤ n ∧ count es = tau n := by
  let xs := n.primeFactors.sort
  let f := fun p => n.factorization p
  have hmem {x : ℕ} (hx : x ∈ xs) : x ∈ n.primeFactors := (Finset.mem_sort _).mp hx
  have hfac (x : ℕ) (hx : x ∈ xs) : 0 < f x :=
    (Nat.prime_of_mem_primeFactors (hmem hx)).factorization_pos_of_dvd hn.ne'
      (Nat.dvd_of_mem_primeFactors (hmem hx))
  have hprod (g : ℕ → ℕ) : (xs.map g).prod = n.primeFactors.prod g :=
    ((n.primeFactors.sort_perm_toList (· ≤ ·)).map g).prod_eq.trans
      (Finset.prod_map_toList _ _)
  have heq : (xs.map fun x => x ^ f x).prod = n :=
    (hprod _).trans (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hg : noGap 0 ps := by
    unfold ps
    simp only [noGap]
    decide +kernel
  obtain ⟨hweight,hlen⟩ := canon_bounds ps xs 0 f hg n.primeFactors.sortedLT_sort.pairwise
    (fun x hx => ⟨Nat.zero_le _,Nat.prime_of_mem_primeFactors (hmem hx), hfac x hx⟩)
  rw [heq] at hweight hlen
  refine ⟨xs.map f, ?_, ?_, hweight, ?_⟩
  · rw [List.length_map]
    by_contra! h
    have := hlen h.le
    have hlarge : 2300000000000 < ps.prod := by decide +kernel
    omega
  · intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact hfac _ hp
  · simpa only [count, List.map_map, tau, Nat.card_divisors hn.ne', Function.comp_def]
      using hprod (fun x => f x + 1)

private lemma pow_le_weight (p : ℕ) (qs es : List ℕ)
    (hl : es.length ≤ qs.length) (hq : ∀ q ∈ qs, p ≤ q) :
    p ^ es.sum ≤ weight qs es := by
  induction es generalizing qs with
  | nil => cases qs <;> simp [weight]
  | cons e es ih =>
    cases qs with
    | nil => simp at hl
    | cons q qs =>
      change p ^ (e + es.sum) ≤ q ^ e * weight qs es
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (hq q List.mem_cons_self) _)
        (ih qs (Nat.le_of_succ_le_succ hl) fun r hr => hq r (List.mem_cons_of_mem _ hr))

-- For each of the first twelve primes, fix the exponent that maximizes
-- (e+1)^5/p^e on the range of exponents under consideration.
private def peak (p : ℕ) : ℕ :=
  if p = 2 then 6 else if p = 3 then 4 else if p ≤ 7 then 2 else if p ≤ 31 then 1 else 0
private def num5 (qs : List ℕ) := (qs.map fun p => (peak p + 1)^5).prod
private def den5 (qs : List ℕ) := (qs.map fun p => p ^ peak p).prod

private lemma peak_bound {p e : ℕ} (hp : p ∈ ps) (he : e ≤ 41) :
    (e + 1)^5 * p ^ peak p ≤ p^e * (peak p + 1)^5 := by
  have h : ∀ p ∈ ps, ∀ e ∈ List.range 42,
      (e + 1)^5 * p ^ peak p ≤ p^e * (peak p + 1)^5 := by decide +kernel
  exact h p hp e (List.mem_range.mpr (by omega))

private lemma fifth_bound (qs es : List ℕ) (hs : qs ⊆ ps)
    (hl : es.length ≤ qs.length) (he : es.sum ≤ 41) :
    count es ^ 5 * den5 qs ≤ weight qs es * num5 qs := by
  induction qs generalizing es with
  | nil =>
    have : es = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    subst es
    simp [count, weight, num5, den5]
  | cons p qs ih =>
    have hp := hs List.mem_cons_self
    have hq : qs ⊆ ps := fun _ h => hs (List.mem_cons_of_mem _ h)
    cases es with
    | nil =>
      have h := Nat.mul_le_mul (peak_bound (e:=0) hp (by decide)) (ih [] hq (by simp) (by simp))
      simpa [count, weight, num5, den5] using h
    | cons e es =>
      change e + es.sum ≤ 41 at he
      have h := Nat.mul_le_mul (peak_bound (e:=e) hp (by omega))
        (ih es hq (Nat.le_of_succ_le_succ hl) (by omega))
      change ((e+1) * count es)^5 * (p ^ peak p * den5 qs) ≤
        (p^e * weight qs es) * ((peak p + 1)^5 * num5 qs)
      simpa only [Nat.mul_pow, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h

-- The residual budget b bounds the product of the remaining prime powers.
-- The fifth-power bound can rule out a whole branch. Otherwise enumerate
-- each feasible positive exponent of p.
private def boundCheck : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, c, d => decide (c < d)
  | p :: qs, b, c, d =>
    let k := Nat.log p b
    decide (c^5 * b * num5 (p::qs) < d^5 * den5 (p::qs)) ||
      (decide (c < d) && (List.range k).all fun i =>
        boundCheck qs (b / p ^ (i+1)) (c * (i+2)) d)

private lemma boundCheck_sound (qs es : List ℕ) (b c d : ℕ)
    (hs : qs.Pairwise (· ≤ ·)) (hp : ∀ p ∈ qs, 1 < p)
    (hl : es.length ≤ qs.length) (he : ∀ e ∈ es, 0 < e)
    (hsub : qs ⊆ ps) (hcap : es.sum ≤ 41)
    (hw : weight qs es ≤ b) (hh : boundCheck qs b c d = true) :
    c * count es < d := by
  induction qs generalizing es b c with
  | nil =>
    have hnil : es = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    subst es
    simpa [boundCheck, count] using hh
  | cons p qs ih =>
    have hp' := hp p List.mem_cons_self
    have hmin : ∀ q ∈ (p :: qs), p ≤ q := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · rfl
      · exact (List.pairwise_cons.mp hs).1 q hq
    have hpw := (pow_le_weight p (p :: qs) es hl hmin).trans hw
    have hb : b ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < p)) hpw)
    have hsum := (Nat.le_log_iff_pow_le hp' hb).2 hpw
    simp only [boundCheck, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
      List.all_eq_true] at hh
    rcases hh with h | ⟨hc,h⟩
    · by_contra! hge
      apply Nat.not_le_of_gt h
      calc
        d^5 * den5 (p::qs) ≤ (c * count es)^5 * den5 (p::qs) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hge _)
        _ = c^5 * (count es^5 * den5 (p::qs)) := by rw [Nat.mul_pow, Nat.mul_assoc]
        _ ≤ c^5 * (weight (p::qs) es * num5 (p::qs)) :=
          Nat.mul_le_mul_left _ (fifth_bound _ _ hsub hl hcap)
        _ ≤ c^5 * b * num5 (p::qs) := by
          rw [Nat.mul_assoc]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hw)
    · cases es with
      | nil => simpa [count] using hc
      | cons e es =>
        have hepos := he e List.mem_cons_self
        obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hepos)
        have hi : i < Nat.log p b := by
          change i + 1 + es.sum ≤ Nat.log p b at hsum
          omega
        have hchk := h i (List.mem_range.mpr hi)
        change p ^ (i+1) * weight qs es ≤ b at hw
        have hw' : weight qs es ≤ b / p ^ (i+1) :=
          (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).2 (by simpa [Nat.mul_comm] using hw)
        have hrec := ih es _ _ (List.pairwise_cons.mp hs).2
          (fun q hq => hp q (List.mem_cons_of_mem _ hq))
          (Nat.le_of_succ_le_succ hl) (fun t ht => he t (List.mem_cons_of_mem _ ht))
          (fun _ ht => hsub (List.mem_cons_of_mem _ ht))
          ((Nat.le_add_left es.sum (i+1)).trans hcap) hw' hchk
        simpa [count, Nat.mul_assoc] using hrec

private lemma boundCheck_result {N D : ℕ} (hcap : N ≤ 2300000000001)
    (hc : boundCheck ps (N-1) 1 D = true) :
    ∀ m : ℕ, 0 < m → m < N → tau m < D := by
  intro m hm hn
  obtain ⟨es,hl,he,hw,hd⟩ := compress hm (by omega)
  have hps : ps.Pairwise (· ≤ ·) := by decide
  have hmin : ∀ p ∈ ps, 1 < p := by decide
  have hpow := (pow_le_weight 2 ps es hl fun p hp => hmin p hp).trans hw
  have hsum : es.sum ≤ 41 := by
    by_contra! hlt
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) hlt
    have h₂ : 2300000000000 < 2^42 := by decide
    omega
  have := boundCheck_sound ps es (N-1) 1 D hps hmin hl he (fun _ h => h) hsum
    (hw.trans (by omega)) hc
  simpa [hd] using this

private lemma record_2 : ∀ m : ℕ, 0 < m → m < 2 → tau m < 2 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_4 : ∀ m : ℕ, 0 < m → m < 4 → tau m < 3 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_6 : ∀ m : ℕ, 0 < m → m < 6 → tau m < 4 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_12 : ∀ m : ℕ, 0 < m → m < 12 → tau m < 6 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_24 : ∀ m : ℕ, 0 < m → m < 24 → tau m < 8 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_48 : ∀ m : ℕ, 0 < m → m < 48 → tau m < 10 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_60 : ∀ m : ℕ, 0 < m → m < 60 → tau m < 12 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_120 : ∀ m : ℕ, 0 < m → m < 120 → tau m < 16 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_240 : ∀ m : ℕ, 0 < m → m < 240 → tau m < 20 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_360 : ∀ m : ℕ, 0 < m → m < 360 → tau m < 24 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_720 : ∀ m : ℕ, 0 < m → m < 720 → tau m < 30 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_1260 : ∀ m : ℕ, 0 < m → m < 1260 → tau m < 36 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_2520 : ∀ m : ℕ, 0 < m → m < 2520 → tau m < 48 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_5040 : ∀ m : ℕ, 0 < m → m < 5040 → tau m < 60 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_10080 : ∀ m : ℕ, 0 < m → m < 10080 → tau m < 72 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_20160 : ∀ m : ℕ, 0 < m → m < 20160 → tau m < 84 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_27720 : ∀ m : ℕ, 0 < m → m < 27720 → tau m < 96 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_55440 : ∀ m : ℕ, 0 < m → m < 55440 → tau m < 120 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_110880 : ∀ m : ℕ, 0 < m → m < 110880 → tau m < 144 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_221760 : ∀ m : ℕ, 0 < m → m < 221760 → tau m < 168 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_332640 : ∀ m : ℕ, 0 < m → m < 332640 → tau m < 192 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_665280 : ∀ m : ℕ, 0 < m → m < 665280 → tau m < 224 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_1081080 : ∀ m : ℕ, 0 < m → m < 1081080 → tau m < 256 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_2162160 : ∀ m : ℕ, 0 < m → m < 2162160 → tau m < 320 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_4324320 : ∀ m : ℕ, 0 < m → m < 4324320 → tau m < 384 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_8648640 : ∀ m : ℕ, 0 < m → m < 8648640 → tau m < 448 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_17297280 : ∀ m : ℕ, 0 < m → m < 17297280 → tau m < 512 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_21621600 : ∀ m : ℕ, 0 < m → m < 21621600 → tau m < 576 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_43243200 : ∀ m : ℕ, 0 < m → m < 43243200 → tau m < 672 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_73513440 : ∀ m : ℕ, 0 < m → m < 73513440 → tau m < 768 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_147026880 : ∀ m : ℕ, 0 < m → m < 147026880 → tau m < 896 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_294053760 : ∀ m : ℕ, 0 < m → m < 294053760 → tau m < 1024 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_367567200 : ∀ m : ℕ, 0 < m → m < 367567200 → tau m < 1152 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_735134400 : ∀ m : ℕ, 0 < m → m < 735134400 → tau m < 1344 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_1396755360 : ∀ m : ℕ, 0 < m → m < 1396755360 → tau m < 1536 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_2793510720 : ∀ m : ℕ, 0 < m → m < 2793510720 → tau m < 1792 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_5587021440 : ∀ m : ℕ, 0 < m → m < 5587021440 → tau m < 2048 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_6983776800 : ∀ m : ℕ, 0 < m → m < 6983776800 → tau m < 2304 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_13967553600 : ∀ m : ℕ, 0 < m → m < 13967553600 → tau m < 2688 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_27935107200 : ∀ m : ℕ, 0 < m → m < 27935107200 → tau m < 3072 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_48886437600 : ∀ m : ℕ, 0 < m → m < 48886437600 → tau m < 3456 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_97772875200 : ∀ m : ℕ, 0 < m → m < 97772875200 → tau m < 4032 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_160626866400 : ∀ m : ℕ, 0 < m → m < 160626866400 → tau m < 4608 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_321253732800 : ∀ m : ℕ, 0 < m → m < 321253732800 → tau m < 5376 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_642507465600 : ∀ m : ℕ, 0 < m → m < 642507465600 → tau m < 6144 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_1124388064800 : ∀ m : ℕ, 0 < m → m < 1124388064800 → tau m < 6912 :=
  boundCheck_result (by decide) (by decide +kernel)

private lemma record_1927522396800 : ∀ m : ℕ, 0 < m → m < 1927522396800 → tau m < 7680 :=
  boundCheck_result (by decide) (by decide +kernel)

private noncomputable def facCount (n : ℕ) : ℕ :=
  n.primeFactors.prod (fun p => n.factorization p + 1)

private theorem count_eq_facCount {n : ℕ} (hn : 0 < n) : tau n = facCount n :=
  Nat.card_divisors (Nat.ne_of_gt hn)

private theorem aStep {n p r q d : ℕ}
    (w : Fin r → ℕ) (hp : a (n + 1) = p) (hpos : 0 < p)
    (hpr : p < q) (heq : q = p * r) (hq : facCount q = d)
    (hrec : ∀ m : ℕ, 0 < m → m < q → tau m < d)
    (hskip : ∀ k : Fin r, 1 < k.val → 0 < w k ∧ w k < p * k.val ∧
      facCount (p * k.val) ≤ facCount (w k)) :
    a (n + 2) = q := by
  rw [a, hp]
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨⟨by omega, ?_⟩, ⟨r, heq⟩, hpr⟩
    intro j hj hjq
    have hd := count_eq_facCount (n := q) (by omega)
    exact (hrec j hj hjq).trans_eq (hd.trans hq).symm
  · intro m hm
    obtain ⟨hc, ⟨k, rfl⟩, hgt⟩ := hm
    by_contra! h
    have hk : k < r := Nat.lt_of_mul_lt_mul_left (heq ▸ h)
    have hk1 : 1 < k := by
      by_contra! hf
      have := Nat.mul_le_mul_left p hf
      simp only [Nat.mul_one] at this
      omega
    obtain ⟨hz, hzlt, hcount⟩ := hskip ⟨k, hk⟩ hk1
    have hh := hc.2 _ hz hzlt
    change tau _ < tau _ at hh
    rw [count_eq_facCount hz, count_eq_facCount (by omega : 0 < p * k)] at hh
    exact (Nat.not_lt_of_ge hcount) hh

lemma first_seq : tau (a 20) = 7680 := by
  have h1 : a 1 = 1 := rfl
  have h2 : a 2 = 2 :=
    aStep (n := 0) (p := 1) (r := 2) (d := 2)
      (fun k => ([0, 0] : List ℕ)[k.val]?.getD 0)
      h1 (by decide) (by decide) (by decide) (by decide +kernel)
      record_2 (by decide +kernel)
  have h3 : a 3 = 4 :=
    aStep (n := 1) (p := 2) (r := 2) (d := 3)
      (fun k => ([0, 0] : List ℕ)[k.val]?.getD 0)
      h2 (by decide) (by decide) (by decide) (by decide +kernel)
      record_4 (by decide +kernel)
  have h4 : a 4 = 12 :=
    aStep (n := 2) (p := 4) (r := 3) (d := 6)
      (fun k => ([0, 0, 6] : List ℕ)[k.val]?.getD 0)
      h3 (by decide) (by decide) (by decide) (by decide +kernel)
      record_12 (by decide +kernel)
  have h5 : a 5 = 24 :=
    aStep (n := 3) (p := 12) (r := 2) (d := 8)
      (fun k => ([0, 0] : List ℕ)[k.val]?.getD 0)
      h4 (by decide) (by decide) (by decide) (by decide +kernel)
      record_24 (by decide +kernel)
  have h6 : a 6 = 48 :=
    aStep (n := 4) (p := 24) (r := 2) (d := 10)
      (fun k => ([0, 0] : List ℕ)[k.val]?.getD 0)
      h5 (by decide) (by decide) (by decide) (by decide +kernel)
      record_48 (by decide +kernel)
  have h7 : a 7 = 240 :=
    aStep (n := 5) (p := 48) (r := 5) (d := 20)
      (fun k => ([0, 0, 60, 120, 120] : List ℕ)[k.val]?.getD 0)
      h6 (by decide) (by decide) (by decide) (by decide +kernel)
      record_240 (by decide +kernel)
  have h8 : a 8 = 720 :=
    aStep (n := 6) (p := 240) (r := 3) (d := 30)
      (fun k => ([0, 0, 360] : List ℕ)[k.val]?.getD 0)
      h7 (by decide) (by decide) (by decide) (by decide +kernel)
      record_720 (by decide +kernel)
  have h9 : a 9 = 5040 :=
    aStep (n := 7) (p := 720) (r := 7) (d := 60)
      (fun k => ([0, 0, 1260, 1680, 2520, 2520, 2520] : List ℕ)[k.val]?.getD 0)
      h8 (by decide) (by decide) (by decide) (by decide +kernel)
      record_5040 (by decide +kernel)
  have h10 : a 10 = 10080 :=
    aStep (n := 8) (p := 5040) (r := 2) (d := 72)
      (fun k => ([0, 0] : List ℕ)[k.val]?.getD 0)
      h9 (by decide) (by decide) (by decide) (by decide +kernel)
      record_10080 (by decide +kernel)
  have h11 : a 11 = 20160 :=
    aStep (n := 9) (p := 10080) (r := 2) (d := 84)
      (fun k => ([0, 0] : List ℕ)[k.val]?.getD 0)
      h10 (by decide) (by decide) (by decide) (by decide +kernel)
      record_20160 (by decide +kernel)
  have h12 : a 12 = 221760 :=
    aStep (n := 10) (p := 20160) (r := 11) (d := 168)
      (fun k => ([0, 0, 27720, 55440, 50400, 83160, 83160, 83160, 55440, 110880, 110880] : List ℕ)[k.val]?.getD 0)
      h11 (by decide) (by decide) (by decide) (by decide +kernel)
      record_221760 (by decide +kernel)
  have h13 : a 13 = 665280 :=
    aStep (n := 11) (p := 221760) (r := 3) (d := 224)
      (fun k => ([0, 0, 332640] : List ℕ)[k.val]?.getD 0)
      h12 (by decide) (by decide) (by decide) (by decide +kernel)
      record_665280 (by decide +kernel)
  have h14 : a 14 = 8648640 :=
    aStep (n := 12) (p := 665280) (r := 13) (d := 448)
      (fun k => ([0, 0, 1081080, 1441440, 1441440, 2882880, 2162160, 2882880, 2162160, 2882880, 4324320, 2882880, 3603600] : List ℕ)[k.val]?.getD 0)
      h13 (by decide) (by decide) (by decide) (by decide +kernel)
      record_8648640 (by decide +kernel)
  have h15 : a 15 = 17297280 :=
    aStep (n := 13) (p := 8648640) (r := 2) (d := 512)
      (fun k => ([0, 0] : List ℕ)[k.val]?.getD 0)
      h14 (by decide) (by decide) (by decide) (by decide +kernel)
      record_17297280 (by decide +kernel)
  have h16 : a 16 = 294053760 :=
    aStep (n := 14) (p := 17297280) (r := 17) (d := 1024)
      (fun k => ([0, 0, 21621600, 36756720, 36756720, 73513440, 61261200, 73513440, 61261200, 73513440, 122522400, 73513440, 110270160, 73513440, 122522400, 183783600, 73513440] : List ℕ)[k.val]?.getD 0)
      h15 (by decide) (by decide) (by decide) (by decide +kernel)
      record_294053760 (by decide +kernel)
  have h17 : a 17 = 5587021440 :=
    aStep (n := 15) (p := 294053760) (r := 19) (d := 2048)
      (fun k => ([0, 0, 367567200, 698377680, 698377680, 1396755360, 1102701600, 1396755360, 1102701600, 1396755360, 2327925600, 1396755360, 2095133040, 1396755360, 2327925600, 3491888400, 1396755360, 1396755360, 2327925600] : List ℕ)[k.val]?.getD 0)
      h16 (by decide) (by decide) (by decide) (by decide +kernel)
      record_5587021440 (by decide +kernel)
  have h18 : a 18 = 27935107200 :=
    aStep (n := 16) (p := 5587021440) (r := 5) (d := 3072)
      (fun k => ([0, 0, 6983776800, 13967553600, 13967553600] : List ℕ)[k.val]?.getD 0)
      h17 (by decide) (by decide) (by decide) (by decide +kernel)
      record_27935107200 (by decide +kernel)
  have h19 : a 19 = 642507465600 :=
    aStep (n := 17) (p := 27935107200) (r := 23) (d := 6144)
      (fun k => ([0, 0, 48886437600, 80313433200, 80313433200, 128501493120, 146659312800, 160626866400, 146659312800, 160626866400, 160626866400, 160626866400, 240940299600, 160626866400, 321253732800, 321253732800, 160626866400, 160626866400, 321253732800, 160626866400, 321253732800, 481880599200, 321253732800] : List ℕ)[k.val]?.getD 0)
      h18 (by decide) (by decide) (by decide) (by decide +kernel)
      record_642507465600 (by decide +kernel)
  have h20 : a 20 = 1927522396800 :=
    aStep (n := 18) (p := 642507465600) (r := 3) (d := 7680)
      (fun k => ([0, 0, 1124388064800] : List ℕ)[k.val]?.getD 0)
      h19 (by decide) (by decide) (by decide) (by decide +kernel)
      record_1927522396800 (by decide +kernel)
  rw [h20, count_eq_facCount (by decide)]
  decide +kernel

private theorem next_b_value {i x y d : ℕ} (prev : b (i + 1) = x)
    (hy : 0 < y) (hycount : tau y = d) (htwice : tau (2 * x) = d)
    (hsmall : ∀ m : ℕ, 0 < m → m < y → tau m < d) : b (i + 2) = y := by
  rw [b, prev]
  apply IsLeast.csInf_eq
  refine ⟨⟨hy, hycount.trans htwice.symm⟩, ?_⟩
  intro m hm
  refine le_of_not_gt fun h => ?_
  exact (hsmall m hm.1 h).ne (hm.2.trans htwice)

private theorem next_b_count {i x d : ℕ} (prev : b (i + 1) = x) (hx : 0 < x)
    (htwice : tau (2 * x) = d) : tau (b (i + 2)) = d := by
  rw [b, prev]
  let S : Set ℕ := {m : ℕ | 0 < m ∧ tau m = tau (2 * x)}
  have hmem : 2 * x ∈ S := ⟨by omega, rfl⟩
  exact ((isLeast_csInf (Set.nonempty_of_mem hmem)).1.2).trans htwice

lemma second_seq : tau (b 47) = 6912 ∧ tau (b 48) = 8064 := by
  have b1 : b 1 = 1 := rfl
  have b2 : b 2 = 2 :=
    next_b_value (i := 0) (d := 2) b1 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_2
  have b3 : b 3 = 4 :=
    next_b_value (i := 1) (d := 3) b2 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_4
  have b4 : b 4 = 6 :=
    next_b_value (i := 2) (d := 4) b3 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_6
  have b5 : b 5 = 12 :=
    next_b_value (i := 3) (d := 6) b4 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_12
  have b6 : b 6 = 24 :=
    next_b_value (i := 4) (d := 8) b5 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_24
  have b7 : b 7 = 48 :=
    next_b_value (i := 5) (d := 10) b6 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_48
  have b8 : b 8 = 60 :=
    next_b_value (i := 6) (d := 12) b7 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_60
  have b9 : b 9 = 120 :=
    next_b_value (i := 7) (d := 16) b8 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_120
  have b10 : b 10 = 240 :=
    next_b_value (i := 8) (d := 20) b9 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_240
  have b11 : b 11 = 360 :=
    next_b_value (i := 9) (d := 24) b10 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_360
  have b12 : b 12 = 720 :=
    next_b_value (i := 10) (d := 30) b11 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_720
  have b13 : b 13 = 1260 :=
    next_b_value (i := 11) (d := 36) b12 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_1260
  have b14 : b 14 = 2520 :=
    next_b_value (i := 12) (d := 48) b13 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_2520
  have b15 : b 15 = 5040 :=
    next_b_value (i := 13) (d := 60) b14 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_5040
  have b16 : b 16 = 10080 :=
    next_b_value (i := 14) (d := 72) b15 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_10080
  have b17 : b 17 = 20160 :=
    next_b_value (i := 15) (d := 84) b16 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_20160
  have b18 : b 18 = 27720 :=
    next_b_value (i := 16) (d := 96) b17 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_27720
  have b19 : b 19 = 55440 :=
    next_b_value (i := 17) (d := 120) b18 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_55440
  have b20 : b 20 = 110880 :=
    next_b_value (i := 18) (d := 144) b19 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_110880
  have b21 : b 21 = 221760 :=
    next_b_value (i := 19) (d := 168) b20 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_221760
  have b22 : b 22 = 332640 :=
    next_b_value (i := 20) (d := 192) b21 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_332640
  have b23 : b 23 = 665280 :=
    next_b_value (i := 21) (d := 224) b22 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_665280
  have b24 : b 24 = 1081080 :=
    next_b_value (i := 22) (d := 256) b23 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_1081080
  have b25 : b 25 = 2162160 :=
    next_b_value (i := 23) (d := 320) b24 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_2162160
  have b26 : b 26 = 4324320 :=
    next_b_value (i := 24) (d := 384) b25 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_4324320
  have b27 : b 27 = 8648640 :=
    next_b_value (i := 25) (d := 448) b26 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_8648640
  have b28 : b 28 = 17297280 :=
    next_b_value (i := 26) (d := 512) b27 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_17297280
  have b29 : b 29 = 21621600 :=
    next_b_value (i := 27) (d := 576) b28 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_21621600
  have b30 : b 30 = 43243200 :=
    next_b_value (i := 28) (d := 672) b29 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_43243200
  have b31 : b 31 = 73513440 :=
    next_b_value (i := 29) (d := 768) b30 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_73513440
  have b32 : b 32 = 147026880 :=
    next_b_value (i := 30) (d := 896) b31 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_147026880
  have b33 : b 33 = 294053760 :=
    next_b_value (i := 31) (d := 1024) b32 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_294053760
  have b34 : b 34 = 367567200 :=
    next_b_value (i := 32) (d := 1152) b33 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_367567200
  have b35 : b 35 = 735134400 :=
    next_b_value (i := 33) (d := 1344) b34 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_735134400
  have b36 : b 36 = 1396755360 :=
    next_b_value (i := 34) (d := 1536) b35 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_1396755360
  have b37 : b 37 = 2793510720 :=
    next_b_value (i := 35) (d := 1792) b36 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_2793510720
  have b38 : b 38 = 5587021440 :=
    next_b_value (i := 36) (d := 2048) b37 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_5587021440
  have b39 : b 39 = 6983776800 :=
    next_b_value (i := 37) (d := 2304) b38 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_6983776800
  have b40 : b 40 = 13967553600 :=
    next_b_value (i := 38) (d := 2688) b39 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_13967553600
  have b41 : b 41 = 27935107200 :=
    next_b_value (i := 39) (d := 3072) b40 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_27935107200
  have b42 : b 42 = 48886437600 :=
    next_b_value (i := 40) (d := 3456) b41 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_48886437600
  have b43 : b 43 = 97772875200 :=
    next_b_value (i := 41) (d := 4032) b42 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_97772875200
  have b44 : b 44 = 160626866400 :=
    next_b_value (i := 42) (d := 4608) b43 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_160626866400
  have b45 : b 45 = 321253732800 :=
    next_b_value (i := 43) (d := 5376) b44 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_321253732800
  have b46 : b 46 = 642507465600 :=
    next_b_value (i := 44) (d := 6144) b45 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_642507465600
  have b47 : b 47 = 1124388064800 :=
    next_b_value (i := 45) (d := 6912) b46 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel) record_1124388064800
  exact ⟨by rw [b47, tau, Nat.card_divisors (by decide)]; decide +kernel,
    next_b_count (i := 46) b47 (by decide) (by rw [tau, Nat.card_divisors (by decide)]; decide +kernel)⟩

private lemma b_step {i : ℕ} (h : 0 < b (i+1)) :
    0 < b (i+2) ∧ tau (b (i+2)) = tau (2 * b (i+1)) := by
  have hmem : (2 * b (i+1)) ∈ {m : ℕ | 0 < m ∧ tau m = tau (2 * b (i+1))} :=
    ⟨by omega, rfl⟩
  exact Nat.sInf_mem ⟨_, hmem⟩

private lemma b_positive (i : ℕ) : 0 < b (i+1) := by
  induction i with
  | zero => decide
  | succ i ih => exact (b_step ih).1

private lemma tau_double {n : ℕ} (hn : 0 < n) : tau n < tau (2*n) := by
  have hp : 2*n ≠ 0 := by omega
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Nat.divisors_subset_of_dvd hp (dvd_mul_left n 2), ?_⟩
  intro he
  have hm : 2*n ∈ n.divisors := he ▸ Nat.mem_divisors.mpr ⟨dvd_refl _, hp⟩
  have := Nat.le_of_dvd hn (Nat.mem_divisors.mp hm).1
  omega

lemma counts_increase : StrictMonoOn (fun i => tau (b i)) (Set.Ici 1) := by
  have h : StrictMono (fun i : ℕ => tau (b (i+1))) := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [(b_step (b_positive i)).2]
    exact tau_double (b_positive i)
  intro i hi j hj hij
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by exact Nat.ne_of_gt hi)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by exact Nat.ne_of_gt hj)
  exact h (Nat.lt_of_succ_lt_succ hij)


end A133411
open A133411 OMA.S_oeis_a133411 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a133411.main) := by
  intro h
  obtain ⟨m, hm, he⟩ := h 20 (by decide)
  have hh : tau (b m) = 7680 := by rw [he, first_seq]
  obtain ⟨h₁,h₂⟩ := second_seq
  by_cases hl : m ≤ 47
  · have := counts_increase.monotoneOn hm (show 1 ≤ 47 by decide) hl
    change tau (b m) ≤ tau (b 47) at this
    omega
  · have := counts_increase.monotoneOn (show 1 ≤ 48 by decide) hm (show 48 ≤ m by omega)
    change tau (b 48) ≤ tau (b m) at this
    omega
