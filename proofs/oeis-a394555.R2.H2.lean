import OMAReductions.R_oeis_a394555_R2

/-!
# Two-prime obstructions for OEIS A394555

Dividing the same-radical prefix by `p*q` separates the two-prime sum into
geometric rows. The first obstruction applies to prime repunits. The second
bounds the exponents of widely separated primes. Together with a finite
kernel certificate, the latter excludes every cube of the form `(4*q^3)^3`
for an odd prime `q`.
-/

namespace A394555

open Finset OMA.S_oeis_a394555

def smoothPrefix (p q x : ℕ) : Finset ℕ :=
  (Icc 1 x).filter fun n => n.primeFactors ⊆ {p, q}

def repunit (p t : ℕ) : ℕ := ∑ i ∈ range t, p ^ i

private theorem pure_power {p q n : ℕ} (hn : n ≠ 0)
    (hs : n.primeFactors ⊆ {p, q}) (hq : ¬ q ∣ n) :
    ∃ e : ℕ, n = p ^ e := by
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn ?_⟩
  intro d hd hdvd
  have hm := hs (Nat.mem_primeFactors.mpr ⟨hd, hdvd, hn⟩)
  simp only [mem_insert, mem_singleton] at hm
  exact hm.resolve_right fun h => hq (h ▸ hdvd)

private theorem row_set {p q x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hx : x ≠ 0) :
    (smoothPrefix p q x).filter (fun n => ¬ q ∣ n) =
      (range (Nat.log p x + 1)).image (fun i => p ^ i) := by
  ext n
  constructor
  · intro hn
    obtain ⟨hn, hnd⟩ := mem_filter.mp hn
    obtain ⟨hb, hs⟩ := mem_filter.mp hn
    obtain ⟨hl, hu⟩ := mem_Icc.mp hb
    obtain ⟨e, rfl⟩ := pure_power (by omega) hs hnd
    exact mem_image.mpr ⟨e, mem_range.mpr (by
      have := Nat.le_log_of_pow_le hp.one_lt hu
      omega), rfl⟩
  · intro hn
    obtain ⟨e, he, rfl⟩ := mem_image.mp hn
    have hbound : p ^ e ≤ x := Nat.pow_le_of_le_log hx (by
      have := mem_range.mp he
      omega)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨pow_pos hp.pos _, hbound⟩, ?_⟩, ?_⟩
    · intro d hd
      obtain ⟨hdp, hdvd, _⟩ := Nat.mem_primeFactors.mp hd
      have h := (Nat.dvd_prime hp).mp (hdp.dvd_of_dvd_pow hdvd)
      simp [h.resolve_left hdp.ne_one]
    · intro hd
      exact hpq (((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hd)).resolve_left hq.ne_one).symm

/-- The normalized prefix modulo the second prime is one geometric sum. -/
theorem row_residue {p q x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hx : x ≠ 0) :
    (∑ n ∈ smoothPrefix p q x, n) ≡ repunit p (Nat.log p x + 1) [MOD q] := by
  let F := smoothPrefix p q x
  have hsplit := sum_filter_add_sum_filter_not F (fun n => ¬ q ∣ n) (fun n => n)
  have hdiv : q ∣ ∑ n ∈ F.filter (fun n => ¬ ¬ q ∣ n), n :=
    dvd_sum fun n hn => not_not.mp (mem_filter.mp hn).2
  have hrow : (∑ n ∈ F.filter (fun n => ¬ q ∣ n), n) = repunit p (Nat.log p x + 1) := by
    change (∑ n ∈ (smoothPrefix p q x).filter (fun n => ¬ q ∣ n), n) = _
    rw [row_set hp hq hpq hx, sum_image]
    · rfl
    · intro i _ j _ h
      exact (pow_right_injective₀ hp.pos hp.ne_one) h
  change (∑ n ∈ F, n) ≡ _ [MOD q]
  rw [← hsplit, hrow]
  simpa using (Nat.modEq_zero_iff_dvd.mpr hdiv).add_left (repunit p (Nat.log p x + 1))

private theorem support_iff {m k : ℕ} :
    rad m = rad k ↔ m.primeFactors = k.primeFactors := by
  constructor
  · intro h
    simpa only [rad, Nat.primeFactors_prod_primeFactors] using congrArg Nat.primeFactors h
  · intro h
    simp only [rad, h]

private theorem pair_factors {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p*q).primeFactors = {p,q} := by
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
  ext d
  simp

private theorem factor_prefix {k p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hs : k.primeFactors = {p,q}) :
    ((Icc 1 k).filter fun m => rad m = rad k) =
      (smoothPrefix p q (k/(p*q))).image (fun n => p*q*n) := by
  have hr := Nat.mul_pos hp.pos hq.pos
  ext m
  constructor
  · intro hm
    obtain ⟨hb, he⟩ := mem_filter.mp hm
    obtain ⟨hpos, hle⟩ := mem_Icc.mp hb
    have hpf := (support_iff.mp he).trans hs
    have hpm : p ∣ m := (Nat.mem_primeFactors.mp (hpf ▸ (by simp : p ∈ ({p,q} : Finset ℕ)))).2.1
    have hqm : q ∣ m := (Nat.mem_primeFactors.mp (hpf ▸ (by simp : q ∈ ({p,q} : Finset ℕ)))).2.1
    obtain ⟨n, rfl⟩ := (hp.coprime_iff_not_dvd.mpr (fun h =>
      hpq (((Nat.dvd_prime hq).mp h).resolve_left hp.ne_one))).mul_dvd_of_dvd_of_dvd hpm hqm
    have hn : n ≠ 0 := by rintro rfl; simp at hpos
    refine mem_image.mpr ⟨n, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩, rfl⟩
    · exact (Nat.le_div_iff_mul_le hr).mpr (by simpa [Nat.mul_comm] using hle)
    · rw [← hpf]
      exact Nat.primeFactors_mono (dvd_mul_left _ _) (by omega)
  · intro hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    obtain ⟨hb, hsub⟩ := mem_filter.mp hn
    obtain ⟨hpos, hbound⟩ := mem_Icc.mp hb
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hr hpos, ?_⟩, support_iff.mpr ?_⟩
    · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hr).mp hbound
    · rw [Nat.primeFactors_mul hr.ne' (by omega), pair_factors hp hq, hs,
        Finset.union_eq_left.mpr hsub]

/-- At a term of A394555, the normalized prefix sum has no other prime factor. -/
theorem prefix_support {k p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hs : k.primeFactors = {p,q}) (h : InSeq k) :
    (∑ n ∈ smoothPrefix p q (k/(p*q)), n).primeFactors ⊆ {p,q} := by
  have hpf := (support_iff.mp h.2).trans hs
  rw [factor_prefix hp hq hpq hs, sum_image] at hpf
  · rw [← mul_sum] at hpf
    by_cases hsum : (∑ n ∈ smoothPrefix p q (k/(p*q)), n) = 0
    · simp [hsum]
    · rw [Nat.primeFactors_mul (Nat.mul_pos hp.pos hq.pos).ne' hsum] at hpf
      exact hpf ▸ Finset.subset_union_right
  · intro a _ b _ he
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hq.pos) he


private theorem repunit_succ (p n : ℕ) : repunit p (n+1) = repunit p n + p^n := by
  simp [repunit, sum_range_succ]

private theorem repunit_add (p m n : ℕ) :
    repunit p (m+n) = repunit p m + p^m * repunit p n := by
  simp [repunit, sum_range_add, pow_add, mul_sum]

private theorem repunit_strict {p : ℕ} (hp : 0 < p) : StrictMono (repunit p) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [repunit_succ]
  exact Nat.lt_add_of_pos_right (pow_pos hp _)

private theorem pow_eq_repunit_mul_add_one {p : ℕ} (hp : 0 < p) (t : ℕ) :
    p^t = (p-1)*repunit p t + 1 := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  induction t with
  | zero => simp [repunit]
  | succ t ih =>
    rw [repunit_succ, pow_succ]
    simp only [Nat.succ_sub_one] at ih ⊢
    nlinarith only [ih]

private theorem fold_repunit (p t n : ℕ) :
    repunit p n ≡ repunit p (n%t) [MOD repunit p t] := by
  have step (r : ℕ) : repunit p (r+t) ≡ repunit p r [MOD repunit p t] := by
    rw [repunit_add]
    simp [Nat.ModEq]
  have many (r j : ℕ) : repunit p (r+t*j) ≡ repunit p r [MOD repunit p t] := by
    induction j with
    | zero => simp only [Nat.mul_zero, Nat.add_zero]; rfl
    | succ j ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (step _).trans ih
  simpa only [Nat.mod_add_div] using many (n%t) (n/t)

private theorem fold_power {p : ℕ} (hp : 0 < p) (t n : ℕ) :
    p^n ≡ p^(n%t) [MOD repunit p t] := by
  have hh : p^t ≡ 1 [MOD repunit p t] := by
    rw [pow_eq_repunit_mul_add_one hp t]
    simp [Nat.ModEq]
  calc
    p^n = p^(n%t) * (p^t)^(n/t) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ p^(n%t) * 1^(n/t) [MOD repunit p t] := (hh.pow _).mul_left _
    _ = _ := by simp

private theorem pow_lt_repunit {p t i : ℕ} (hp : 0 < p) (ht : 2 ≤ t) (hi : i < t) :
    p^i < repunit p t := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  have hpos : 0 < repunit p s := by
    simpa [repunit] using (repunit_strict hp (show 0 < s by omega))
  have hle := Nat.pow_le_pow_right hp (show i ≤ s by omega)
  rw [repunit_succ]
  omega

private theorem repunit_ne_power {p r : ℕ} (hp : 1 < p) (hr : 2 ≤ r) (j : ℕ) :
    repunit p r ≠ p^j := by
  have hbig : 1 < repunit p r := by
    simpa [repunit] using (repunit_strict (by omega : 0 < p) (show 1 < r by omega))
  intro he
  cases j with
  | zero => simp at he; omega
  | succ j =>
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    have hmod : repunit p (s+1) % p = 1 := by
      rw [Nat.add_comm s 1, repunit_add]
      simp [repunit, Nat.mod_eq_of_lt hp]
    rw [he, Nat.mod_eq_zero_of_dvd (dvd_pow_self p (Nat.succ_ne_zero _))] at hmod
    omega

/-- If the two primes supporting an A394555 term are `p` and a prime base-`p`
repunit of length `t`, the number of powers of `p` up to `k/(p*q)` is
congruent to zero or one modulo `t`. -/
theorem prime_repunit_obstruction {k p q t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ht : 2 ≤ t) (hrep : q = repunit p t)
    (hs : k.primeFactors = {p,q}) (h : InSeq k) :
    (Nat.log p (k/(p*q)) + 1) % t ≤ 1 := by
  let x := k/(p*q)
  let e := Nat.log p x + 1
  let r := e%t
  let s := ∑ n ∈ smoothPrefix p q x, n
  change r ≤ 1
  by_contra! hlarge
  have hdiv : p*q ∣ k := by
    have hd := Nat.prod_primeFactors_dvd k
    rwa [hs, Finset.prod_pair hpq] at hd
  have hx : x ≠ 0 := (Nat.div_pos (Nat.le_of_dvd h.1.1 hdiv) (Nat.mul_pos hp.pos hq.pos)).ne'
  have hrow : s ≡ repunit p e [MOD q] := row_residue hp hq hpq hx
  have hred : s ≡ repunit p r [MOD q] := hrow.trans (hrep ▸ fold_repunit p t e)
  have hrt : r < t := Nat.mod_lt _ (by omega)
  have hbound : repunit p r < q := hrep ▸ repunit_strict hp.pos hrt
  have hbig : 1 < repunit p r := by
    simpa [repunit] using (repunit_strict hp.pos hlarge)
  by_cases hdivs : q ∣ s
  · have hzero := hred.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdivs)
    change repunit p r % q = 0 % q at hzero
    rw [Nat.mod_eq_of_lt hbound, Nat.zero_mod] at hzero
    omega
  · have hsn : s ≠ 0 := fun hz => hdivs (hz ▸ dvd_zero q)
    obtain ⟨j, hj⟩ := pure_power hsn (prefix_support hp hq hpq hs h) hdivs
    have hpow : p^j ≡ p^(j%t) [MOD q] := hrep ▸ fold_power hp.pos t j
    have heq := hred.symm.trans (hj ▸ hpow)
    change repunit p r % q = p^(j%t) % q at heq
    have hpb : p^(j%t) < q := hrep ▸ pow_lt_repunit hp.pos ht (Nat.mod_lt _ (by omega))
    rw [Nat.mod_eq_of_lt hbound, Nat.mod_eq_of_lt hpb] at heq
    exact repunit_ne_power hp.one_lt hlarge _ heq

private theorem supported_product {p q i j : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (q^j * p^i).primeFactors ⊆ {p,q} := by
  intro d hd
  obtain ⟨hdp, hdvd, _⟩ := Nat.mem_primeFactors.mp hd
  rcases hdp.dvd_mul.mp hdvd with h | h
  · have he := ((Nat.dvd_prime hq).mp (hdp.dvd_of_dvd_pow h)).resolve_left hdp.ne_one
    simp [he]
  · have he := ((Nat.dvd_prime hp).mp (hdp.dvd_of_dvd_pow h)).resolve_left hdp.ne_one
    simp [he]

private theorem factor_pair {p q n : ℕ} (hpq : p ≠ q) (hn : n ≠ 0)
    (h : n.primeFactors ⊆ {p,q}) :
    n = q^(n.factorization q)*p^(n.factorization p) := by
  calc
    n = ∏ d ∈ n.primeFactors, d ^ n.factorization d := Nat.prod_primeFactors_pow_factorization hn
    _ = ∏ d ∈ ({p,q} : Finset ℕ), d ^ n.factorization d := by
      apply prod_subset h
      intro d _ hd
      have hd0 : n.factorization d = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa only [Nat.support_factorization] using hd
      simp [hd0]
    _ = _ := by rw [prod_pair hpq, Nat.mul_comm]

private theorem exponents {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (i j : ℕ) :
    (q^j * p^i).factorization q = j ∧ (q^j * p^i).factorization p = i := by
  simp [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hp.ne_zero),
    Nat.factorization_pow, hp.factorization, hq.factorization, hpq, Ne.symm hpq]

/-- Summing over the possible exponent of `q` gives a short exact formula
even when the original interval in the problem statement is enormous. -/
theorem row_sum {p q x : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hx : x ≠ 0) :
    (∑ n ∈ smoothPrefix p q x, n) =
      ∑ j ∈ range (Nat.log q x + 1), q^j * repunit p (Nat.log p (x/q^j) + 1) := by
  let rows := (range (Nat.log q x + 1)).sigma fun j => range (Nat.log p (x/q^j) + 1)
  have hindex (z : (_ : ℕ) × ℕ) :
      z ∈ rows ↔ z.1 ≤ Nat.log q x ∧ z.2 ≤ Nat.log p (x/q^z.1) := by
    simp [rows]
  have hbij : (∑ z ∈ rows, q^z.1 * p^z.2) = ∑ n ∈ smoothPrefix p q x, n := by
    apply sum_bij (fun z _ => q^z.1 * p^z.2)
    · intro ⟨j,i⟩ hz
      obtain ⟨hj,hi⟩ := (hindex _).mp hz
      have hjb := Nat.pow_le_of_le_log hx hj
      have hjpos := pow_pos hq.pos j
      have hib := Nat.pow_le_of_le_log (Nat.div_pos hjb hjpos).ne' hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hjpos (pow_pos hp.pos i),
        by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hjpos).mp hib⟩, supported_product hp hq⟩
    · intro ⟨j,i⟩ _ ⟨v,u⟩ _ he
      change q^j * p^i = q^v * p^u at he
      have hj := (exponents hp hq hpq i j).1
      have hi := (exponents hp hq hpq i j).2
      rw [he, (exponents hp hq hpq u v).1] at hj
      rw [he, (exponents hp hq hpq u v).2] at hi
      cases hj
      cases hi
      rfl
    · intro n hn
      obtain ⟨hb, hs⟩ := mem_filter.mp hn
      obtain ⟨hpos, hbound⟩ := mem_Icc.mp hb
      have he := factor_pair hpq (by omega) hs
      let j := n.factorization q
      let i := n.factorization p
      have hprod : q^j * p^i ≤ x := he ▸ hbound
      have hjb : q^j ≤ x := le_trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos i)) hprod
      have hib : p^i ≤ x/q^j := (Nat.le_div_iff_mul_le (pow_pos hq.pos _)).mpr
        (by simpa [Nat.mul_comm] using hprod)
      exact ⟨⟨j,i⟩, (hindex _).mpr ⟨Nat.le_log_of_pow_le hq.one_lt hjb,
        Nat.le_log_of_pow_le hp.one_lt hib⟩, he.symm⟩
    · intro z _
      rfl
  rw [← hbij]
  simp [rows, sum_sigma, repunit, mul_sum]

private theorem repunit_lt_twice_last {p : ℕ} (hp : 2 ≤ p) (r : ℕ) :
    repunit p (r+1) < 2*p^r := by
  induction r with
  | zero => simp [repunit]
  | succ r ih =>
    have hg : 2*p^r ≤ p^(r+1) := by
      simpa [pow_succ, Nat.mul_comm] using Nat.mul_le_mul_right (p^r) hp
    rw [repunit_succ p (r+1)]
    omega

/-- For widely separated primes, the entire smaller prime power must divide a
repunit in the larger prime. The indices below are shifted so that the exponents
of `p` and `q` are `a+1` and `b+1`, respectively. -/
theorem large_prime_obstruction {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 0 < a) (hlarge : 2*(b+1)*p^a < q)
    (h : InSeq (p^(a+1)*q^(b+1))) :
    p^(a+1) ∣ repunit q (b+1) := by
  let x := p^a*q^b
  let s := ∑ n ∈ smoothPrefix p q x, n
  have hxp : 0 < x := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have hsupp : (p^(a+1)*q^(b+1)).primeFactors = {p,q} := by
    rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
      Nat.primeFactors_prime_pow (by omega) hp, Nat.primeFactors_prime_pow (by omega) hq]
    ext d
    simp
  have hquot : p^(a+1)*q^(b+1)/(p*q) = x := by
    have hid : p^(a+1)*q^(b+1) = p*q*x := by dsimp [x]; ring
    rw [hid, Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos hq.pos)]
  have hsub : s.primeFactors ⊆ {p,q} := by
    simpa only [hquot] using prefix_support hp hq hpq hsupp h
  have hsmall : p^a < q := by
    have := Nat.le_mul_of_pos_left (p^a) (by positivity : 0 < 2*(b+1))
    omega
  have hlog : Nat.log q x = b := by
    have hlo : q^b ≤ x := Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
    have hup : x < q^(b+1) := by
      rw [pow_succ, Nat.mul_comm]
      exact Nat.mul_lt_mul_of_pos_right hsmall (pow_pos hq.pos b)
    have := Nat.le_log_of_pow_le hq.one_lt hlo
    have := Nat.log_lt_of_lt_pow hxp.ne' hup
    omega
  have hrows : s = ∑ j ∈ range (b+1), q^j * repunit p (Nat.log p (x/q^j) + 1) := by
    simpa only [s, hlog] using row_sum hp hq hpq hxp.ne'
  have hrowmin (j : ℕ) (hj : j ∈ range (b+1)) : p^a ≤ x/q^j := by
    apply (Nat.le_div_iff_mul_le (pow_pos hq.pos _)).mpr
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq.pos (by simpa using hj))
  have upper : s < q^(b+1) := by
    calc
      s ≤ ∑ _j ∈ range (b+1), 2*x := by
        rw [hrows]
        apply sum_le_sum
        intro j hj
        have hpos : x/q^j ≠ 0 := Nat.ne_of_gt ((pow_pos hp.pos a).trans_le (hrowmin j hj))
        have ht := (repunit_lt_twice_last hp.two_le (Nat.log p (x/q^j))).le
        have hl := Nat.pow_log_le_self p hpos
        have hd := Nat.div_mul_le_self x (q^j)
        calc
          q^j * repunit p (Nat.log p (x/q^j)+1) ≤ q^j*(2*(x/q^j)) :=
            Nat.mul_le_mul_left _ (ht.trans (Nat.mul_le_mul_left 2 hl))
          _ = 2*((x/q^j)*q^j) := by ring
          _ ≤ 2*x := Nat.mul_le_mul_left 2 hd
      _ = (2*(b+1)*p^a)*q^b := by simp [x]; ring
      _ < q^(b+1) := by
        rw [pow_succ, Nat.mul_comm (q^b)]
        exact Nat.mul_lt_mul_of_pos_right hlarge (pow_pos hq.pos _)
  have hxlarge : 1 < x := by
    have h1 := Nat.pow_lt_pow_right hp.one_lt ha
    simp only [pow_zero] at h1
    exact h1.trans_le (Nat.le_mul_of_pos_right _ (pow_pos hq.pos _))
  have hlo : x < s := by
    have hone : 1 ∈ smoothPrefix p q x := by simp [smoothPrefix, hxlarge.le]
    have hxmem : x ∈ smoothPrefix p q x := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hxp, le_rfl⟩, ?_⟩
      simpa [x,Nat.mul_comm] using (supported_product (i:=a) (j:=b) hp hq)
    have hset : ({1,x} : Finset ℕ) ⊆ smoothPrefix p q x := by
      intro n hn
      rcases (by simpa using hn : n = 1 ∨ n = x) with rfl | rfl
      · exact hone
      · exact hxmem
    have hle := sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => n) hset (by intros; omega)
    rw [sum_pair (by omega : 1 ≠ x)] at hle
    change 1+x ≤ s at hle
    omega
  have hfac := factor_pair hpq (show s ≠ 0 by omega) hsub
  have hqexp : s.factorization q ≤ b := by
    by_contra! hbad
    have h1 := Nat.pow_le_pow_right hq.pos hbad
    have h2 : q^(s.factorization q) ≤ s := by
      calc
        _ ≤ q^(s.factorization q)*p^(s.factorization p) :=
          Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
        _ = s := hfac.symm
    exact (not_le_of_gt upper) (h1.trans h2)
  have hpexp : a+1 ≤ s.factorization p := by
    by_contra! hbad
    have hle := Nat.mul_le_mul (Nat.pow_le_pow_right hq.pos hqexp)
      (Nat.pow_le_pow_right hp.pos (show s.factorization p ≤ a by omega))
    rw [← hfac, Nat.mul_comm (q^b)] at hle
    exact (not_le_of_gt hlo) hle
  have hd : p^(a+1) ∣ s := by
    calc
      _ ∣ p^(s.factorization p) := Nat.pow_dvd_pow p hpexp
      _ ∣ q^(s.factorization q)*p^(s.factorization p) := dvd_mul_left _ _
      _ = s := hfac.symm
  have hsum : p^(a+1) ∣ (p-1)*s + repunit q (b+1) := by
    change p^(a+1) ∣ (p-1)*s + ∑ j ∈ range (b+1), q^j
    rw [hrows, mul_sum, ← sum_add_distrib]
    apply dvd_sum
    intro j hj
    let e := Nat.log p (x/q^j)+1
    have he : a+1 ≤ e := Nat.succ_le_succ (Nat.le_log_of_pow_le hp.one_lt (hrowmin j hj))
    have heq : (p-1)*(q^j*repunit p e) + q^j = q^j*p^e := by
      rw [pow_eq_repunit_mul_add_one hp.pos e]
      ring
    change p^(a+1) ∣ (p-1)*(q^j*repunit p e) + q^j
    rw [heq]
    exact (Nat.pow_dvd_pow p he).trans (dvd_mul_left _ _)
  exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hd (p-1))).mpr hsum

private theorem supported_dvd_power {s p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hs : s ≠ 0) (h : s.primeFactors ⊆ {p,q}) :
    s ∣ (p*q)^(Nat.log 2 s) := by
  have he := factor_pair hpq hs h
  have hse (r : ℕ) (hr : r.Prime) (hb : r^(s.factorization r) ≤ s) :
      s.factorization r ≤ Nat.log 2 s :=
    Nat.le_log_of_pow_le (by decide)
      ((Nat.pow_le_pow_left hr.two_le _).trans hb)
  have hqle := hse q hq (calc
    _ ≤ q^(s.factorization q)*p^(s.factorization p) := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    _ = s := he.symm)
  have hple := hse p hp (calc
    _ ≤ q^(s.factorization q)*p^(s.factorization p) := Nat.le_mul_of_pos_left _ (pow_pos hq.pos _)
    _ = s := he.symm)
  calc
    s = q^(s.factorization q)*p^(s.factorization p) := he
    _ ∣ q^(Nat.log 2 s)*p^(Nat.log 2 s) :=
      Nat.mul_dvd_mul (Nat.pow_dvd_pow q hqle) (Nat.pow_dvd_pow p hple)
    _ = (p*q)^(Nat.log 2 s) := by rw [mul_pow, Nat.mul_comm]

private def cubePrefix (q : ℕ) : ℕ :=
  let x := 2^5*q^8
  ∑ j ∈ range (Nat.log q x + 1), q^j * repunit 2 (Nat.log 2 (x/q^j) + 1)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem small_cube_certificate : ∀ v : Fin 577, v.val.Prime → v.val ≠ 2 →
    0 < cubePrefix v.val ∧
    ¬ cubePrefix v.val ∣ (2*v.val)^(Nat.log 2 (cubePrefix v.val)) := by
  decide +kernel

/-- No cube of an Achilles number of the form `4*q^3` with `q` an odd prime
can supply the intersection requested in OEIS A394555. -/
theorem no_cubes_four_times_prime_cube (q : ℕ) (hq : q.Prime) (hne : q ≠ 2) :
    ¬ InSeq ((4*q^3)^3) := by
  have he : (4*q^3)^3 = 2^(5+1)*q^(8+1) := by ring
  rw [he]
  intro h
  by_cases hlarge : 576 < q
  · have hd := large_prime_obstruction (p:=2) (q:=q) (a:=5) (b:=8)
      (by decide) hq hne.symm (by decide) hlarge h
    have hodd : q ≡ 1 [MOD 2] := Nat.odd_iff.mp (hq.odd_of_ne_two hne)
    have hh : (∑ j ∈ range 9, q^j) ≡ (∑ _j ∈ range 9, (1 : ℕ)) [MOD 2] :=
      Nat.ModEq.sum fun j _ => by simpa using hodd.pow j
    have hone : repunit q 9 % 2 = 1 := by simpa [repunit, Nat.ModEq] using hh
    have hzero := Nat.mod_eq_zero_of_dvd ((by decide : 2 ∣ 2^(5+1)).trans hd)
    change repunit q 9 % 2 = 0 at hzero
    rw [hzero] at hone
    contradiction
  · obtain ⟨hpos, hn⟩ := small_cube_certificate ⟨q,by omega⟩ hq hne
    have hs : (2^(5+1)*q^(8+1)).primeFactors = {2,q} := by
      rw [Nat.primeFactors_mul (by decide) (pow_ne_zero _ hq.ne_zero),
        Nat.primeFactors_prime_pow (by decide) (by decide : Nat.Prime 2),
        Nat.primeFactors_prime_pow (by decide) hq]
      ext d
      simp
    have hquot : 2^(5+1)*q^(8+1)/(2*q) = 2^5*q^8 := by
      have hh : 2^(5+1)*q^(8+1) = (2*q)*(2^5*q^8) := by ring
      rw [hh, Nat.mul_div_cancel_left _ (Nat.mul_pos (by decide : 0 < 2) hq.pos)]
    have hb := prefix_support (by decide : Nat.Prime 2) hq hne.symm hs h
    rw [hquot, row_sum (by decide : Nat.Prime 2) hq hne.symm
      (mul_ne_zero (by decide : (2:ℕ)^5 ≠ 0) (pow_ne_zero 8 hq.ne_zero))] at hb
    exact hn (supported_dvd_power (by decide) hq hne.symm hpos.ne' hb)

/-- Geometric rows give an exact arithmetic certificate. Any certificate
satisfies the prime-repunit and large-prime obstructions, and the finite
kernel certificate rules out the remaining primes in the cube family. -/
theorem two_prime_certificate : OMA.R_oeis_a394555_R2.H2 := by
  intro p q a b hp hq hpq ha hb
  let k := p^a * q^b
  let x := k / (p*q)
  let s := ∑ n ∈ smoothPrefix p q x, n
  have hkpos : 0 < k := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have hpqpos := Nat.mul_pos hp.pos hq.pos
  have hdiv : p*q ∣ k :=
    Nat.mul_dvd_mul (dvd_pow_self p (by omega : a ≠ 0)) (dvd_pow_self q (by omega : b ≠ 0))
  have hxpos : 0 < x := Nat.div_pos (Nat.le_of_dvd hkpos hdiv) hpqpos
  have hone : 1 ∈ smoothPrefix p q x := by
    simp [smoothPrefix, show 1 ≤ x by omega]
  have hspos : 0 < s := sum_pos' (fun n _ => Nat.zero_le n) ⟨1, hone, Nat.zero_lt_one⟩
  have hsupport : k.primeFactors = {p,q} := by
    dsimp [k]
    rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
      Nat.primeFactors_prime_pow (by omega : a ≠ 0) hp,
      Nat.primeFactors_prime_pow (by omega : b ≠ 0) hq]
    ext d
    simp
  have hsum : (∑ m ∈ (Icc 1 k).filter (fun m => rad m = rad k), m) = p*q*s := by
    rw [factor_prefix hp hq hpq hsupport, sum_image]
    · rw [← mul_sum]
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left hpqpos h
  change (∃ u v : ℕ, (∑ j ∈ range (Nat.log q x + 1),
    q^j * repunit p (Nat.log p (x/q^j) + 1)) = q^v*p^u) ↔ _
  rw [← row_sum hp hq hpq hxpos.ne']
  constructor
  · rintro ⟨u, v, huv⟩
    change s = q^v*p^u at huv
    have hsub : s.primeFactors ⊆ {p,q} := by
      rw [huv]
      exact supported_product hp hq
    have hmem : InSeq k := by
      refine ⟨OMA.R_oeis_a394555_R2.powerful_prime_power_product hp hq ha hb, support_iff.mpr ?_⟩
      rw [hsum, Nat.primeFactors_mul hpqpos.ne' hspos.ne', pair_factors hp hq, hsupport,
        union_eq_left.mpr hsub]
    refine ⟨hmem, ?_, ?_, ?_⟩
    · intro t ht hrep
      exact prime_repunit_obstruction hp hq hpq ht hrep hsupport hmem
    · intro hlarge
      have ea : a-1+1 = a := Nat.sub_add_cancel (by omega)
      have eb : b-1+1 = b := Nat.sub_add_cancel (by omega)
      simpa only [ea, eb, repunit] using
        (large_prime_obstruction (a:=a-1) (b:=b-1) hp hq hpq (by omega)
          (by simpa only [eb] using hlarge)
          (by simpa only [ea, eb] using (show InSeq (p^a*q^b) from hmem)))
    · rintro ⟨rfl, rfl, rfl⟩
      apply no_cubes_four_times_prime_cube q hq hpq.symm
      simpa only [show (4*q^3)^3 = 2^6*q^9 by ring] using hmem
  · rintro ⟨hmem, _⟩
    exact ⟨s.factorization p, s.factorization q,
      factor_pair hpq hspos.ne' (prefix_support hp hq hpq hsupport hmem)⟩

end A394555

theorem OMA.solution : OMA.R_oeis_a394555_R2.H2 :=
  A394555.two_prime_certificate
