import OMAReductions.R_oeis_a350520_R1
import Mathlib

/-!
Two polynomials with a common second iterate have a common composite of least
positive outer degree. Taking an approximate root of odd order proves that
this degree is a power of two. Division by the minimal composite gives a
common outer factor. Rotating that factor yields a second collision whose
difference degree is incompatible with the degrees of its power summands.
-/

open Polynomial OMA.R_oeis_a350520_R1

namespace A350520Proof

private lemma monicAt {p : (ZMod 2)[X]} {n : ℕ} (h : p.natDegree = n) (hn : 0 < n) :
    IsMonicOfDegree p n := by
  refine ⟨h, P_monic _ ?_⟩
  intro e
  simp [e] at h
  omega

/-- Correct one coefficient at a time until the error is below the degree of the first variation. -/
private lemma approxPower {k m : ℕ} (hk : 0 < k) (hm : 1 < m) (odd : Odd m)
    {p : (ZMod 2)[X]} (hp : IsMonicOfDegree p (k * m)) :
    ∃ b : (ZMod 2)[X], IsMonicOfDegree b k ∧ (p - b ^ m).natDegree < k * (m - 1) := by
  have mult : k * (m - 1) + k = k * m := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  have pos : 0 < k * (m - 1) := Nat.mul_pos hk (by omega)
  have improve (r : ℕ) (b : (ZMod 2)[X]) (hb : IsMonicOfDegree b k)
      (er : (p - b ^ m).natDegree = r) (high : r < k * m) :
      ∃ w : (ZMod 2)[X], IsMonicOfDegree w k ∧ (p - w ^ m).natDegree < k * (m - 1) := by
    induction r using Nat.strong_induction_on generalizing b with
    | h r ih =>
      by_cases endHere : r < k * (m - 1)
      · exact ⟨b, hb, er ▸ endHere⟩
      let d := r - k * (m - 1)
      have hd : d < k := by dsimp [d]; omega
      have rd : k * (m - 1) + d = r := by dsimp [d]; omega
      let w : (ZMod 2)[X] := b + X ^ d
      have hw : IsMonicOfDegree w k := by
        apply monicAt _ hk
        change (b + X ^ d).natDegree = k
        rw [natDegree_add_eq_left_of_natDegree_lt, hb.1]
        simpa only [natDegree_X_pow, hb.1] using hd
      have dif : w - b = X ^ d := by dsimp [w]; ring
      have ne : w ≠ b := by
        intro e
        have bad := dif
        rw [e, sub_self] at bad
        exact (pow_ne_zero d (X_ne_zero (R := ZMod 2))) bad.symm
      have step : (w ^ m - b ^ m).natDegree = r := by
        have eq := le_antisymm (powerSubBound hw.1 hb.1 m) (powerSubOdd hw hb odd ne)
        simpa only [dif, natDegree_X_pow, rd] using eq
      have rp : 0 < r := by omega
      have less := (monicAt er rp).natDegree_sub_lt rp.ne' (monicAt step rp)
      have changeR : p - b ^ m - (w ^ m - b ^ m) = p - w ^ m := by ring
      rw [changeR] at less
      exact ih _ less w hw rfl (less.trans high)
  have hX : IsMonicOfDegree (X ^ k : (ZMod 2)[X]) k := ⟨natDegree_X_pow _, monic_X_pow _⟩
  have start := hp.natDegree_sub_lt (Nat.mul_pos hk (by omega : 0 < m)).ne' (hX.pow m)
  exact improve _ _ hX rfl start

/-- An odd approximate root is unique after substituting either inner polynomial. -/
private lemma approxAgrees {f g u v : (ZMod 2)[X]} {n k m : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hm : 1 < m) (odd : Odd m)
    (hf : IsMonicOfDegree f n) (hg : IsMonicOfDegree g n)
    (hu : IsMonicOfDegree u (k * m)) (hv : IsMonicOfDegree v (k * m))
    (common : u.comp f = v.comp g) :
    ∃ b c : (ZMod 2)[X], b.natDegree = k ∧ c.natDegree = k ∧ b.comp f = c.comp g := by
  obtain ⟨b, hb, eb⟩ := approxPower hk hm odd hu
  obtain ⟨c, hc, ec⟩ := approxPower hk hm odd hv
  refine ⟨b, c, hb.1, hc.1, ?_⟩
  by_contra ne
  have lower := powerSubOdd (hb.comp hn.ne' hf) (hc.comp hn.ne' hg) odd ne
  have eq : (b.comp f) ^ m - (c.comp g) ^ m = (v - c ^ m).comp g - (u - b ^ m).comp f := by
    rw [sub_comp, sub_comp, pow_comp, pow_comp, common]
    ring
  have upper := natDegree_sub_le ((v - c ^ m).comp g) ((u - b ^ m).comp f)
  rw [← eq] at upper
  simp only [natDegree_comp, hf.1, hg.1] at upper
  have e1 := Nat.mul_lt_mul_of_pos_right eb hn
  have e2 := Nat.mul_lt_mul_of_pos_right ec hn
  have align : k * (m - 1) * n = k * n * (m - 1) := by ring
  rw [align] at e1 e2
  omega

private lemma dividesAfterComp (u b f : (ZMod 2)[X]) (hb : b.Monic)
    (hf : f.Monic) (kb : 0 < b.natDegree) (nf : 0 < f.natDegree) :
    (u.comp f) /ₘ (b.comp f) = (u /ₘ b).comp f ∧
    (u.comp f) %ₘ (b.comp f) = (u %ₘ b).comp f := by
  apply div_modByMonic_unique
  · have bm : IsMonicOfDegree b b.natDegree := ⟨rfl, hb⟩
    exact (bm.comp nf.ne' ⟨rfl, hf⟩).2
  · constructor
    · rw [← mul_comp, ← add_comp, modByMonic_add_div]
    · apply degree_lt_degree
      rw [natDegree_comp, natDegree_comp]
      apply Nat.mul_lt_mul_of_pos_right _ nf
      exact natDegree_modByMonic_lt _ hb (by rintro rfl; simp at kb)

/-- Division by the minimal common composite leaves a constant remainder at each step. -/
private lemma commonGenerator {f g b c : (ZMod 2)[X]} {k : ℕ}
    (hf : 0 < f.natDegree) (hg : 0 < g.natDegree) (hk : 0 < k)
    (hb : IsMonicOfDegree b k) (hc : IsMonicOfDegree c k) (bc : b.comp f = c.comp g)
    (least : ∀ u v : (ZMod 2)[X], u.comp f = v.comp g → 0 < u.natDegree → k ≤ u.natDegree)
    (u : (ZMod 2)[X]) : ∀ v : (ZMod 2)[X], u.comp f = v.comp g →
      ∃ a : (ZMod 2)[X], u = a.comp b ∧ v = a.comp c := by
  induction e : u.natDegree using Nat.strong_induction_on generalizing u with
  | h j ih =>
    intro v uv
    by_cases hj : j = 0
    · have eu := eq_C_of_natDegree_eq_zero (e.trans hj)
      refine ⟨C (u.coeff 0), eu.trans (C_comp ..).symm, ?_⟩
      apply comp_inj hg
      simpa only [C_comp, ← uv] using congrArg (fun w : (ZMod 2)[X] => w.comp f) eu
    have fm := (monicAt rfl hf).2
    have gm := (monicAt rfl hg).2
    have qb := dividesAfterComp u b f hb.2 fm (hb.1 ▸ hk) hf
    have qc := dividesAfterComp v c g hc.2 gm (hc.1 ▸ hk) hg
    rw [uv, bc] at qb
    have cs := qb.1.symm.trans qc.1
    have rs := qb.2.symm.trans qc.2
    have hr : (u %ₘ b).natDegree < k := by
      rw [← hb.1]
      apply natDegree_modByMonic_lt _ hb.2
      intro eone
      have zero := hb.1
      rw [eone, natDegree_one] at zero
      omega
    have rz : (u %ₘ b).natDegree = 0 := by
      by_contra nz
      exact hr.not_ge (least _ _ rs (Nat.pos_of_ne_zero nz))
    let z := (u %ₘ b).coeff 0
    have ub : u %ₘ b = C z := eq_C_of_natDegree_eq_zero rz
    have vc : v %ₘ c = C z := by
      apply comp_inj hg
      simp only [← rs, ub, C_comp]
    have dq : (u /ₘ b).natDegree < j := by rw [natDegree_divByMonic _ hb.2, hb.1, e]; omega
    obtain ⟨a, ua, va⟩ := ih _ dq _ rfl _ cs
    refine ⟨C z + X * a, ?_, ?_⟩
    · rw [add_comp, C_comp, mul_comp, X_comp, ← ub, ← ua, modByMonic_add_div]
    · rw [add_comp, C_comp, mul_comp, X_comp, ← vc, ← va, modByMonic_add_div]

/-- Minimality and approximate roots force the least positive outer degree to be a power of two. -/
theorem powerTwoPieces {f g : (ZMod 2)[X]} {n : ℕ} (hn : 0 < n)
    (hf : IsMonicOfDegree f n) (hg : IsMonicOfDegree g n) (same : f.comp f = g.comp g) :
    ∃ (s : ℕ) (a b c : (ZMod 2)[X]), b.natDegree = 2 ^ s ∧ c.natDegree = 2 ^ s ∧
      b.comp f = c.comp g ∧ f = a.comp b ∧ g = a.comp c := by
  classical
  let P (k : ℕ) := 0 < k ∧ ∃ b c : (ZMod 2)[X], b.natDegree = k ∧ c.natDegree = k ∧ b.comp f = c.comp g
  have existsP : ∃ k, P k := ⟨n, hn, f, g, hf.1, hg.1, same⟩
  let k := Nat.find existsP
  obtain ⟨hk, b, c, eb, ec, bc⟩ : P k := Nat.find_spec existsP
  have least (u v : (ZMod 2)[X]) (uv : u.comp f = v.comp g) (hu : 0 < u.natDegree) :
      k ≤ u.natDegree := by
    have deg := congrArg natDegree uv
    simp only [natDegree_comp, hf.1, hg.1] at deg
    exact Nat.find_min' existsP ⟨hu, u, v, rfl, (Nat.mul_right_cancel hn deg).symm, uv⟩
  obtain ⟨s, m, odd, factor⟩ := Nat.exists_eq_two_pow_mul_odd hk.ne'
  have powpos : 0 < 2 ^ s := by positivity
  have mone : m = 1 := by
    by_contra no
    have hm : 1 < m := by obtain ⟨t, et⟩ := odd; omega
    obtain ⟨p, q, ep, _, pq⟩ := approxAgrees hn powpos hm odd hf hg
      (monicAt (eb.trans factor) (Nat.mul_pos powpos (by omega)))
      (monicAt (ec.trans factor) (Nat.mul_pos powpos (by omega))) bc
    have low := least p q pq (ep ▸ powpos)
    rw [ep, factor] at low
    nlinarith
  have form : k = 2 ^ s := by simpa [mone] using factor
  obtain ⟨a, ea, ga⟩ := commonGenerator (hf.1 ▸ hn) (hg.1 ▸ hn) hk (monicAt eb hk) (monicAt ec hk)
    bc least f g same
  exact ⟨s, a, b, c, eb.trans form, ec.trans form, bc, ea, ga⟩

-- uses note #524668
private lemma oddPowerTerm {f g : (ZMod 2)[X]} {n : ℕ}
    (hf : IsMonicOfDegree f n) (hg : IsMonicOfDegree g n) (ne : f ≠ g)
    (a : ℕ) {q : ℕ} (hq : Odd q) :
    (f ^ (2 ^ a * q) - g ^ (2 ^ a * q)).natDegree =
      2 ^ a * (n * (q - 1) + (f - g).natDegree) := by
  rw [Nat.mul_comm (2 ^ a) q, pow_mul, pow_mul, ← sub_pow_char_pow (f ^ q) (g ^ q) a,
    natDegree_pow]
  exact congrArg (2 ^ a * ·) (le_antisymm (powerSubBound hf.1 hg.1 q) (powerSubOdd hf hg hq ne))

private lemma valuationOdd (a : ℕ) {q : ℕ} (hq : Odd q) : (2 ^ a * q).factorization 2 = a := by
  obtain ⟨u, hu⟩ := hq
  have q0 : q ≠ 0 := by omega
  have nd : ¬ 2 ∣ q := by omega
  simp only [Nat.factorization_mul (pow_ne_zero _ (by decide : 2 ≠ 0)) q0, Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd nd, add_zero]

/-- The exponent of two distinguishes power differences with different valuations of the index. -/
private lemma termDegreesDistinct {f g : (ZMod 2)[X]} {n L M w : ℕ}
    (hf : IsMonicOfDegree f n) (hg : IsMonicOfDegree g n) (ne : f ≠ g)
    (hL : 0 < L) (hM : 0 < M) (odd : Odd w)
    (nn : n = L * (2 * M)) (dd : (f - g).natDegree = L * w)
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (eq : (f ^ i - g ^ i).natDegree = (f ^ j - g ^ j).natDegree) : i = j := by
  obtain ⟨a, q, oq, ei⟩ := Nat.exists_eq_two_pow_mul_odd hi.ne'
  obtain ⟨b, r, orr, ej⟩ := Nat.exists_eq_two_pow_mul_odd hj.ne'
  have repr (c : ℕ) {t : ℕ} (ot : Odd t) :
      (f ^ (2 ^ c * t) - g ^ (2 ^ c * t)).natDegree =
        L * (2 ^ c * (2 * M * (t - 1) + w)) := by
    rw [oddPowerTerm hf hg ne c ot, nn, dd]
    ring
  rw [ei, ej, repr a oq, repr b orr] at eq
  have prod := Nat.mul_left_cancel hL eq
  have alone (t : ℕ) : Odd (2 * M * (t - 1) + w) := by
    obtain ⟨e, he⟩ := odd
    exact ⟨M * (t - 1) + e, by rw [he]; ring⟩
  have ab := congrArg (fun v : ℕ => v.factorization 2) prod
  rw [valuationOdd a (alone q), valuationOdd b (alone r)] at ab
  subst b
  have eqr := Nat.mul_left_cancel (by positivity : 0 < 2 ^ a) prod
  have eqm : 2 * M * (q - 1) = 2 * M * (r - 1) := by omega
  have eqpred := Nat.mul_left_cancel (by positivity : 0 < 2 * M) eqm
  have qr : q = r := by obtain ⟨u, hu⟩ := oq; obtain ⟨v, hv⟩ := orr; omega
  rw [ei, ej, qr]

private lemma largestPower {f g : (ZMod 2)[X]} {n : ℕ}
    (hf : IsMonicOfDegree f n) (hg : IsMonicOfDegree g n) (hn : 0 < n)
    (nonpower : ∃ d : ℕ, 1 < d ∧ Odd d ∧ d ∣ n) (ne : f ≠ g) :
    (f - g).natDegree * n < (f ^ n - g ^ n).natDegree := by
  obtain ⟨s, m, odd, en⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  obtain ⟨d, hd, od, dvd⟩ := nonpower
  have dm : d ∣ m := od.coprime_two_right.pow_right s |>.dvd_of_dvd_mul_left (en ▸ dvd)
  have mp : 0 < m := by obtain ⟨u, eu⟩ := odd; omega
  have hl := Nat.le_of_dvd mp dm
  obtain ⟨v, ev⟩ : ∃ v : ℕ, m = v + 1 := ⟨m - 1, by omega⟩
  have hp : 0 < v := by omega
  have gap := hf.natDegree_sub_lt hn.ne' hg
  have gl := Nat.mul_lt_mul_of_pos_right gap hp
  have right := oddPowerTerm hf hg ne s odd
  rw [← en] at right
  rw [right]
  have left : (f - g).natDegree * n = 2 ^ s * ((v + 1) * (f - g).natDegree) := by
    rw [en, ev]
    ring
  rw [left, ev, Nat.add_sub_cancel]
  apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
  nlinarith only [gl]

private lemma supportComp (f g : (ZMod 2)[X]) : f.comp g = ∑ i ∈ f.support, g ^ i := by
  classical
  conv_lhs => lhs; rw [f.as_sum_support_C_mul_X_pow]
  simp only [Polynomial.sum_comp, mul_comp, C_comp, pow_comp, X_comp]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(binary _).resolve_left (mem_support_iff.mp hi), C_1, one_mul]

/-- A positive difference with the indicated degree would give a unique leading term in the composition identity. -/
theorem positivePieceImpossible {f g : (ZMod 2)[X]} {n l e s : ℕ}
    (hf : IsMonicOfDegree f n) (hg : IsMonicOfDegree g n) (hn : 0 < n)
    (nonpower : ∃ d : ℕ, 1 < d ∧ Odd d ∧ d ∣ n)
    (same : f.comp f = g.comp g) (hl : 0 < l) (he : 0 < e) (small : e < 2 ^ s)
    (nn : n = 2 ^ s * l) (dd : (f - g).natDegree = e * l) : False := by
  classical
  have db : 0 < (f - g).natDegree := dd ▸ Nat.mul_pos he hl
  have ne : f ≠ g := by rintro rfl; simp at db
  obtain ⟨t, w, ow, ew⟩ := Nat.exists_eq_two_pow_mul_odd he.ne'
  have wp : 0 < w := by obtain ⟨u, hu⟩ := ow; omega
  have le : 2 ^ t ≤ e := by rw [ew]; exact Nat.le_mul_of_pos_right _ wp
  have ts : t < s := by
    by_contra! st
    exact small.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) st).trans le)
  let M := 2 ^ (s - (t + 1))
  have Mpos : 0 < M := by dsimp [M]; positivity
  have split : (2 : ℕ) ^ s = 2 ^ t * (2 * M) := by
    calc
      _ = 2 ^ ((t + 1) + (s - (t + 1))) := by congr 1; omega
      _ = _ := by rw [pow_add, pow_succ]; dsimp [M]; ring
  have nrepr : n = (2 ^ t * l) * (2 * M) := by rw [nn, split]; ring
  have drepr : (f - g).natDegree = (2 ^ t * l) * w := by rw [dd, ew]; ring
  let term (i : ℕ) := f ^ i - g ^ i
  have sumdeg := natDegree_sum_eq_of_disjoint term f.support (by
    intro i hi j hj ij eq
    apply ij
    apply termDegreesDistinct hf hg ne (by positivity : 0 < 2 ^ t * l) Mpos ow nrepr drepr _ _ eq
    · by_contra! bad
      have zero : i = 0 := by omega
      exact hi.2 (by simp [term, zero])
    · by_contra! bad
      have zero : j = 0 := by omega
      exact hj.2 (by simp [term, zero]))
  have hsum : ∑ i ∈ f.support, term i = (g - f).comp g := by
    change ∑ i ∈ f.support, (f ^ i - g ^ i) = _
    rw [Finset.sum_sub_distrib, ← supportComp, ← supportComp, same, sub_comp]
  have hbase : n ∈ f.support := hf.1 ▸ natDegree_mem_support_of_nonzero hf.2.ne_zero
  have bound := Finset.le_sup (f := fun i => (term i).natDegree) hbase
  rw [← sumdeg, hsum, natDegree_comp, hg.1] at bound
  have rev : (g - f).natDegree = (f - g).natDegree := by rw [← natDegree_neg (g - f), neg_sub]
  rw [rev] at bound
  exact (largestPower hf hg hn nonpower ne).not_ge bound

/-- Rotate the common outer factor to put the difference degree in the excluded range. -/
private theorem collisionDifference {f g : (ZMod 2)[X]} {n : ℕ} (hn : 0 < n)
    (nonpower : ∃ d : ℕ, 1 < d ∧ Odd d ∧ d ∣ n)
    (hf : IsMonicOfDegree f n) (hg : IsMonicOfDegree g n) (same : f.comp f = g.comp g) :
    (f - g).natDegree = 0 := by
  obtain ⟨s, a, b, c, eb, ec, bc, fa, ga⟩ := powerTwoPieces hn hf hg same
  have kn : 0 < 2 ^ s := by positivity
  have hb := monicAt eb kn
  have hc := monicAt ec kn
  have nn : n = 2 ^ s * a.natDegree := by
    calc
      n = (a.comp b).natDegree := hf.1.symm.trans (congrArg natDegree fa)
      _ = 2 ^ s * a.natDegree := by rw [natDegree_comp, eb, Nat.mul_comm]
  have ha : 0 < a.natDegree := by
    by_contra! z
    rw [show a.natDegree = 0 by omega, Nat.mul_zero] at nn
    omega
  have am := monicAt rfl ha
  have rotated : (b.comp a).comp (b.comp a) = (c.comp a).comp (c.comp a) := by
    calc
      _ = (b.comp f).comp a := by rw [fa]; simp only [comp_assoc]
      _ = (c.comp g).comp a := congrArg (fun w : (ZMod 2)[X] => w.comp a) bc
      _ = _ := by rw [ga]; simp only [comp_assoc]
  have small := hb.natDegree_sub_lt kn.ne' hc
  have ez : (b - c).natDegree = 0 := by
    by_contra nz
    apply positivePieceImpossible (n := n) _ _ hn nonpower rotated ha (Nat.pos_of_ne_zero nz) small nn
    · rw [← sub_comp, natDegree_comp]
    · exact nn.symm ▸ hb.comp ha.ne' am
    · exact nn.symm ▸ hc.comp ha.ne' am
  by_cases equal : b = c
  · rw [fa, ga, equal, sub_self, natDegree_zero]
  have neq : c - b ≠ 0 := sub_ne_zero.mpr (Ne.symm equal)
  have ez' : (c - b).natDegree = 0 := by rw [← natDegree_neg (c - b), neg_sub, ez]
  have const := eq_C_of_natDegree_eq_zero ez'
  have one : c - b = 1 := by
    rcases binary ((c - b).coeff 0) with z | u
    · exact (neq (by simpa only [z, C_0] using const)).elim
    · simpa only [u, C_1] using const
  have divides : f - g ∣ b.comp f - b.comp g := by
    simpa only [eval_map, comp] using sub_dvd_eval_sub f g (b.map (C : ZMod 2 →+* (ZMod 2)[X]))
  rw [bc, ← sub_comp, one, one_comp] at divides
  exact natDegree_eq_zero_of_isUnit (isUnit_iff_dvd_one.mpr divides)

end A350520Proof

theorem OMA.solution : OMA.R_oeis_a350520_R1.H1 := by
  intro n hn _ odd f g fm fd gm gd _ eq
  exact A350520Proof.collisionDifference hn odd ⟨fd, fm⟩ ⟨gd, gm⟩ eq
