import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3_H3_R2
import Mathlib

/-! Binary representations of seed and path cofactors at a shifted leaf. The parent fork and its dyadic budget are due to proxical in PR 66661. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3_H3_R2_H2_R1
open scoped BigOperators Classical

/- Folding a binary exponent at each multiple of the leaf exponent. -/
theorem fold {p e d a : ℕ} (hs : 1 + p = 2 ^ e * d) :
    (2 ^ a) * d ^ (a / e) ≡ 2 ^ (a % e) [MOD p] := by
  have hp : 2 ^ e * d ≡ 1 [MOD p] := by
    rw [← hs]
    simp [Nat.ModEq]
  have ht := (hp.pow (a / e)).mul_right (2 ^ (a % e))
  have ha : e * (a / e) + a % e = a := Nat.div_add_mod a e
  simpa only [mul_pow, ← pow_mul, one_pow, one_mul, mul_right_comm
    (2 ^ (e * (a / e))) (d ^ (a / e)), ← pow_add, ha] using ht

/- For a positive multiple of the binary period, even the quotient by e
must grow. The gap contains at least one complete copy of the modulus. -/
theorem period_gap {p e d n : ℕ} (he : 0 < e) (hd : 1 < d) (hodd : Odd d)
    (hs : 1 + p = 2 ^ e * d) (hn : 0 < n) (hper : 2 ^ n ≡ 1 [MOD p]) :
    p + 2 ^ (n % e) ≤ d ^ (n / e) := by
  let i := n % e
  let k := n / e
  have hi : i < e := Nat.mod_lt _ he
  have hsmall : 2 ^ i < p := by
    have hpow : 2 ^ i < 2 ^ e := Nat.pow_lt_pow_right (by decide) hi
    have hp : 0 < 2 ^ e := pow_pos (by decide) _
    nlinarith
  have hm : d ^ k ≡ 2 ^ i [MOD p] := by
    have hh : d ^ k ≡ 2 ^ n * d ^ k [MOD p] := by simpa using (hper.mul_right (d ^ k)).symm
    exact hh.trans (fold hs)
  have hne : d ^ k ≠ 2 ^ i := by
    intro hh
    by_cases hz : i = 0
    · have hk : 0 < k := by
        have h := Nat.div_add_mod n e
        change n % e = 0 at hz
        change 0 < n / e
        by_contra! bad
        simp [Nat.eq_zero_of_le_zero bad, hz] at h
        omega
      have hgt := Nat.one_lt_pow (n := k) (by omega) hd
      simp [hz] at hh
      omega
    · have htwo : 2 ∣ 2 ^ i := dvd_pow_self 2 (by omega)
      have hod := hodd.pow (n := k)
      rw [hh] at hod
      exact (Nat.not_even_iff_odd.mpr hod) (even_iff_two_dvd.mpr htwo)
  have hrem : d ^ k % p = 2 ^ i := Eq.trans hm (Nat.mod_eq_of_lt hsmall)
  have hdiv := Nat.div_add_mod (d ^ k) p
  have hpos : 0 < d ^ k / p := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero, zero_add, hrem] at hdiv
    exact hne hdiv.symm
  change p + 2 ^ i ≤ d ^ k
  rw [hrem] at hdiv
  nlinarith


open Finset

theorem geometric_binary (e : ℕ) : (∑ i ∈ range e, 2 ^ i) + 1 = 2 ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ, pow_succ]
    omega

/- The cyclic weight lemma from PR 69411, expressed for a finite index type.
Every nonempty positive binary expansion of a multiple of a Mersenne
number has at least as many terms as its exponent. Rotate all exponents
modulo e and sum the e positive multiples. -/
theorem mersenne_weight {ι : Type*} [Fintype ι] [Nonempty ι] {p e : ℕ} (he : 0 < e) (hp : 0 < p)
    (hs : 1 + p = 2 ^ e) (v : ι → ℕ)
    (hd : p ∣ ∑ j, 2 ^ v j) : e ≤ Fintype.card ι := by
  have : NeZero e := ⟨by omega⟩
  let rot (j : ι) (s : Fin e) : ℕ := 2 ^ (((Fin.ofNat e (v j)) + s).val)
  have horb (j : ι) : ∑ s : Fin e, rot j s = p := by
    calc
      _ = ∑ s : Fin e, 2 ^ s.val :=
        Fintype.sum_bijective _ (Equiv.addLeft (Fin.ofNat e (v j))).bijective _ _ (fun _ => rfl)
      _ = ∑ i ∈ range e, 2 ^ i := Fin.sum_univ_eq_sum_range _ _
      _ = p := by have := geometric_binary e; omega
  have hrow (s : Fin e) : p ≤ ∑ j : ι, rot j s := by
    have hh (j : ι) : 2 ^ v j * 2 ^ s.val ≡ rot j s [MOD p] := by
      rw [← pow_add]
      have f := fold (a := v j + s.val) (d := 1) (p := p) (e := e) (by simpa using hs)
      simpa [rot, Fin.val_add, Fin.ofNat, Nat.mod_add_mod] using f
    have hz := (Nat.modEq_zero_iff_dvd.mpr hd).mul_right (2 ^ s.val)
    rw [Finset.sum_mul, zero_mul] at hz
    have hcon := (Nat.ModEq.sum (s := Finset.univ) (fun j _ => hh j)).symm.trans hz
    have hpos : 0 < ∑ j : ι, rot j s :=
      Finset.sum_pos (fun j _ => pow_pos (by decide) _) Finset.univ_nonempty
    exact Nat.le_of_dvd hpos (Nat.modEq_zero_iff_dvd.mp hcon)
  have h := Finset.sum_le_sum (s := (univ : Finset (Fin e))) (fun s _ => hrow s)
  rw [Finset.sum_comm] at h
  simpa [horb, Nat.mul_le_mul_right_iff hp] using h

/- Evaluate the unary path backwards at -1. The accumulated positive
coefficient W satisfies t = -W modulo each child of the fork. -/
theorem path_transfer {t q p : ℕ} {sole : ℕ → ℕ → Prop}
    (hdiv : ∀ {x y}, sole x y → y ∣ 1 + x)
    (hpath : Relation.ReflTransGen sole t q) (hp : p ∣ 1 + q) :
    ∃ W : ℕ, Relation.ReflTransGen (fun Y X : ℕ × ℕ =>
      sole X.1 Y.1 ∧ ∃ k, 1 + X.1 = k * Y.1 ∧ X.2 = k * Y.2 + 1) (q, 1) (t, W) ∧
      p ∣ t + W := by
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨1, .refl, by simpa [Nat.add_comm] using hp⟩
  | @head x y step _ ih =>
    obtain ⟨w, trail, d⟩ := ih
    obtain ⟨k, hk⟩ := hdiv step
    have hxy : 1 + x = k * y := hk.trans (Nat.mul_comm _ _)
    refine ⟨k*w+1, trail.tail ⟨step,k,hxy,rfl⟩, ?_⟩
    have heq : x + (k*w+1) = k * (y+w) := by nlinarith
    rw [heq]
    exact d.mul_left k

/- The seed cofactor and the path transfer can be represented by any
positive binary sums in their residue classes, with repetitions allowed. -/
theorem sparse_seed {p e a t m W i j : ℕ} (he : 0 < e) (hp : 0 < p)
    (hs : 1 + p = 2 ^ e) (hseed : 2 ^ a + 1 = m * t) (hpath : p ∣ t + W)
    (f : Fin i → ℕ) (g : Fin j → ℕ)
    (hf : m ≡ ∑ z, 2 ^ f z [MOD p]) (hg : W ≡ ∑ z, 2 ^ g z [MOD p]) :
    e ≤ 2 + i * j := by
  let v : Fin 2 ⊕ (Fin i × Fin j) → ℕ :=
    Sum.elim (fun z => if z = 0 then a else 0) (fun z => f z.1 + g z.2)
  have hprod : (∑ z, 2 ^ f z) * (∑ z, 2 ^ g z) =
      ∑ z : Fin i × Fin j, 2 ^ (f z.1 + g z.2) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    simp only [Finset.mul_sum, pow_add]
  have hsum : ∑ z, 2 ^ v z = (2 ^ a + 1) + (∑ z, 2 ^ f z) * (∑ z, 2 ^ g z) := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two, hprod]
    simp [v]
  have hz : p ∣ (2 ^ a + 1) + m * W := by
    rw [hseed, ← Nat.mul_add]
    exact hpath.mul_left m
  have hd : p ∣ ∑ z, 2 ^ v z := by
    rw [hsum, ← Nat.modEq_zero_iff_dvd]
    exact ((hf.mul hg).add_left (2 ^ a + 1)).symm.trans (Nat.modEq_zero_iff_dvd.mpr hz)
  simpa using mersenne_weight he hp hs v hd

/-- For d ≤ 2^L, every positive binary return exponent n exceeds e²/L. -/
theorem quadratic_period {p e d n L : ℕ} (he : 0 < e) (hd : 1 < d) (hodd : Odd d)
    (hs : 1 + p = 2 ^ e * d) (hn : 0 < n) (hper : 2 ^ n ≡ 1 [MOD p])
    (hsize : d ≤ 2 ^ L) : e ^ 2 < L * n := by
  have gap := period_gap he hd hodd hs hn hper
  have hp : 1 < 2^e := Nat.one_lt_two_pow he.ne'
  have hlt : 2^e < p := by nlinarith [Nat.mul_le_mul_left (2^e) hd]
  have hi : 2^e < 2^(L*(n/e)) := by
    rw [pow_mul]
    exact hlt.trans_le (((Nat.le_add_right p _).trans gap).trans (Nat.pow_le_pow_left hsize _))
  have hidx : e < L*(n/e) := by
    by_contra! bad
    exact hi.not_ge (Nat.pow_le_pow_right (by decide) bad)
  have hmul := Nat.mul_lt_mul_of_pos_right hidx he
  have hremaining := Nat.mul_le_mul_left L (Nat.div_mul_le_self n e)
  simpa [pow_two, Nat.mul_assoc] using hmul.trans_le (by simpa [Nat.mul_assoc] using hremaining)

/-- Along a unary path of length l with dyadic multipliers, the path
correction needs at most l+1 powers of two, irrespective of their sizes. -/
theorem dyadic_path_expansion {p : ℕ} (x h : ℕ → ℕ) (start : p ∣ 1 + x 0)
    (l : ℕ) (path : ∀ k < l, 1 + x (k+1) = 2 ^ h k * x k) :
    ∃ v : Fin (l+1) → ℕ, p ∣ x l + ∑ j, 2 ^ v j := by
  induction l with
  | zero => exact ⟨fun _ => 0, by simpa [Nat.add_comm] using start⟩
  | succ l ih =>
    obtain ⟨v, dv⟩ := ih (fun k hk => path k (by omega))
    let w : Fin (l+2) → ℕ := Fin.cons 0 (fun j => h l + v j)
    have step := path l (by omega)
    have sumw : ∑ j, 2 ^ w j = 1 + 2 ^ h l * ∑ j, 2 ^ v j := by
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp [w, pow_add]
    refine ⟨w, ?_⟩
    rw [sumw, show x (l+1) + (1+2^h l * ∑ j, 2^v j) =
      2^h l * (x l + ∑ j, 2^v j) by nlinarith]
    exact dv.mul_left _

/-- For a Mersenne child, even a very large seed cofactor with i binary
terms forces e ≤ 2+i(l+1) along l dyadic unary steps. -/
theorem dyadic_seed_bound {p e a m i l : ℕ} (he : 0 < e) (hp : 0 < p)
    (hs : 1 + p = 2 ^ e) (x h : ℕ → ℕ) (start : p ∣ 1 + x 0)
    (path : ∀ k < l, 1 + x (k+1) = 2 ^ h k * x k) (seed : 2^a+1 = m*x l)
    (f : Fin i → ℕ) (hf : m ≡ ∑ j, 2 ^ f j [MOD p]) :
    e ≤ 2 + i*(l+1) := by
  obtain ⟨v, dv⟩ := dyadic_path_expansion x h start l path
  exact sparse_seed he hp hs seed dv f v hf (Nat.ModEq.refl _)

/-- For a Mersenne leaf, bound the other child or the product of the binary
representation lengths of the seed cofactor and the unary path correction modulo the leaf. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
      let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
      ∀ t ∈ S, t ∣ 2 ^ a + 1 → ∀ q ∈ S, Relation.ReflTransGen sole t q →
        q < 2 ^ a + 1 →
        ∀ p ∈ S, ∀ r ∈ S, p ≠ r → edge q p → edge q r →
          ∀ e : ℕ, 3 ≤ e → 1 + p = 2 ^ e → e + S.card ≤ a + 2 →
            let reverseStep := fun Y X : ℕ × ℕ =>
              sole X.1 Y.1 ∧ ∃ k, 1 + X.1 = k * Y.1 ∧ X.2 = k * Y.2 + 1
            ∀ W : ℕ, Relation.ReflTransGen reverseStep (q, 1) (t, W) →
            ∀ m : ℕ, 2 ^ a + 1 = m * t →
              r ≤ B ∨ ∃ i j : ℕ, ∃ f : Fin i → ℕ, ∃ g : Fin j → ℕ,
                i * j ≤ B ∧ (m ≡ ∑ z, 2 ^ f z [MOD p]) ∧ (W ≡ ∑ z, 2 ^ g z [MOD p])

/-- For a non-Mersenne leaf, bound the other child or the quotient of a
positive binary return exponent by the dyadic exponent of the leaf shift. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
      let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
      ∀ t ∈ S, t ∣ 2 ^ a + 1 → ∀ q ∈ S, Relation.ReflTransGen sole t q →
        q < 2 ^ a + 1 →
        ∀ p ∈ S, ∀ r ∈ S, p ≠ r → edge q p → edge q r →
          ∀ e d : ℕ, 3 ≤ e → Odd d → d ∣ c → 1 < d → 1 + p = 2 ^ e * d →
            e + S.card ≤ a + 2 →
            r ≤ B ∨ ∃ n : ℕ, 0 < n ∧ n / e ≤ B ∧ 2 ^ n ≡ 1 [MOD p]

/-- Both requirements follow from the original bound. Small leaves give
short residue expansions directly and Fermat supplies a binary return. -/
theorem converse (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3_H3_R2.H2) : H1 ∧ H2 := by
  constructor
  · intro c hc pow
    obtain ⟨B, bd⟩ := h c hc pow
    refine ⟨max B (B*B), ?_⟩
    intro a S b u ha card sub ps bal edge sole t ts seed q qs path qlt p pp r rr ne ep er e he hs budget rev W _ m _
    have leaf := bd a S ha card sub ps bal t ts seed q qs path qlt p pp r rr ne ep er e 1 he
      (by decide) (one_dvd _) (by simpa using hs) budget
    rcases le_total r p with hr | hp
    · exact Or.inl ((by simpa [min_eq_right hr] using leaf : r ≤ B).trans (le_max_left _ _))
    · have hpb : p ≤ B := by simpa [min_eq_left hp] using leaf
      have hpos := (ps p pp).1.pos
      refine Or.inr ⟨m%p,W%p,fun _ => 0,fun _ => 0,?_,?_,?_⟩
      · exact (Nat.mul_le_mul ((Nat.mod_lt _ hpos).le.trans hpb)
          ((Nat.mod_lt _ hpos).le.trans hpb)).trans (le_max_right _ _)
      · simp [Nat.ModEq]
      · simp [Nat.ModEq]
  · intro c hc pow
    obtain ⟨B, bd⟩ := h c hc pow
    refine ⟨B, ?_⟩
    intro a S b u ha card sub ps bal edge sole t ts seed q qs path qlt p pp r rr ne ep er e d he odd dc _ hs budget
    have leaf := bd a S ha card sub ps bal t ts seed q qs path qlt p pp r rr ne ep er e d he odd dc hs budget
    rcases le_total r p with hr | hp
    · exact Or.inl (by simpa [min_eq_right hr] using leaf)
    · have hpb : p ≤ B := by simpa [min_eq_left hp] using leaf
      have lower : 3 ≤ p := (Finset.mem_Icc.mp (sub pp)).1
      have cop := (Nat.coprime_primes Nat.prime_two (ps p pp).1).mpr (by omega)
      exact Or.inr ⟨p-1,by omega,(Nat.div_le_self _ _).trans (by omega),
        Nat.ModEq.pow_card_sub_one_eq_one (ps p pp).1 cop⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3_H3_R2.H2 := by
  intro pure mixed c hc powerful
  obtain ⟨K, hK⟩ := pure c hc powerful
  obtain ⟨J, hJ⟩ := mixed c hc powerful
  refine ⟨max (max K J) (max (2^(2+K)) (c^J)), ?_⟩
  intro a S b u ha card sub ps bal edge sole t ts seed q qs path qlt p pp r rr ne ep er e d he odd dc hs budget
  have hpos := (ps p pp).1.pos
  by_cases hd : d = 1
  · subst d
    rw [Nat.mul_one] at hs
    obtain ⟨W, trail, dw⟩ := path_transfer (sole := sole) (fun h => h.1.2) path ep.2
    obtain ⟨m, hm⟩ := (show t ∣ 2^a+1 from seed)
    have hm' : 2 ^ a + 1 = m*t := hm.trans (Nat.mul_comm _ _)
    rcases hK a S ha card sub ps bal t ts seed q qs path qlt p pp r rr ne ep er e he hs budget
        W trail m hm' with hr | ⟨i,j,f,g,hij,hf,hg⟩
    · exact (min_le_right p r).trans (by omega)
    · have bound := sparse_seed (by omega : 0 < e) hpos hs hm' dw f g hf hg
      have htwo : 2^e ≤ 2^(2+K) := Nat.pow_le_pow_right (by decide) (by omega)
      exact (min_le_left p r).trans (by omega)
  · have one : 1 < d := by obtain ⟨v,hv⟩ := odd; omega
    rcases hJ a S ha card sub ps bal t ts seed q qs path qlt p pp r rr ne ep er e d he odd dc one hs budget with hr | ⟨n,hn,hk,hper⟩
    · exact (min_le_right p r).trans (by omega)
    · have gap := period_gap (by omega : 0 < e) one odd hs hn hper
      have cpos : 0 < c := by obtain ⟨v,hv⟩ := hc; omega
      have hpow : d^(n/e) ≤ c^J :=
        (Nat.pow_le_pow_left (Nat.le_of_dvd cpos dc) _).trans
          (Nat.pow_le_pow_right cpos hk)
      exact (min_le_left p r).trans (((Nat.le_add_right p _).trans gap).trans
        (hpow.trans ((le_max_right _ _).trans (le_max_right _ _))))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3_H3_R2_H2_R1
