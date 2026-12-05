import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2

/-!
For r fixed, a supplier p at level k lies in the single class
(p % r)^(r^k) modulo r^(k+1). In the class -1 its successor is
divisible by r^(k+1), and its supplying exponent is odd. Split off
this class, discard p ≤ r² by the logarithmic valuation bound, and
fix the bounded initial segment of repeated primes already above the
rational product threshold. Only finitely many such segments can be
needed, by the well-quasi-order on finite tuples of natural numbers.
-/
-- Credit: @gui-daniel
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R1

/-- At fixed length the products below a threshold have a largest value, if any. -/
lemma gap (j : ℕ) (t : ℚ) : ∃ g : ℚ, g < t ∧ ∀ S : Finset ℕ,
    S.card = j → (∀ z ∈ S, 0 < z) →
    (∏ z ∈ S, (1 + 5 / (z : ℚ))) < t → (∏ z ∈ S, (1 + 5 / (z : ℚ))) ≤ g := by
  classical
  let f (x : Fin j → ℕ) : ℚᵒᵈ := OrderDual.toDual (∏ i, (1 + 5 / ((x i : ℚ)+1)))
  have mono : Monotone f := by
    intro x y h
    change (∏ i, (1 + 5 / ((y i : ℚ)+1))) ≤ ∏ i, (1 + 5 / ((x i : ℚ)+1))
    apply Finset.prod_le_prod
    · intro i _; positivity
    · intro i _
      apply add_le_add_right
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast Nat.succ_le_succ (h i))
  have all : (Set.univ : Set (Fin j → ℕ)).IsPWO := Set.isPWO_univ_iff.mpr inferInstance
  have rang : (Set.range f).IsPWO := by simpa using all.image_of_monotone mono
  let W := Set.range f ∩ {y : ℚᵒᵈ | OrderDual.ofDual y < t}
  have wf : W.IsWF := (rang.mono Set.inter_subset_left).isWF
  have mem (S : Finset ℕ) (hc : S.card = j) (pos : ∀ z ∈ S, 0 < z)
      (ht : (∏ z ∈ S, (1 + 5 / (z : ℚ))) < t) :
      OrderDual.toDual (∏ z ∈ S, (1 + 5 / (z : ℚ))) ∈ W := by
    refine ⟨?_, ht⟩
    let e : Fin j ≃ S := (Fintype.equivFinOfCardEq (by simpa using hc)).symm
    refine ⟨fun i => (e i).val - 1, ?_⟩
    change (∏ i, (1 + 5 / ((((e i).val - 1 : ℕ) : ℚ) + 1))) = ∏ z ∈ S, (1 + 5 / (z : ℚ))
    have wh (i : Fin j) : ((((e i).val - 1 : ℕ) : ℚ) + 1) = ((e i).val : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel (pos (e i).val (e i).property)
    simp_rw [wh]
    exact (Fintype.prod_equiv e _ (fun z : S => 1+5/(z.val : ℚ)) (fun _ => rfl)).trans (Finset.prod_coe_sort S (fun z : ℕ => 1+5/(z : ℚ)))
  by_cases hn : W.Nonempty
  · exact ⟨OrderDual.ofDual (wf.min hn), (wf.min_mem hn).2, fun S hc hp ht => wf.min_le hn (mem S hc hp ht)⟩
  · exact ⟨t-1, by linarith, fun S hc hp ht => (hn ⟨_,mem S hc hp ht⟩).elim⟩


lemma odd_den (S : Finset ℕ) (h : ∀ z ∈ S, Odd z) :
    ∃ a b : ℕ, Odd b ∧ (∏ z ∈ S, (1 + 5 / (z : ℚ))) * b = a := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, 1, by decide, by simp⟩
  | @insert p S hp ih =>
    obtain ⟨a,b,ob,eq⟩ := ih (fun z hz => h z (Finset.mem_insert_of_mem hz))
    have op := h p (Finset.mem_insert_self _ _)
    have p0 : (p : ℚ) ≠ 0 := by exact_mod_cast op.pos.ne'
    refine ⟨(p+5)*a,p*b,op.mul ob, ?_⟩
    rw [Finset.prod_insert hp, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, ← eq]
    field_simp

lemma product_ne (S : Finset ℕ) (h : ∀ z ∈ S, Odd z) :
    (∏ z ∈ S, (1 + 5 / (z : ℚ))) ≠ 2501 / 2500 := by
  obtain ⟨a,b,ob,eq⟩ := odd_den S h
  intro same
  rw [same] at eq
  have he : 2500*a = 2501*b := by exact_mod_cast (show (2500:ℚ)*a = 2501*b by linarith)
  obtain ⟨v,hv⟩ := ob
  omega

lemma cutoff_of_gap {j : ℕ} {t g : ℚ} (hg : g < t)
    (hgap : ∀ S : Finset ℕ, S.card = j → (∀ z ∈ S, 0 < z) →
      (∏ z ∈ S, (1 + 5 / (z : ℚ))) < t → (∏ z ∈ S, (1 + 5 / (z : ℚ))) ≤ g) :
    ∃ C : ℕ, ∀ S : Finset ℕ, ∀ p ∈ S, (S.erase p).card = j →
      (∀ z ∈ S, 0 < z) → t < (∏ z ∈ S, (1 + 5 / (z : ℚ))) →
      (∏ z ∈ S.erase p, (1 + 5 / (z : ℚ))) < t → p ≤ C := by
  obtain ⟨C,hC⟩ := exists_nat_gt (5*g/(t-g))
  refine ⟨C, ?_⟩
  intro S p hp hj pos hi lo
  let v := ∏ z ∈ S.erase p, (1 + 5 / (z : ℚ))
  have hv : v ≤ g := hgap _ hj (fun z hz => pos z (Finset.mem_of_mem_erase hz)) lo
  have he : (1+5/(p : ℚ))*v = _ := Finset.mul_prod_erase S (fun z => 1+5/(z:ℚ)) hp
  rw [← he] at hi
  have pp : 0 < (p : ℚ) := by exact_mod_cast pos p hp
  have hi' := hi.trans_le (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 1+5/(p : ℚ)))
  have a : t*(p:ℚ) < ((1+5/(p:ℚ))*g)*p := mul_lt_mul_of_pos_right hi' pp
  field_simp at a
  have b : (p:ℚ) < 5*g/(t-g) := (lt_div_iff₀ (sub_pos.mpr hg)).mpr (by nlinarith)
  exact_mod_cast (b.trans hC).le


/-- Above a uniform cutoff, removing one factor preserves the strict product inequality. -/
lemma retain (N : ℕ) : ∃ C : ℕ, ∀ S : Finset ℕ, S.card ≤ N → (∀ z ∈ S, Odd z) →
    (2501/2500 : ℚ) < (∏ z ∈ S, (1 + 5 / (z : ℚ))) → ∀ p ∈ S, C < p →
    (2501/2500 : ℚ) < (∏ z ∈ S.erase p, (1 + 5 / (z : ℚ))) := by
  classical
  let t : ℚ := 2501/2500
  have ex (j : ℕ) := (gap j t).elim fun _ h => cutoff_of_gap h.1 h.2
  choose C hC using ex
  refine ⟨(Finset.range (N+1)).sup C, ?_⟩
  intro S hc odds hi p hp large
  have he : (S.erase p).card ≤ N := (Finset.card_le_card (Finset.erase_subset p S)).trans hc
  have le : C (S.erase p).card ≤ (Finset.range (N+1)).sup C :=
    Finset.le_sup (Finset.mem_range.mpr (by omega))
  have ne := product_ne (S.erase p) (fun z hz => odds z (Finset.mem_of_mem_erase hz))
  by_contra! small
  have bound := hC (S.erase p).card S p hp rfl (fun z hz => (odds z hz).pos) hi (lt_of_le_of_ne small ne)
  omega


/-- Every admissible set has a uniformly bounded initial segment already above the threshold. -/
lemma core (N : ℕ) : ∃ C : ℕ, 250100 ≤ C ∧ ∀ S : Finset ℕ, S.card ≤ N →
    (∀ z ∈ S, Odd z) → (2501/2500 : ℚ) < (∏ z ∈ S, (1 + 5 / (z : ℚ))) →
    (2501/2500 : ℚ) < (∏ z ∈ S.filter (· ≤ C), (1 + 5 / (z : ℚ))) := by
  classical
  obtain ⟨D, hd⟩ := retain N
  let C := max D 250100
  refine ⟨C, le_max_right _ _, ?_⟩
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hc odds hi
    by_cases all : ∀ p ∈ S, p ≤ C
    · simpa only [Finset.filter_true_of_mem all] using hi
    push Not at all
    obtain ⟨p,hp,big⟩ := all
    have removed := hd S hc odds hi p hp (lt_of_le_of_lt (le_max_left _ _) big)
    have hsmall := ih (S.erase p) (Finset.erase_ssubset hp)
      ((Finset.card_le_card (Finset.erase_subset p S)).trans hc)
      (fun z hz => odds z (Finset.mem_of_mem_erase hz)) removed
    have eq : (S.erase p).filter (· ≤ C) = S.filter (· ≤ C) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_erase]
      grind
    rwa [eq] at hsmall



/-- A deep Fermat congruence makes the base a fixed point of the iterated power map. -/
lemma fixed {r p k : ℕ} [hr : Fact r.Prime] (hp : 1 < p)
    (hv : k < padicValNat r (p^(r-1)-1)) :
    p ≡ p^(r^k) [MOD r^(k+1)] := by
  have hr1 := hr.out.one_lt
  have he : 0 < r-1 := by omega
  have hbase : 1 < p^(r-1) := Nat.one_lt_pow (by omega) hp
  have hdiv := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hbase)).2 hv
  have hpow : 1 ≡ p^(r-1) [MOD r^(k+1)] := (Nat.modEq_iff_dvd' hbase.le).2 hdiv
  obtain ⟨j,hj⟩ := Nat.sub_one_dvd_pow_sub_one r k
  have hpos := pow_pos hr.out.pos k
  have heq : r^k = (r-1)*j+1 := by omega
  simpa only [heq, pow_succ, pow_mul, one_pow, one_mul] using (hpow.pow j).mul_right p

/-- The lift is determined by the residue of the base modulo r. -/
lemma lift {r p k : ℕ} [hr : Fact r.Prime] (hr2 : r ≠ 2) (hp : 1 < p)
    (hcop : ¬r ∣ p) (hv : k < padicValNat r (p^(r-1)-1)) :
    p ≡ (p % r)^(r^k) [MOD r^(k+1)] := by
  apply (fixed hp hv).trans
  by_cases eq : p % r = p
  · rw [eq]
  have hlt : p % r < p := lt_of_le_of_ne (Nat.mod_le _ _) eq
  have hd : r ∣ p-p%r := (Nat.modEq_iff_dvd' hlt.le).mp (Nat.mod_modEq p r)
  have hk := pow_ne_zero k hr.out.ne_zero
  have hn := Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left hlt hk)
  apply Nat.ModEq.symm
  apply (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hlt.le _)).2
  apply (padicValNat_dvd_iff_le hn).2
  rw [padicValNat.pow_sub_pow (hr.out.odd_of_ne_two hr2) hlt hd hcop hk,
    padicValNat.pow, padicValNat.self hr.out.one_lt, mul_one]
  have := one_le_padicValNat_of_dvd (Nat.sub_ne_zero_of_lt hlt) hd
  omega

/-- At residue minus one the lift reduces to divisibility of the successor. -/
lemma negative {r p k : ℕ} [hr : Fact r.Prime] (hr2 : r ≠ 2) (hp : 1 < p)
    (hcop : ¬r ∣ p) (hneg : r ∣ p+1) (hv : k < padicValNat r (p^(r-1)-1)) :
    r^(k+1) ∣ p+1 := by
  have hodd := hr.out.odd_of_ne_two hr2
  have h := padicValNat.pow_add_pow hodd hneg hcop (hodd.pow (n := k))
  simp only [one_pow, padicValNat.pow, padicValNat.self hr.out.one_lt, mul_one] at h
  have h1 := one_le_padicValNat_of_dvd (by omega : p+1 ≠ 0) hneg
  have hd : r^(k+1) ∣ p^(r^k)+1 := (padicValNat_dvd_iff_le (by omega)).2 (by omega)
  exact (((fixed hp hv).add_right 1).dvd_iff (dvd_refl _)).mpr hd

/-- Assemble the bounds after ignoring small bases and discarding residues zero and one. -/
lemma bounded {r A C : ℕ} [hr : Fact r.Prime] (hr2 : 2 < r)
    (K e : ℕ → ℕ) (T : Finset ℕ) (hc : T.card ≤ 20)
    (suppliers : ∀ p ∈ T, p.Prime ∧ p ≠ r ∧ r ∣ p^(e p)+1)
    (lin : ∀ p ∈ T, max (r^2) C < p → r ∣ p+1 → ¬ r^(A+1) ∣ p+1)
    (other : ∀ b, 2 ≤ b → b+1 < r → ∀ p ∈ T, max (r^2) C < p → p % r = b →
      ¬ p ≡ b^(r^(K b)) [MOD r^(K b + 1)]) :
    (∑ p ∈ T, padicValNat r (p^(r-1)-1)) ≤
      20 * (Nat.log r ((max (r^2) C)^(r-1)) + A + (Finset.range r).sup K) := by
  let M := Nat.log r ((max (r^2) C)^(r-1)) + A + (Finset.range r).sup K
  have each : ∀ p ∈ T, padicValNat r (p^(r-1)-1) ≤ M := by
    intro p hp
    obtain ⟨prime, ne, detect⟩ := suppliers p hp
    have cop : ¬ r ∣ p := fun h => ne ((Nat.prime_dvd_prime_iff_eq hr.out prime).1 h).symm
    by_cases small : p ≤ max (r^2) C
    · have h := Nat.pow_le_pow_left small (r-1)
      have ht : p^(r-1)-1 ≤ (max (r^2) C)^(r-1) := (Nat.sub_le _ _).trans h
      have hh := (padicValNat_le_nat_log (p := r) (p^(r-1)-1)).trans (Nat.log_mono_right ht)
      dsimp [M]; omega
    by_cases neg : r ∣ p+1
    · have hh : padicValNat r (p^(r-1)-1) ≤ A := by
        by_contra! hv
        exact lin p hp (by omega) neg (negative (by omega) prime.one_lt cop neg hv)
      dsimp [M]; omega
    have hb := Nat.mod_lt p hr.out.pos
    have hzero : p%r ≠ 0 := fun h => cop (Nat.dvd_of_mod_eq_zero h)
    have hone : p%r ≠ 1 := by
      intro h
      have hmod := Nat.mod_modEq p r
      rw [h] at hmod
      have he := ((hmod.pow (e p)).add_right 1).dvd_iff (dvd_refl _)
      have hd : r ∣ 2 := by simpa using he.mpr detect
      exact (not_le_of_gt hr2) (Nat.le_of_dvd (by decide) hd)
    have hlast : p%r+1 ≠ r := by
      intro h
      apply neg
      exact (((Nat.mod_modEq p r).add_right 1).dvd_iff (dvd_refl _)).mp (by rw [h])
    have hkb : K (p%r) ≤ (Finset.range r).sup K := Finset.le_sup (Finset.mem_range.mpr hb)
    have hh : padicValNat r (p^(r-1)-1) ≤ K (p%r) := by
      by_contra! hv
      exact other (p%r) (by omega) (by omega) p hp (by omega) rfl
        (lift (by omega) prime.one_lt cop hv)
    dsimp [M]; omega
  exact (Finset.sum_le_card_nsmul T _ M each).trans (Nat.mul_le_mul_right M hc)

lemma supplier_odd {p r e : ℕ} (hr : 2 < r) (h : r ∣ p+1) (hd : r ∣ p^e+1) : Odd e := by
  have hp : (p : ZMod r) + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (p+1) r).2 h
  have hp' : (p : ZMod r) = -1 := eq_neg_of_add_eq_zero_left hp
  have he : (p : ZMod r)^e + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (p^e+1) r).2 hd
  by_contra hn
  have ev := Nat.not_odd_iff_even.mp hn
  rw [hp', ev.neg_one_pow] at he
  have dv : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).1 (by simpa only [Nat.cast_ofNat, one_add_one_eq_two] using he)
  exact (not_le_of_gt hr) (Nat.le_of_dvd (by decide) dv)

lemma supplier_three {r p e : ℕ} (rp : r.Prime) (hr2 : 2 < r) (prime : p.Prime)
    (large : 128 ≤ p) (odd : Odd (e % (r-1))) (ev : p % 3 = 2 → Even e) :
    p % 3 = 1 ∧ Odd e := by
  have parity := Nat.mod_mod_of_dvd e (rp.even_sub_one hr2.ne').two_dvd
  have oddp : Odd e := by simpa only [Nat.odd_iff, parity] using odd
  have nz : p % 3 ≠ 0 := by
    intro h
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have n2 : p % 3 ≠ 2 := fun h => Nat.not_odd_iff_even.mpr (ev h) oddp
  exact ⟨by omega, oddp⟩

/-- Exclude one progression of large repeated primes with odd supplying exponent. -/
def H1 : Prop :=
  ∀ r : ℕ, r < 250100 → ∀ U : Finset ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    ((∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ r ∧ r ^ 2 ∣ p ^ n.factorization p + 1) ∨
      (∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ≠ q ∧ p ≠ 2 ∧ p ≠ r ∧ q ≠ 2 ∧ q ≠ r ∧
        r ∣ p ^ n.factorization p + 1 ∧ r ∣ q ^ n.factorization q + 1)) →
    U ⊆ S → r ∈ U → 2501/2500 < ∏ z ∈ U, (1 + 5 / (z : ℚ)) →
    ∀ p ∈ S, (∀ z ∈ U, z < p) → r^2 < p → p % 3 = 1 → Odd (n.factorization p) → ¬ r^(K+1) ∣ p+1

/-- Exclude one explicit progression at a depth depending on the fixed residue b. -/
def H2 : Prop :=
  ∀ r : ℕ, r < 250100 → ∀ U : Finset ℕ, ∀ b : ℕ, ∃ K : ℕ, ∀ n : ℕ, 2 ≤ b → b+1 < r → Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    ((∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ r ∧ r ^ 2 ∣ p ^ n.factorization p + 1) ∨
      (∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ≠ q ∧ p ≠ 2 ∧ p ≠ r ∧ q ≠ 2 ∧ q ≠ r ∧
        r ∣ p ^ n.factorization p + 1 ∧ r ∣ q ^ n.factorization q + 1)) →
    U ⊆ S → r ∈ U → 2501/2500 < ∏ z ∈ U, (1 + 5 / (z : ℚ)) →
    ∀ p ∈ S, (∀ z ∈ U, z < p) → r^2 < p → p % r = b → r ∣ b^(n.factorization p % (r-1))+1 →
      ¬ p ≡ b^(r^K) [MOD r^(K+1)]

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2.H2 := by
  classical
  intro hneg hroot r hr
  obtain ⟨C, hc0, hcore⟩ := core 20
  choose A hA using hneg r hr
  choose K hK using fun u : Finset ℕ × ℕ => hroot r hr u.1 u.2
  let B (U : Finset ℕ) := 20 * (Nat.log r ((max (r^2) C)^(r-1)) + A U +
    (Finset.range r).sup (fun b => K (U,b)))
  let F := (Finset.range (C+1)).powerset
  refine ⟨F.sup B, ?_⟩
  intro n hn hns S hS hadm hu h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h991 h1783 h48 ht hc hrS hno hs
  let T := (n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ r ∧
    r ∣ p ^ (n.factorization p % (r-1)) + 1).filter (· ∈ S)
  have spec (p) (hp : p ∈ T) := Finset.mem_filter.mp hp
  have sub : T ⊆ S := fun p hp => (spec p hp).2
  have facts (p) (hp : p ∈ T) := Finset.mem_filter.mp (spec p hp).1
  let : Fact r.Prime := ⟨((hS r).mp hrS).1⟩
  have hr2 : 2 < r := lt_of_lt_of_le (by decide : 2 < 128) (hadm r hrS).1
  let U := S.filter (· ≤ C)
  have Usub : U ⊆ S := Finset.filter_subset _ _
  have Ubound (z) (hz : z ∈ U) : z ≤ C := (Finset.mem_filter.mp hz).2
  have Uin : U ∈ F := Finset.mem_powerset.mpr fun z hz => Finset.mem_range.mpr (Nat.lt_succ_of_le (Ubound z hz))
  have rU : r ∈ U := Finset.mem_filter.mpr ⟨hrS, hr.le.trans hc0⟩
  have odds (z) (hz : z ∈ S) := (((hS z).mp hz).1).odd_of_ne_two ((hS z).mp hz).2.1
  have Uh := hcore S hc odds ht
  apply le_trans ?_ (Finset.le_sup (f := B) Uin)
  apply bounded (A := A U) (C := C) hr2 (fun b => K (U,b)) (fun p => n.factorization p % (r-1)) T
    ((Finset.card_le_card sub).trans hc)
  · intro p hp
    exact ⟨((hS p).mp (sub hp)).1, (facts p hp).2.2⟩
  · intro p hp big neg
    have prime := ((hS p).mp (sub hp)).1
    have rp := ((hS r).mp hrS).1
    have odd := supplier_odd hr2 neg (facts p hp).2.2.2
    have ev := (hN S (by rfl) (fun z hz => ⟨((hS z).mp hz).1, hadm z hz⟩) hu).2
    obtain ⟨res, oddp⟩ := supplier_three rp hr2 prime (hadm p (sub hp)).1 odd (ev p (sub hp))
    exact hA U n hn hns S hS hadm hu h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h991 h1783 h48 ht hc hrS hno hs Usub rU Uh p (sub hp)
      (fun z hz => (Ubound z hz).trans_lt ((le_max_right _ _).trans_lt big))
      ((le_max_left _ _).trans_lt big) res oddp
  · intro b blo bhi p hp big res
    apply hK (U,b) n blo bhi hn hns S hS hadm hu h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h991 h1783 h48 ht hc hrS hno hs Usub rU Uh p (sub hp)
      (fun z hz => (Ubound z hz).trans_lt ((le_max_right _ _).trans_lt big))
      ((le_max_left _ _).trans_lt big) res
    have eqb : b ≡ p [MOD r] := res ▸ Nat.mod_modEq p r
    exact (((eqb.pow _).add_right 1).dvd_iff (dvd_refl _)).mpr (facts p hp).2.2.2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R1
