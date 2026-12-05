import OMAStatements.S_oeis_a275391

namespace NB48A275391

open scoped BigOperators

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
instance : Fact (Nat.Prime 251003) := ⟨by norm_num⟩

def mpow (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, e =>
    let r := mpow a f (e / 2)
    if e % 2 = 0 then (r * r) % 251003 else (r * r * a) % 251003

lemma mpow_cast (a f e : ℕ) (he : e < 2 ^ f) :
    (mpow a f e : ZMod 251003) = (a : ZMod 251003) ^ e := by
  induction f generalizing e with
  | zero =>
    have hz : e = 0 := by
      norm_num at he
      omega
    subst e
    simp [mpow]
  | succ f ih =>
    have hdiv : e / 2 < 2 ^ f := by
      rw [pow_succ] at he
      omega
    have h := ih (e / 2) hdiv
    by_cases hm : e % 2 = 0
    · have heq : e / 2 + e / 2 = e := by omega
      simp only [mpow, hm, if_true, ZMod.natCast_mod, Nat.cast_mul, h]
      rw [← pow_add, heq]
    · have heq : e / 2 + e / 2 + 1 = e := by omega
      simp only [mpow, hm, if_false, ZMod.natCast_mod, Nat.cast_mul, h]
      rw [← pow_add, ← pow_succ, heq]

def good (k : ℕ) : Bool :=
  k.primeFactorsList.all (fun q =>
    decide (mpow q 23 (k * k.primeFactorsList.count q + 1) % 251003 ≠ 1))

lemma good_excludes (k q : ℕ) (hq : q ∈ k.primeFactors)
    (hE : k * k.factorization q + 1 < 2 ^ 23) (hg : good k = true)
    (hp : (q : ZMod 251003) ^ (k * k.factorization q + 1) = 1) : False := by
  have hmem : q ∈ k.primeFactorsList := by
    exact Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hq
  have ht : decide (mpow q 23 (k * k.primeFactorsList.count q + 1) % 251003 ≠ 1) = true := by
    unfold good at hg
    exact List.all_eq_true.mp hg q hmem
  have hne := of_decide_eq_true ht
  rw [Nat.primeFactorsList_count_eq] at hne
  have hc : (mpow q 23 (k * k.factorization q + 1) : ZMod 251003) = 1 :=
    (mpow_cast _ _ _ hE).trans hp
  apply hne
  have h := (ZMod.natCast_eq_natCast_iff' (mpow q 23 (k * k.factorization q + 1)) 1 251003).mp hc
  simpa using h

def rootsNat : Finset ℕ :=
  {1, 5935, 7566, 15672, 16981, 17289, 23760, 25327, 31853, 35052,
   35290, 35607, 36011, 36515, 36918, 42296, 44751, 47867, 48086, 50012,
   53235, 59483, 63052, 76343, 81813, 83805, 89001, 89899, 92786, 94305,
   100936, 105271, 106739, 108793, 109648, 110623, 115329, 120353, 120971,
   121387, 121732, 129271, 129616, 130032, 130650, 135674, 140380, 141355,
   142210, 144264, 145732, 150067, 156698, 158217, 161104, 162002, 167198,
   169190, 174660, 187951, 191520, 197768, 200991, 202917, 203136, 206252,
   208707, 214085, 214488, 214992, 215396, 215713, 215951, 219150, 225676,
   227243, 233714, 234022, 235331, 243437, 245068, 251002}

def rootsField : Finset (ZMod 251003) := rootsNat.image (fun r : ℕ => (r : ZMod 251003))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_card : rootsField.card = 82 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_valid : ∀ r ∈ rootsNat,
    r < 251003 ∧ (r = 1 ∨ 5935 ≤ r) ∧ mpow r 7 82 % 251003 = 1 := by
  decide +kernel

lemma roots_pow (r : ℕ) (hr : r ∈ rootsNat) : (r : ZMod 251003) ^ 82 = 1 := by
  rw [← mpow_cast r 7 82 (by decide)]
  apply (ZMod.natCast_eq_natCast_iff' _ 1 251003).mpr
  simpa using (roots_valid r hr).2.2

lemma roots_complete (q : ℕ) (hq : q < 251003)
    (hp : (q : ZMod 251003) ^ 82 = 1) : q ∈ rootsNat := by
  let f : Polynomial (ZMod 251003) := Polynomial.X ^ 82 - Polynomial.C 1
  have hf : f ≠ 0 := by
    exact Polynomial.X_pow_sub_C_ne_zero (by norm_num) 1
  have hd : f.natDegree = 82 := by
    first | exact Polynomial.natDegree_X_pow_sub_C 1 | dsimp [f]; compute_degree <;> decide
  have hs : rootsField ⊆ f.roots.toFinset := by
    intro x hx
    change x ∈ rootsNat.image (fun r : ℕ => (r : ZMod 251003)) at hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hf).mpr
    simp [f, Polynomial.IsRoot, roots_pow r hr]
  have hc : f.roots.toFinset.card ≤ rootsField.card := by
    rw [roots_card, ← hd]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
  have heq : rootsField = f.roots.toFinset := Finset.eq_of_subset_of_card_le hs hc
  have hm : (q : ZMod 251003) ∈ rootsField := by
    rw [heq]
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hf).mpr
    simp [f, Polynomial.IsRoot, hp]
  change (q : ZMod 251003) ∈ rootsNat.image (fun r : ℕ => (r : ZMod 251003)) at hm
  obtain ⟨r, hr, he⟩ := Finset.mem_image.mp hm
  have h := (ZMod.natCast_eq_natCast_iff' r q 251003).mp he
  rw [Nat.mod_eq_of_lt (roots_valid r hr).1, Nat.mod_eq_of_lt hq] at h
  rwa [← h]

def candidate (e t : ℕ) : ℕ := (3061 * t - 1) / e

def bigOK (e t : ℕ) : Prop :=
  0 < t → (3061 * t - 1) % e = 0 → candidate e t ≤ 251001 → good (candidate e t) = true

instance (e t : ℕ) : Decidable (bigOK e t) := by
  unfold bigOK
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bigCert (e : ℕ) (he : 0 < e) (he' : e ≤ 17) :
    ∀ t : Fin 1395, bigOK e t.val := by
  interval_cases e <;> decide +kernel

def smallOK (r t : ℕ) : Prop :=
  2 ≤ r → 0 < t → r * t ≤ 251001 → good (r * t) = true

instance (r t : ℕ) : Decidable (smallOK r t) := by
  unfold smallOK
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma smallCert : ∀ r ∈ rootsNat, ∀ t : Fin 43, smallOK r t.val := by
  decide +kernel

lemma no_power (k q : ℕ) (hk : 0 < k) (hk' : k ≤ 251001)
    (hq : q ∈ k.primeFactors) (hp : (q : ZMod 251003) ^ (k * k.factorization q + 1) = 1) : False := by
  have hprime := Nat.prime_of_mem_primeFactors hq
  have hdvd := Nat.dvd_of_mem_primeFactors hq
  have hq2 := hprime.two_le
  have hqk : q ≤ k := Nat.le_of_dvd hk hdvd
  let e := k.factorization q
  have he : 0 < e := hprime.factorization_pos_of_dvd (Nat.ne_of_gt hk) hdvd
  have hpbound : q ^ e ≤ k := Nat.le_of_dvd hk (Nat.ordProj_dvd k q)
  have he' : e ≤ 17 := by
    by_contra h
    have h18 : 18 ≤ e := by omega
    have h1 : (2 : ℕ) ^ 18 ≤ 2 ^ e := by gcongr <;> omega
    have h2 : (2 : ℕ) ^ e ≤ q ^ e := by gcongr
    norm_num at h1
    omega
  have hmulbound : k * e ≤ 251001 * 17 := Nat.mul_le_mul hk' he'
  have hE : k * e + 1 < 2 ^ 23 := by
    norm_num at hmulbound ⊢
    omega
  change (q : ZMod 251003) ^ (k * e + 1) = 1 at hp
  by_cases hbig : 3061 ∣ k * e + 1
  · obtain ⟨t, ht⟩ := hbig
    have htp : 0 < t := by omega
    have htb : t < 1395 := by omega
    have hm : 3061 * t - 1 = k * e := by omega
    have hm' : candidate e t = k := by
      unfold candidate
      rw [hm]
      exact Nat.mul_div_cancel k he
    have hmod : (3061 * t - 1) % e = 0 := by rw [hm]; simp
    have hg := bigCert e he he' ⟨t, htb⟩ htp hmod (by rw [hm']; exact hk')
    change good (candidate e t) = true at hg
    rw [hm'] at hg
    exact good_excludes k q hq hE hg hp
  · have hq0 : (q : ZMod 251003) ≠ 0 := by
      intro hz
      have h := (ZMod.natCast_eq_zero_iff q 251003).mp hz
      have hle := Nat.le_of_dvd (by omega : 0 < q) h
      omega
    have hd1 : orderOf (q : ZMod 251003) ∣ 82 * 3061 := by
      exact ZMod.orderOf_dvd_card_sub_one hq0
    have hd2 : orderOf (q : ZMod 251003) ∣ k * e + 1 := orderOf_dvd_of_pow_eq_one hp
    have hnd : ¬ 3061 ∣ orderOf (q : ZMod 251003) := fun h => hbig (dvd_trans h hd2)
    have hc : (orderOf (q : ZMod 251003)).Coprime 3061 :=
      ((by norm_num : Nat.Prime 3061).coprime_iff_not_dvd.mpr hnd).symm
    have hd : orderOf (q : ZMod 251003) ∣ 82 := hc.dvd_of_dvd_mul_right hd1
    have h82 : (q : ZMod 251003) ^ 82 = 1 := by
      obtain ⟨j, hj⟩ := hd
      rw [hj, pow_mul, pow_orderOf_eq_one, one_pow]
    have hqr := roots_complete q (by omega) h82
    have hqbig : 5935 ≤ q := by
      rcases (roots_valid q hqr).2.1 with h | h
      · omega
      · exact h
    obtain ⟨t, ht⟩ := hdvd
    have htp : 0 < t := by
      by_contra h
      have hz : t = 0 := by omega
      simp [hz] at ht
      omega
    have ht' : 5935 * t ≤ q * t := Nat.mul_le_mul_right t hqbig
    have htb : t < 43 := by omega
    have hqt : q * t ≤ 251001 := by rw [← ht]; exact hk'
    have hg := smallCert q hqr ⟨t, htb⟩ hq2 htp hqt
    change good (q * t) = true at hg
    rw [← ht] at hg
    exact good_excludes k q hq hE hg hp

lemma geom (x : ZMod 251003) (m : ℕ) :
    (∑ j ∈ Finset.range m, x ^ j) * (x - 1) = x ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring

lemma sigma_factor (k : ℕ) (hk : 0 < k) :
    ArithmeticFunction.sigma 1 (k ^ k) =
      ∏ q ∈ k.primeFactors, ArithmeticFunction.sigma 1 (q ^ (k * k.factorization q)) := by
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization
      (ArithmeticFunction.sigma 1) ArithmeticFunction.isMultiplicative_sigma
      (pow_ne_zero _ (Nat.ne_of_gt hk))]
  unfold Finsupp.prod
  rw [Nat.support_factorization, Nat.primeFactors_pow k (Nat.ne_of_gt hk)]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id] <;> rfl

lemma no_sigma (k : ℕ) (hk : 0 < k) (hk' : k ≤ 251001)
    (hs : 251003 ∣ ArithmeticFunction.sigma 1 (k ^ k)) : False := by
  have hz := (ZMod.natCast_eq_zero_iff (ArithmeticFunction.sigma 1 (k ^ k)) 251003).mpr hs
  rw [sigma_factor k hk, Nat.cast_prod] at hz
  obtain ⟨q, hq, hqz⟩ := Finset.prod_eq_zero_iff.mp hz
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hq),
      Nat.cast_sum] at hqz
  simp only [Nat.cast_pow] at hqz
  have hh := geom (q : ZMod 251003) (k * k.factorization q + 1)
  rw [hqz, zero_mul] at hh
  exact no_power k q hk hk' hq (sub_eq_zero.mp hh.symm)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma witness_dvd : 251003 ∣ ArithmeticFunction.sigma 1 (263245 ^ 263245) := by
  apply (ZMod.natCast_eq_zero_iff _ 251003).mp
  rw [sigma_factor 263245 (by decide), Nat.cast_prod]
  apply Finset.prod_eq_zero_iff.mpr
  refine ⟨163, by decide +kernel, ?_⟩
  have hp : Nat.Prime 163 := by norm_num
  have he : (263245 : ℕ).factorization 163 = 1 := by
    rw [← Nat.primeFactorsList_count_eq]
    decide +kernel
  rw [he, mul_one, ArithmeticFunction.sigma_one_apply_prime_pow hp, Nat.cast_sum]
  simp only [Nat.cast_pow]
  have hpow : (163 : ZMod 251003) ^ 263246 = 1 := by
    change ((163 : ℕ) : ZMod 251003) ^ 263246 = 1
    rw [← mpow_cast 163 23 263246 (by decide)]
    decide +kernel
  have hh := geom (163 : ZMod 251003) 263246
  rw [hpow, sub_self] at hh
  exact (mul_eq_zero.mp hh).resolve_right (by decide)

end NB48A275391

set_option maxHeartbeats 0 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a275391.main) := by
  intro h
  have hn : {k : ℕ | 0 < k ∧ 251003 ∣ ArithmeticFunction.sigma 1 (k ^ k)}.Nonempty :=
    ⟨263245, by decide, NB48A275391.witness_dvd⟩
  have hm := Nat.sInf_mem hn
  change 0 < OMA.S_oeis_a275391.a 251003 ∧
    251003 ∣ ArithmeticFunction.sigma 1 ((OMA.S_oeis_a275391.a 251003) ^ (OMA.S_oeis_a275391.a 251003)) at hm
  exact NB48A275391.no_sigma _ hm.1 (h.1 251003 (by decide)) hm.2
