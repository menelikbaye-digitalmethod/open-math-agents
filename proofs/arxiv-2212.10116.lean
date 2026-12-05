import OMAStatements.S_arxiv_2212_10116

open OMA.S_arxiv_2212_10116
open AddMonoidAlgebra

private abbrev Exponents (d : ℕ) := Fin d → ℤ

private noncomputable def expand {R : Type*} [CommRing R] {d : ℕ} (q : ℕ) :
    AddMonoidAlgebra R (Exponents d) →+* AddMonoidAlgebra R (Exponents d) :=
  mapDomainRingHom R (nsmulAddMonoidHom q)

private theorem expand_single {R : Type*} [CommRing R] {d : ℕ} (q : ℕ)
    (a : Exponents d) (b : R) : expand q (single a b) = single (q • a) b := by
  simp [expand]

private theorem expand_expand {R : Type*} [CommRing R] {d : ℕ} (a b : ℕ)
    (P : AddMonoidAlgebra R (Exponents d)) : expand a (expand b P) = expand (a * b) P := by
  induction P using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add v c F _ _ ih => simp [expand_single, ih, mul_assoc]

private theorem reduce_expand {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (f : R →+* S) (q : ℕ) (P : AddMonoidAlgebra R (Exponents d)) :
    mapRingHom (Exponents d) f (expand q P) =
      expand q (mapRingHom (Exponents d) f P) := by
  induction P using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add v c F _ _ ih => simp [expand_single, mapRingHom_single, ih]

private theorem frobenius_expand {p d : ℕ} [Fact (Nat.Prime p)]
    (P : AddMonoidAlgebra (ZMod p) (Exponents d)) : P ^ p = expand p P := by
  have hp : Nat.Prime p := Fact.out
  let : CharP (AddMonoidAlgebra (ZMod p) (Exponents d)) p :=
    charP_of_injective_ringHom (f := singleZeroRingHom (R := ZMod p) (M := Exponents d))
      (by intro a b h; simpa using congrArg (fun z => z.coeff 0) h) p
  induction P using AddMonoidAlgebra.induction with
  | zero => simp [hp.ne_zero]
  | single_add v c F _ _ ih =>
    rw [add_pow_char, map_add, ih, expand_single, AddMonoidAlgebra.single_pow, ZMod.pow_card]

private noncomputable abbrev reduce {p d : ℕ} [Fact (Nat.Prime p)] (r : ℕ) :
    Laurent p d →+* AddMonoidAlgebra (ZMod (p ^ r)) (Exponents d) :=
  mapRingHom (Exponents d) (PadicInt.toZModPow r)

private theorem divisible_of_mod_p_zero {p d : ℕ} [Fact (Nat.Prime p)] (P : Laurent p d)
    (h : mapRingHom (Exponents d) PadicInt.toZMod P = 0) : (p : Laurent p d) ∣ P := by
  induction P using AddMonoidAlgebra.induction with
  | zero => exact dvd_zero _
  | single_add a b F ha _ ih =>
    have hb : PadicInt.toZMod b = 0 := by
      have h0 := congrArg (fun H : AddMonoidAlgebra (ZMod p) (Exponents d) => H.coeff a) h
      have ha' : F.coeff a = 0 := Finsupp.notMem_support_iff.mp ha
      simpa [coeff_mapRingHom, ha'] using h0
    have hF : mapRingHom (Exponents d) PadicInt.toZMod F = 0 := by
      simpa [mapRingHom_single, hb] using h
    have hd : (p : PadicInt p) ∣ b := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
      exact hb
    obtain ⟨c, rfl⟩ := hd
    refine dvd_add ⟨single a c, ?_⟩ (ih hF)
    rw [← map_natCast (singleZeroRingHom (R := PadicInt p) (M := Exponents d))]
    change single a ((p : PadicInt p) * c) = single 0 (p : PadicInt p) * single a c
    rw [single_mul_single, zero_add]

private theorem one_step {p d : ℕ} [Fact (Nat.Prime p)] (P : Laurent p d)
    (r j : ℕ) (hrj : r ≤ j) :
    reduce (r + 1) (P ^ p ^ (j + 1)) = expand p (reduce (r + 1) (P ^ p ^ j)) := by
  let modp := mapRingHom (Exponents d) (PadicInt.toZMod (p := p))
  have hp : (p : Laurent p d) ∣ P ^ p - expand p P := by
    apply divisible_of_mod_p_zero
    change modp (P ^ p - expand p P) = 0
    rw [map_sub, map_pow, frobenius_expand, reduce_expand, sub_self]
  have hd := dvd_sub_pow_of_dvd_sub hp j
  have hd' := (pow_dvd_pow (p : Laurent p d) (Nat.succ_le_succ hrj)).trans hd
  have hd'' := map_dvd (reduce (p := p) (d := d) (r + 1)) hd'
  have hz : (p : AddMonoidAlgebra (ZMod (p ^ (r + 1))) (Exponents d)) ^ (r + 1) = 0 := by
    rw [← Nat.cast_pow, ← map_natCast (singleZeroRingHom (R := ZMod (p ^ (r + 1))) (M := Exponents d))]
    simp
  rw [map_pow, map_natCast, hz, map_sub, zero_dvd_iff, sub_eq_zero] at hd''
  have he : P ^ p ^ (j + 1) = (P ^ p) ^ p ^ j := by rw [pow_succ', pow_mul]
  rw [he, hd'', ← map_pow (expand p), reduce_expand]

private theorem iterated_step {p d : ℕ} [Fact (Nat.Prime p)] (P : Laurent p d) (r t : ℕ) :
    reduce (r + 1) (P ^ p ^ (r + t + 1)) =
      expand (p ^ (t + 1)) (reduce (r + 1) (P ^ p ^ r)) := by
  induction t with
  | zero => simpa using one_step P r r le_rfl
  | succ t ih =>
    have hidx : r + (t + 1) + 1 = r + t + 1 + 1 := by omega
    rw [hidx, one_step P r (r + t + 1) (by omega), ih, expand_expand, ← pow_succ']

private theorem ct_product {R : Type*} [CommRing R] {d : ℕ}
    (P G : AddMonoidAlgebra R (Exponents d)) (q : ℕ)
    (hsmall : ∀ a ∈ G.coeff.support, ∀ i : Fin d, Int.natAbs (a i) < q) :
    (expand q P * G).coeff 0 = P.coeff 0 * G.coeff 0 := by
  classical
  induction P using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add a c F _ _ ih =>
    rw [map_add, add_mul, coeff_add, Finsupp.add_apply, ih, coeff_add, Finsupp.add_apply, add_mul,
      expand_single, coeff_single_mul_apply, add_zero]
    by_cases ha : a = 0
    · simp [ha]
    · have hz : G.coeff (-(q • a)) = 0 := by
        apply Finsupp.notMem_support_iff.mp
        intro hg
        apply ha
        funext i
        have h := hsmall _ hg i
        change Int.natAbs (-(q • a i)) < q at h
        rw [Int.natAbs_neg, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] at h
        have : Int.natAbs (a i) = 0 := by
          by_contra! hn
          have h' : q * 1 ≤ q * Int.natAbs (a i) := Nat.mul_le_mul_left _ (by omega)
          omega
        simpa using this
      simp only [hz, coeff_single, Finsupp.single_apply, if_neg ha, mul_zero, zero_mul, zero_add]

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_10116.main := by
  intro p d _ P Q n k r s hr hrs hsmall
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hrs
  have hs : s = r + t + 1 := by omega
  let G := reduce (p := p) (r + 1) (P ^ k * Q)
  have h (t : ℕ) :
      PadicInt.toZModPow (r + 1) ((P ^ (p ^ (r + t + 1) * n + k) * Q).coeff 0) =
        ((reduce (r + 1) (P ^ p ^ r)) ^ n).coeff 0 * G.coeff 0 := by
    have he : P ^ (p ^ (r + t + 1) * n + k) * Q =
        (P ^ p ^ (r + t + 1)) ^ n * (P ^ k * Q) := by rw [pow_add, pow_mul, mul_assoc]
    rw [he, ← coeff_mapRingHom, map_mul, map_pow, iterated_step, ← map_pow (expand _)]
    apply ct_product _ G _
    intro a ha i
    have ha' : a ∈ (P ^ k * Q).coeff.support := by
      rw [Finsupp.mem_support_iff] at ha ⊢
      intro hzero
      apply ha
      change ((mapRingHom (Exponents d) (PadicInt.toZModPow (p := p) (r + 1)))
        (P ^ k * Q)).coeff a = 0
      rw [coeff_mapRingHom, hzero, map_zero]
    exact (hsmall a ha' i).trans_le (Nat.le_self_pow (n := t + 1) (by omega) p)
  rw [hs, h t]
  simpa using (h 0).symm
