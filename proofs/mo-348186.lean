import OMAStatements.S_mo_348186

open Finset

private lemma even_blocks (k b a m : ℕ) (hm : 0 < m) (he : Even m) :
    (∑ i ∈ range (2 ^ (k + 1) * b), (a + i) ^ m) ≡ 2 ^ k * b [MOD 2 ^ (k + 1)] := by
  have one : ∀ k a, (∑ i ∈ range (2 ^ (k + 1)), (a + i) ^ m) ≡ 2 ^ k [MOD 2 ^ (k + 1)] := by
    intro k
    induction k with
    | zero =>
      intro a
      simp only [pow_zero, pow_one, sum_range_succ, sum_range_zero, zero_add, add_zero]
      rcases Nat.mod_two_eq_zero_or_one a with h | h
      · have h0 : a ≡ 0 [MOD 2] := h
        have h1 : a + 1 ≡ 1 [MOD 2] := by simpa using h0.add_right 1
        simpa [zero_pow hm.ne'] using (h0.pow m).add (h1.pow m)
      · have h1 : a ≡ 1 [MOD 2] := h
        have h0 : a + 1 ≡ 0 [MOD 2] := (h1.add_right 1).trans (by decide)
        simpa [zero_pow hm.ne'] using (h1.pow m).add (h0.pow m)
    | succ k ih =>
      intro a
      let d := 2 ^ (k + 1)
      have hs (i : ℕ) : (a + (d + i)) ^ m ≡ (a + i) ^ m [MOD 2 * d] := by
        obtain ⟨j, hj⟩ := he
        have hsq : ((a + i) + d) ^ 2 ≡ (a + i) ^ 2 [MOD 2 * d] := by
          rw [show ((a + i) + d) ^ 2 = (a + i) ^ 2 + ((a + i) + 2 ^ k) * (2 * d) by
            dsimp [d]; rw [pow_succ]; ring]
          exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
        rw [show m = 2 * j by omega, pow_mul, pow_mul, show a + (d + i) = (a + i) + d by omega]
        exact hsq.pow j
      change (∑ i ∈ range (2 ^ (k + 1 + 1)), (a + i) ^ m) ≡ d [MOD 2 ^ (k + 1 + 1)]
      rw [show 2 ^ (k + 1 + 1) = d + d by dsimp [d]; rw [pow_succ _ (k + 1)]; omega, sum_range_add,
        show d + d = 2 * d by omega]
      have h2 : 2 * (∑ i ∈ range d, (a + i) ^ m) ≡ 2 * 2 ^ k [MOD 2 * d] := (ih a).mul_left' 2
      apply ((Nat.ModEq.refl _).add (Nat.ModEq.sum fun i _ => hs i)).trans
      simpa only [two_mul, show 2 ^ k + 2 ^ k = d by dsimp [d]; rw [pow_succ]; omega] using h2
  induction b with
  | zero => simp [Nat.ModEq]
  | succ b ih =>
    rw [Nat.mul_succ, Nat.mul_succ, sum_range_add]
    simpa only [Nat.add_assoc] using ih.add (one k (a + 2 ^ (k + 1) * b))

private lemma not_dvd_even {a L m K : ℕ} (hL : 0 < L) (heL : Even L)
    (hm : 0 < m) (he : Even m) (hle : L ≤ 2 ^ K) : ¬ 2 ^ K ∣ ∑ i ∈ range L, (a + i) ^ m := by
  obtain ⟨s, b, hb, hs⟩ := Nat.exists_eq_two_pow_mul_odd hL.ne'
  cases s with
  | zero => simp at hs; obtain ⟨_, _⟩ := heL; obtain ⟨_, _⟩ := hb; omega
  | succ k =>
    subst L
    have hkm : k + 1 ≤ K := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.le_mul_of_pos_right _ (by obtain ⟨_, _⟩ := hb; omega)).trans hle)
    intro hdiv
    have dd := Nat.modEq_zero_iff_dvd.mp
      ((even_blocks k b a m hm he).symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_trans (pow_dvd_pow 2 hkm) hdiv)))
    rw [pow_succ, Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos k)] at dd
    obtain ⟨_, _⟩ := hb; omega

private lemma prime_test {p a L m t : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m)
    (hpL : p ∣ L) (h : ∑ i ∈ range L, (a + i) ^ m = 2 ^ t) : p - 1 ∣ m ∧ ¬ p ^ 2 ∣ L := by
  classical
  obtain ⟨v, rfl⟩ := hpL
  let : Fact p.Prime := ⟨hp⟩
  have nz : (2 : ZMod p) ^ t ≠ 0 := pow_ne_zero _ fun z =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using z)))
  have hpow : (∑ x : ZMod p, x ^ m) = if p - 1 ∣ m then -1 else 0 := by
    let emb : (ZMod p)ˣ ↪ ZMod p := ⟨Units.val, Units.val_injective⟩
    have hmap : univ.map emb = univ \ {(0 : ZMod p)} := by
      ext x; simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
        mem_singleton, emb] using! isUnit_iff_ne_zero
    calc ∑ x : ZMod p, x ^ m = ∑ x ∈ univ \ {(0 : ZMod p)}, x ^ m := by
          rw [← sum_sdiff ({0} : Finset (ZMod p)).subset_univ, sum_singleton, zero_pow hm.ne', add_zero]
      _ = ∑ x : (ZMod p)ˣ, (x : ZMod p) ^ m := by simp [emb, ← hmap, univ.sum_map emb]
      _ = _ := by simpa [ZMod.card] using FiniteField.sum_pow_units (ZMod p) m
  have hone (s : ℕ) : (∑ i ∈ range p, ((s : ZMod p) + i) ^ m) = if p - 1 ∣ m then -1 else 0 := by
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    have hcr : (∑ i ∈ range p, ((s : ZMod p) + i) ^ m) = ∑ x : ZMod p, ((s : ZMod p) + x) ^ m := by
      subst hq; rw [← Fin.sum_univ_eq_sum_range]
      conv_rhs => rw [← (ZMod.finEquiv (q + 1)).toEquiv.sum_comp]
      exact sum_congr rfl fun i _ => by congr 2; exact ZMod.natCast_zmod_val (n := q + 1) i
    rw [hcr]
    exact (Equiv.sum_comp (Equiv.addLeft (s : ZMod p)) fun x => x ^ m).trans hpow
  have hblk : ∀ b : ℕ, ((∑ i ∈ range (p * b), (a + i) ^ m : ℕ) : ZMod p) =
      (b : ZMod p) * if p - 1 ∣ m then -1 else 0 := fun b => by
    push_cast
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ, sum_range_add, ih]; push_cast
      simp only [ZMod.natCast_self, zero_mul, zero_add, hone, add_mul, one_mul]
  have hres : (2 : ZMod p) ^ t = (v : ZMod p) * if p - 1 ∣ m then -1 else 0 := by
    have := hblk v; rw [h] at this; push_cast at this; exact this
  refine ⟨by by_contra hbad; exact nz (by simpa [hbad] using hres), fun ⟨z, hz⟩ => ?_⟩
  rw [pow_two, Nat.mul_assoc] at hz
  exact nz (by simpa [Nat.eq_of_mul_eq_mul_left hp.pos hz, ZMod.natCast_self] using hres)

theorem OMA.solution : type_of% @OMA.S_mo_348186.main := by
  intro a u m t ha hu hm _ eq
  rcases Nat.even_or_odd m with he | ho
  · rcases Nat.even_or_odd (u + 1) with hel | hol
    · have hsize : u + 1 ≤ 2 ^ t := eq ▸ by
        simpa using sum_le_sum (s := range (u + 1)) (f := fun _ => 1)
          (g := fun i => (a + i) ^ m) fun i _ => Nat.one_le_pow _ _ (by omega)
      exact not_dvd_even (by omega) hel hm he hsize (by rw [eq])
    · have hp : 2 ≤ 2 ^ m := (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) hm)
      have hntwo : ¬ 2 ∣ u + 1 := by obtain ⟨_, _⟩ := hol; omega
      have hpt (p : ℕ) (hpr : p.Prime) (hdv : p ∣ u + 1) :=
        prime_test hpr (fun h => hntwo (h ▸ hdv)) hm hdv eq
      have hsq : Squarefree (u + 1) := Nat.squarefree_iff_prime_squarefree.mpr fun p hpr h =>
        (hpt p hpr (dvd_trans (dvd_mul_right p p) h)).2 (by simpa only [pow_two] using h)
      have hdvd : u + 1 ∣ 2 ^ m - 1 := by
        rw [← Nat.prod_primeFactors_of_squarefree hsq, Nat.prod_primeFactors_dvd_iff (by omega)]
        intro p hpL
        obtain ⟨hpr, hdv, _⟩ := Nat.mem_primeFactors.mp hpL
        obtain ⟨j, hj⟩ := (hpt p hpr hdv).1
        have h2 : p ≠ 2 := fun h => hntwo (h ▸ hdv)
        have hf := Nat.ModEq.pow_card_sub_one_eq_one hpr
          ((Nat.coprime_primes Nat.prime_two hpr).mpr h2.symm)
        have hh : 2 ^ m ≡ 1 [MOD p] := by rw [hj, pow_mul]; simpa using hf.pow j
        exact Nat.mem_primeFactors.mpr ⟨hpr, hh.symm.dvd', by omega⟩
      have hlen : u + 1 ≤ 2 ^ m - 1 := Nat.le_of_dvd (by omega) hdvd
      have hdv : 2 ^ m ∣ ∑ i ∈ range (u + 1), (a + i) ^ m := by
        have hg : 2 ^ m ≤ 2 ^ t := eq ▸ (Nat.pow_le_pow_left (by omega : 2 ≤ a + 1) m).trans
          (single_le_sum (f := fun i => (a + i) ^ m) (fun _ _ => Nat.zero_le _)
            (mem_range.mpr (by omega : 1 < u + 1)))
        exact eq ▸ pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hg)
      obtain ⟨j, hj⟩ := hol
      rcases Nat.even_or_odd a with hea | hoa
      · have hsplit : ∑ i ∈ range (u + 1), (a + i) ^ m = (∑ i ∈ range u, (a + 1 + i) ^ m) + a ^ m := by
          rw [sum_range_succ']; simp only [add_zero]
          congr 1; exact sum_congr rfl fun i _ => by ring
        rw [hsplit] at hdv
        exact not_dvd_even hu ⟨j, by omega⟩ hm he (by omega)
          ((Nat.dvd_add_iff_left (pow_dvd_pow_of_dvd (even_iff_two_dvd.mp hea) m)).mpr hdv)
      · have hlast : Even (a + (u + 1)) := hoa.add_odd ⟨j, hj⟩
        have haug : 2 ^ m ∣ ∑ i ∈ range (u + 2), (a + i) ^ m := by
          rw [sum_range_succ]; exact dvd_add hdv (pow_dvd_pow_of_dvd (even_iff_two_dvd.mp hlast) m)
        exact not_dvd_even (by omega) ⟨j + 1, by omega⟩ hm he (by omega) haug
  · rcases Nat.even_or_odd u with heu | hou
    · let p := (u + 1).minFac
      have hpr : p.Prime := Nat.minFac_prime (by omega)
      have hdv : p ∣ u + 1 := Nat.minFac_dvd _
      have h2 : p ≠ 2 := by obtain ⟨_, _⟩ := heu; intro h; rw [h] at hdv; omega
      exact (Nat.not_even_iff_odd.mpr ho)
        ((Nat.Odd.sub_odd (hpr.odd_of_ne_two h2) (by decide : Odd 1)).trans_dvd (prime_test hpr h2 hm hdv eq).1)
    · let q := 2 * a + u
      have hq : Odd q := (even_two_mul a).add_odd hou
      have hzero : ((2 * ∑ i ∈ range (u + 1), (a + i) ^ m : ℕ) : ZMod q) = 0 := by
        push_cast
        let f (i : ℕ) : ZMod q := ((a : ZMod q) + i) ^ m
        have hh := sum_range_reflect f (u + 1)
        have hf : (∑ i ∈ range (u + 1), f (u + 1 - 1 - i)) = -(∑ i ∈ range (u + 1), f i) := by
          rw [← sum_neg_distrib]; refine sum_congr rfl fun i hi => ?_
          have hil : i ≤ u := by simpa using mem_range.mp hi
          have hz : (2 : ZMod q) * a + u = 0 := by
            simpa only [q, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using ZMod.natCast_self q
          have hr : (a : ZMod q) + ((u + 1 - 1 - i : ℕ) : ZMod q) = -(a + i : ZMod q) := by
            simp only [Nat.add_sub_cancel, Nat.cast_sub hil]; linear_combination hz
          simp only [f, hr, ho.neg_pow]
        change 2 * (∑ i ∈ range (u + 1), f i) = 0; linear_combination hf - hh
      have hdiv := (ZMod.natCast_eq_zero_iff _ q).mp hzero
      rw [eq, ← pow_succ'] at hdiv
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
      cases k with
      | zero => dsimp [q] at hk; omega
      | succ k => obtain ⟨_, _⟩ := hq; rw [pow_succ] at hk; omega
