import OMAStatements.S_oeis_a329799

/-!
Proof of the OEIS A329799 conjecture.

Let `k > 1` be an odd composite number.
- Forward (`→`): Assume `k` is squarefree and for every prime `p ∣ k`, `(p - 1) ∣ (k - 1)` and
  `¬ (p - 1) ∣ (k - 1) / 2`. By CRT (`ZMod.chineseRemainder` over the prime factors of `k`),
  pick `b : (ZMod k)ˣ` whose reduction modulo each prime `p ∣ k` is a primitive root
  `g_p : (ZMod p)ˣ` (which exists since `(ZMod p)ˣ` is cyclic).
  1. For each `p ∣ k`, `orderOf g_p = p - 1`, so `(p - 1) ∣ orderOf b`. On the other hand,
     every element of `(ZMod k)ˣ` has order dividing `∏ / lcm (p - 1) = Monoid.exponent (ZMod k)ˣ`,
     and since `b ^ (orderOf b) = 1` implies `∀ p ∣ k, (p - 1) ∣ orderOf b`, every `x : (ZMod k)ˣ`
     satisfies `x ^ (orderOf b) = 1`, hence `Monoid.exponent (ZMod k)ˣ ∣ orderOf b` and thus
     `orderOf b = Monoid.exponent (ZMod k)ˣ`.
  2. For each `p ∣ k`, `(p - 1) ∣ 2 * ((k - 1) / 2)` and `¬ (p - 1) ∣ (k - 1) / 2`, so
     `(g_p ^ ((k - 1) / 2))^2 = 1` and `g_p ^ ((k - 1) / 2) ≠ 1` in the field `ZMod p`, forcing
     `g_p ^ ((k - 1) / 2) = -1` mod `p`. By CRT across the squarefree prime factors of `k`,
     `b ^ ((k - 1) / 2) = -1` in `ZMod k`.
- Backward (`←`): Assume `b : (ZMod k)ˣ` has `orderOf b = Monoid.exponent (ZMod k)ˣ` and
  `b ^ ((k - 1) / 2) = -1` in `ZMod k`.
  1. Squaring gives `b ^ (k - 1) = 1` in `(ZMod k)ˣ`, so `Monoid.exponent (ZMod k)ˣ = orderOf b ∣ (k - 1)`.
  2. For any prime `p` with `p ^ 2 ∣ k`, lift the element `1 + p ∈ (ZMod (p^2))ˣ` (which has order
     `p`) via CRT to an element of `(ZMod k)ˣ` of order divisible by `p`, so `p ∣ Monoid.exponent (ZMod k)ˣ ∣ (k - 1)`,
     contradicting `p ∣ k`. Thus `Squarefree k`.
  3. For any prime `p ∣ k`, lift a primitive root of `(ZMod p)ˣ` via CRT to `(ZMod k)ˣ` to get
     `(p - 1) ∣ Monoid.exponent (ZMod k)ˣ ∣ (k - 1)`.
  4. If `(p - 1) ∣ (k - 1) / 2`, then reducing `b ^ ((k - 1) / 2) = -1` to `ZMod p` gives
     `1 = -1` in `ZMod p`, contradicting `p` odd.
-/

namespace A329799Proof

open Finset

private lemma exists_unit_mod_eq {m n : ℕ} (hcop : Nat.Coprime m n)
    (u : (ZMod m)ˣ) (v : (ZMod n)ˣ) :
    ∃ w : (ZMod (m * n))ˣ,
      Units.map (ZMod.castHom (dvd_mul_right m n) (ZMod m)).toMonoidHom w = u ∧
      Units.map (ZMod.castHom (dvd_mul_left n m) (ZMod n)).toMonoidHom w = v := by
  let e := ZMod.chineseRemainder hcop
  let w0 : ZMod (m * n) := e.symm (u.1, v.1)
  let w1 : ZMod (m * n) := e.symm (u.inv, v.inv)
  have hmul : w0 * w1 = 1 := by
    apply e.injective
    simp [w0, w1, map_mul, Prod.ext_iff]
  have hmul' : w1 * w0 = 1 := (mul_comm w1 w0).trans hmul
  refine ⟨⟨w0, w1, hmul, hmul'⟩, ?_, ?_⟩
  · ext
    change ZMod.castHom (dvd_mul_right m n) (ZMod m) w0 = u.1
    have hfst : ZMod.castHom (dvd_mul_right m n) (ZMod m) =
        (RingHom.fst (ZMod m) (ZMod n)).comp e.toRingHom := Subsingleton.elim _ _
    rw [hfst]
    exact congrArg Prod.fst (e.apply_symm_apply (u.1, v.1))
  · ext
    change ZMod.castHom (dvd_mul_left n m) (ZMod n) w0 = v.1
    have hsnd : ZMod.castHom (dvd_mul_left n m) (ZMod n) =
        (RingHom.snd (ZMod m) (ZMod n)).comp e.toRingHom := Subsingleton.elim _ _
    rw [hsnd]
    exact congrArg Prod.snd (e.apply_symm_apply (u.1, v.1))

private lemma castHom_eq_of_squarefree {k : ℕ} (hk : Squarefree k) {x y : ZMod k}
    (h : ∀ (p : ℕ), p.Prime → ∀ (hp_dvd : p ∣ k),
      ZMod.castHom hp_dvd (ZMod p) x = ZMod.castHom hp_dvd (ZMod p) y) : x = y := by
  suffices h0 : x - y = 0 from sub_eq_zero.mp h0
  rcases eq_or_ne k 0 with rfl | hk0
  · exact (hk.ne_zero rfl).elim
  have : NeZero k := ⟨hk0⟩
  have hdvd : k ∣ (x - y).val := by
    have hval0 : ∀ p ∈ k.primeFactors, p ∣ (x - y).val := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ k := Nat.dvd_of_mem_primeFactors hp
      have hcast : ZMod.castHom hp_dvd (ZMod p) (x - y) = 0 := by
        rw [map_sub, h p hp_prime hp_dvd, sub_self]
      have hnat : ((x - y).val : ZMod p) = 0 := by
        rw [← ZMod.natCast_zmod_val (x - y), map_natCast] at hcast
        exact hcast
      exact (ZMod.natCast_eq_zero_iff _ _).mp hnat
    have hprod : ∏ p ∈ k.primeFactors, p = k := Nat.prod_primeFactors_of_squarefree hk
    have hdvd' : (∏ p ∈ k.primeFactors, p) ∣ (x - y).val :=
      Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) hval0
    rwa [hprod] at hdvd'
  have hlt : (x - y).val < k := ZMod.val_lt (x - y)
  have hval_zero : (x - y).val = 0 := by
    rcases eq_or_ne (x - y).val 0 with h0 | hne
    · exact h0
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
      omega
  exact (ZMod.val_eq_zero (x - y)).mp hval_zero

private lemma exists_crt_prim_roots : ∀ (S : Finset ℕ),
    (∀ p ∈ S, p.Prime) →
    ∃ b : (ZMod (∏ p ∈ S, p))ˣ, ∀ p (hp : p ∈ S),
      orderOf (Units.map (ZMod.castHom (Finset.dvd_prod_of_mem (fun x => x) hp) (ZMod p)).toMonoidHom b) = p - 1 := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨1, fun p hp => (Finset.notMem_empty p hp).elim⟩
  | @insert q S hqS ih =>
    intro hprimes
    have hq : q.Prime := hprimes q (Finset.mem_insert_self _ _)
    have hS : ∀ p ∈ S, p.Prime := fun p hp => hprimes p (Finset.mem_insert_of_mem hp)
    obtain ⟨bS, hbS⟩ := ih hS
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨gq, hgq⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
    have hgq_ord : orderOf gq = q - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hgq, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime hq]
    have hcop : Nat.Coprime q (∏ p ∈ S, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hp_prime : p.Prime := hS p hp
      have hne : q ≠ p := fun heq => hqS (heq ▸ hp)
      exact (Nat.coprime_primes hq hp_prime).mpr hne
    obtain ⟨b, hbq, hbS'⟩ := exists_unit_mod_eq hcop gq bS
    have hprod_eq : ∏ p ∈ insert q S, p = q * ∏ p ∈ S, p := Finset.prod_insert hqS
    refine ⟨(Units.mapEquiv (ZMod.ringEquivCongr hprod_eq.symm).toMulEquiv) b, ?_⟩
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpS
    · have hmap : Units.map (ZMod.castHom (Finset.dvd_prod_of_mem (fun x => x) hp) (ZMod p)).toMonoidHom
          ((Units.mapEquiv (ZMod.ringEquivCongr hprod_eq.symm).toMulEquiv) b) = gq := by
        rw [← hbq]
        ext
        have hrh : (ZMod.castHom (Finset.dvd_prod_of_mem (fun x => x) hp) (ZMod p)).comp
            (ZMod.ringEquivCongr hprod_eq.symm).toRingHom =
            ZMod.castHom (dvd_mul_right p (∏ x ∈ S, x)) (ZMod p) := Subsingleton.elim _ _
        exact congrArg (fun f : ZMod (p * ∏ x ∈ S, x) →+* ZMod p => f b.1) hrh
      rw [hmap]
      exact hgq_ord
    · have hmap : Units.map (ZMod.castHom (Finset.dvd_prod_of_mem (fun x => x) hp) (ZMod p)).toMonoidHom
          ((Units.mapEquiv (ZMod.ringEquivCongr hprod_eq.symm).toMulEquiv) b) =
          Units.map (ZMod.castHom (Finset.dvd_prod_of_mem (fun x => x) hpS) (ZMod p)).toMonoidHom bS := by
        rw [← hbS']
        ext
        have hrh : (ZMod.castHom (Finset.dvd_prod_of_mem (fun x => x) hp) (ZMod p)).comp
            (ZMod.ringEquivCongr hprod_eq.symm).toRingHom =
            (ZMod.castHom (Finset.dvd_prod_of_mem (fun x => x) hpS) (ZMod p)).comp
              (ZMod.castHom (dvd_mul_left (∏ x ∈ S, x) q) (ZMod (∏ x ∈ S, x))) := Subsingleton.elim _ _
        exact congrArg (fun f : ZMod (q * ∏ x ∈ S, x) →+* ZMod p => f b.1) hrh
      rw [hmap]
      exact hbS p hpS

private lemma prime_dvd_exponent_of_sq_dvd {k p : ℕ} (hp : p.Prime) (hodd : Odd k)
    (hsq : p ^ 2 ∣ k) : p ∣ Monoid.exponent (ZMod k)ˣ := by
  have hk0 : k ≠ 0 := by rintro rfl; exact (by decide : ¬ Odd 0) hodd
  let e := k.factorization p
  have he2 : 2 ≤ e := (hp.pow_dvd_iff_le_factorization hk0).mp hsq
  let m := p ^ e
  let r := k / m
  have hmr : m * r = k := Nat.mul_div_cancel' (Nat.ordProj_dvd k p)
  have hcop : Nat.Coprime m r := by
    apply Nat.Coprime.pow_left
    rw [hp.coprime_iff_not_dvd]
    intro hd
    have hpe1 : p ^ (e + 1) ∣ k := by
      rw [← hmr, pow_succ]
      obtain ⟨t, ht⟩ := hd
      exact ⟨t, by rw [ht]; ring⟩
    have := (hp.pow_dvd_iff_le_factorization hk0).mp hpe1
    omega
  -- Element `u = 1 + p^(e-1)` in `(ZMod (p^e))ˣ` has order `p`!
  have hpm_dvd : p ^ (e - 1) ∣ m := Nat.pow_dvd_pow p (by omega)
  have hpe_sub : (1 : ℕ) ≤ e - 1 := by omega
  have hpow2 : m ∣ (p ^ (e - 1)) ^ 2 := by
    rw [← pow_mul]
    exact Nat.pow_dvd_pow p (by omega)
  let x0 : ZMod m := 1 + (p ^ (e - 1) : ℕ)
  let x1 : ZMod m := 1 - (p ^ (e - 1) : ℕ)
  have hsq0 : ((p ^ (e - 1) : ℕ) : ZMod m) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact hpow2
  have hmul : x0 * x1 = 1 := by
    dsimp [x0, x1]
    calc (1 + ((p ^ (e - 1) : ℕ) : ZMod m)) * (1 - ((p ^ (e - 1) : ℕ) : ZMod m))
        = 1 - ((p ^ (e - 1) : ℕ) : ZMod m) ^ 2 := by ring
      _ = 1 := by rw [hsq0, sub_zero]
  let u : (ZMod m)ˣ := ⟨x0, x1, hmul, by rw [mul_comm]; exact hmul⟩
  have hu_pow : ∀ t : ℕ, (u.1 : ZMod m) ^ t = 1 + (t : ZMod m) * ((p ^ (e - 1) : ℕ) : ZMod m) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, ih]
      dsimp [u, x0]
      have hsq' : ((p ^ (e - 1) : ℕ) : ZMod m) * ((p ^ (e - 1) : ℕ) : ZMod m) = 0 := by
        rw [← sq]; exact hsq0
      calc (1 + (t : ZMod m) * ((p ^ (e - 1) : ℕ) : ZMod m)) * (1 + ((p ^ (e - 1) : ℕ) : ZMod m))
          = 1 + ((t : ZMod m) + 1) * ((p ^ (e - 1) : ℕ) : ZMod m) +
              (t : ZMod m) * (((p ^ (e - 1) : ℕ) : ZMod m) * ((p ^ (e - 1) : ℕ) : ZMod m)) := by ring
        _ = 1 + ((t + 1 : ℕ) : ZMod m) * ((p ^ (e - 1) : ℕ) : ZMod m) := by rw [hsq', mul_zero, add_zero]; push_cast; rfl
  have hu_p : u ^ p = 1 := by
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one, hu_pow p]
    have hp0 : (p : ZMod m) * ((p ^ (e - 1) : ℕ) : ZMod m) = 0 := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      have heq : p * p ^ (e - 1) = m := by
        dsimp [m]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [heq]
    rw [hp0, add_zero]
  have hu_ne1 : u ≠ 1 := by
    intro h1
    have hval : (u.1 : ZMod m) = 1 := congrArg Units.val h1
    dsimp [u, x0] at hval
    have h0 : ((p ^ (e - 1) : ℕ) : ZMod m) = 0 := by linear_combination hval
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hle := Nat.le_of_dvd (pow_pos hp.pos _) hd
    have hlt : p ^ (e - 1) < p ^ e := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hord_u : orderOf u = p := orderOf_eq_prime hu_p hu_ne1
  obtain ⟨w, hwu, _⟩ := exists_unit_mod_eq hcop u 1
  let w' : (ZMod k)ˣ := (Units.mapEquiv (ZMod.ringEquivCongr hmr).toMulEquiv) w
  have hdvd1 : orderOf u ∣ orderOf w := by
    rw [← hwu]
    exact orderOf_map_dvd _ w
  have hdvd2 : orderOf w = orderOf w' := (MulEquiv.orderOf_eq _ w).symm
  have hdvd3 : orderOf w' ∣ Monoid.exponent (ZMod k)ˣ := Monoid.order_dvd_exponent w'
  rw [hord_u] at hdvd1
  exact dvd_trans hdvd1 (hdvd2 ▸ hdvd3)

private lemma pred_dvd_exponent_of_prime_dvd {k p : ℕ} (hp : p.Prime) (hk0 : k ≠ 0)
    (hp_dvd : p ∣ k) : (p - 1) ∣ Monoid.exponent (ZMod k)ˣ := by
  let e := k.factorization p
  have he1 : 1 ≤ e := Nat.pos_of_ne_zero (by
    intro h0
    have := (hp.dvd_iff_one_le_factorization hk0).mp hp_dvd
    omega)
  let m := p ^ e
  let r := k / m
  have hmr : m * r = k := Nat.mul_div_cancel' (Nat.ordProj_dvd k p)
  have hcop : Nat.Coprime m r := by
    apply Nat.Coprime.pow_left
    rw [hp.coprime_iff_not_dvd]
    intro hd
    have hpe1 : p ^ (e + 1) ∣ k := by
      rw [← hmr, pow_succ]
      obtain ⟨t, ht⟩ := hd
      exact ⟨t, by rw [ht]; ring⟩
    have := (hp.pow_dvd_iff_le_factorization hk0).mp hpe1
    omega
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hg_ord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  -- Lift `g : (ZMod p)ˣ` to `(ZMod m)ˣ` by taking `g.1.val : ℕ` (which is coprime to `p`, hence to `m = p^e`)!
  have hg_cop : Nat.Coprime g.1.val p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd
    have h0 : (g.1.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [ZMod.natCast_zmod_val] at h0
    exact g.ne_zero h0
  have hg_cop_m : Nat.Coprime g.1.val m := hg_cop.pow_right e
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime g.1.val hg_cop_m
  have hu_red : Units.map (ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)).toMonoidHom u = g := by
    ext
    simp [u]
  have hdvd_u : p - 1 ∣ orderOf u := by
    rw [← hg_ord, ← hu_red]
    exact orderOf_map_dvd _ u
  obtain ⟨w, hwu, _⟩ := exists_unit_mod_eq hcop u 1
  let w' : (ZMod k)ˣ := (Units.mapEquiv (ZMod.ringEquivCongr hmr).toMulEquiv) w
  have hdvd1 : orderOf u ∣ orderOf w := by
    rw [← hwu]; exact orderOf_map_dvd _ w
  have hdvd2 : orderOf w = orderOf w' := (MulEquiv.orderOf_eq _ w).symm
  have hdvd3 : orderOf w' ∣ Monoid.exponent (ZMod k)ˣ := Monoid.order_dvd_exponent w'
  exact dvd_trans hdvd_u (dvd_trans hdvd1 (hdvd2 ▸ hdvd3))

theorem solve : ∀ k : ℕ, 1 < k → Odd k → ¬ k.Prime →
    ((Squarefree k ∧ ∀ p : ℕ, p.Prime → p ∣ k → (p - 1) ∣ (k - 1) ∧ ¬ (p - 1) ∣ (k - 1) / 2) ↔
      ∃ b : (ZMod k)ˣ, orderOf b = Monoid.exponent (ZMod k)ˣ ∧
        ((b : ZMod k) ^ ((k - 1) / 2)) = -1) := by
  intro k hk1 hodd hnotp
  have hk0 : k ≠ 0 := by omega
  have : NeZero k := ⟨hk0⟩
  constructor
  · rintro ⟨hsq, hcond⟩
    have hprod : ∏ p ∈ k.primeFactors, p = k := Nat.prod_primeFactors_of_squarefree hsq
    obtain ⟨b0, hb0⟩ := exists_crt_prim_roots k.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
    let b : (ZMod k)ˣ := (Units.mapEquiv (ZMod.ringEquivCongr hprod).toMulEquiv) b0
    refine ⟨b, ?_, ?_⟩
    · apply Nat.dvd_antisymm (Monoid.order_dvd_exponent b)
      apply Monoid.exponent_dvd_of_forall_pow_eq_one
      intro x
      ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      apply castHom_eq_of_squarefree hsq
      intro p hp hp_dvd
      have : Fact p.Prime := ⟨hp⟩
      have hp_mem : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, hk0⟩
      have hord_p : p - 1 ∣ orderOf b := by
        have hord_b0 : orderOf b0 = orderOf b := (MulEquiv.orderOf_eq _ b0).symm
        rw [← hord_b0, ← hb0 p hp_mem]
        exact orderOf_map_dvd _ b0
      let xp : (ZMod p)ˣ := Units.map (ZMod.castHom hp_dvd (ZMod p)).toMonoidHom x
      have hxp : xp ^ (p - 1) = 1 := by
        rw [← Nat.totient_prime hp, ← ZMod.card_units_eq_totient]
        exact pow_card_eq_one
      obtain ⟨t, ht⟩ := hord_p
      have hxp_pow : xp ^ (orderOf b) = 1 := by
        rw [ht, pow_mul, hxp, one_pow]
      have hval := congrArg Units.val hxp_pow
      simpa [xp, map_pow, map_one] using hval
    · apply castHom_eq_of_squarefree hsq
      intro p hp hp_dvd
      have : Fact p.Prime := ⟨hp⟩
      have hp_mem : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, hk0⟩
      obtain ⟨hdvd1, hndvd2⟩ := hcond p hp hp_dvd
      let bp : (ZMod p)ˣ := Units.map (ZMod.castHom hp_dvd (ZMod p)).toMonoidHom b
      have hbp_ord : orderOf bp = p - 1 := by
        have hbp_eq : bp = Units.map (ZMod.castHom (Finset.dvd_prod_of_mem (fun x => x) hp_mem) (ZMod p)).toMonoidHom b0 := by
          ext
          have hrh : (ZMod.castHom hp_dvd (ZMod p)).comp (ZMod.ringEquivCongr hprod).toRingHom =
              ZMod.castHom (Finset.dvd_prod_of_mem (fun x => x) hp_mem) (ZMod p) := Subsingleton.elim _ _
          exact congrArg (fun f : ZMod (∏ x ∈ k.primeFactors, x) →+* ZMod p => f b0.1) hrh
        rw [hbp_eq]
        exact hb0 p hp_mem
      have h2m : 2 * ((k - 1) / 2) = k - 1 := by
        obtain ⟨m, rfl⟩ := hodd; omega
      have hne1 : (bp.1 : ZMod p) ^ ((k - 1) / 2) ≠ 1 := by
        intro h1
        have h1u : bp ^ ((k - 1) / 2) = 1 := Units.ext (by simpa using h1)
        have := orderOf_dvd_of_pow_eq_one h1u
        rw [hbp_ord] at this
        exact hndvd2 this
      have hsq1' : ((bp.1 : ZMod p) ^ ((k - 1) / 2)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, h2m]
        obtain ⟨t, ht⟩ := hdvd1
        rw [ht, pow_mul]
        have hbp1 : (bp.1 : ZMod p) ^ (p - 1) = 1 := by
          have := pow_orderOf_eq_one bp
          rw [hbp_ord] at this
          simpa using congrArg Units.val this
        rw [hbp1, one_pow]
      rcases sq_eq_one_iff.mp hsq1' with hpos | hneg
      · exact (hne1 hpos).elim
      · simpa [bp, map_pow, map_neg, map_one] using hneg
  · rintro ⟨b, hord, hneg⟩
    have h2m : 2 * ((k - 1) / 2) = k - 1 := by
      obtain ⟨m, rfl⟩ := hodd; omega
    have hb_pow : b ^ (k - 1) = 1 := by
      ext
      rw [Units.val_pow_eq_pow_val, Units.val_one, ← h2m, mul_comm, pow_mul, hneg]
      ring
    have hexp_dvd : Monoid.exponent (ZMod k)ˣ ∣ (k - 1) := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one hb_pow
    have hsq : Squarefree k := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hsqp
      have hsq' : p ^ 2 ∣ k := by simpa [sq] using hsqp
      have hpdvd_exp : p ∣ Monoid.exponent (ZMod k)ˣ := prime_dvd_exponent_of_sq_dvd hp hodd hsq'
      have hpdvd_km1 : p ∣ k - 1 := dvd_trans hpdvd_exp hexp_dvd
      have hpdvd_k : p ∣ k := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hsq'
      have hpdvd_1 : p ∣ 1 := by
        have hsub : k - (k - 1) = 1 := by omega
        rw [← hsub]
        exact Nat.dvd_sub hpdvd_k hpdvd_km1
      exact hp.not_dvd_one hpdvd_1
    refine ⟨hsq, fun p hp hp_dvd => ?_⟩
    have hp_odd : p ≠ 2 := by
      intro h2
      rw [h2] at hp_dvd
      obtain ⟨m, rfl⟩ := hodd
      omega
    have hdvd1 : (p - 1) ∣ (k - 1) :=
      dvd_trans (pred_dvd_exponent_of_prime_dvd hp hk0 hp_dvd) hexp_dvd
    refine ⟨hdvd1, fun hndvd => ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    let bp : (ZMod p)ˣ := Units.map (ZMod.castHom hp_dvd (ZMod p)).toMonoidHom b
    obtain ⟨t, ht⟩ := hndvd
    have hbp1 : bp ^ ((k - 1) / 2) = 1 := by
      rw [ht, pow_mul]
      have hfermat : bp ^ (p - 1) = 1 := by
        rw [← Nat.totient_prime hp, ← ZMod.card_units_eq_totient]
        exact pow_card_eq_one
      rw [hfermat, one_pow]
    have h1_eq : (bp.1 : ZMod p) ^ ((k - 1) / 2) = 1 := by
      simpa using congrArg Units.val hbp1
    have hneg_eq : (bp.1 : ZMod p) ^ ((k - 1) / 2) = -1 := by
      have h := congrArg (ZMod.castHom hp_dvd (ZMod p)) hneg
      simpa [bp, map_pow, map_neg, map_one] using h
    have h2zero : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) = -1 := h1_eq.symm.trans hneg_eq
      linear_combination this
    have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2zero)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
    have hge : 2 ≤ p := hp.two_le
    omega

end A329799Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a329799.main :=
  A329799Proof.solve
