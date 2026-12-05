import OMAStatements.S_arxiv_2004_12048

namespace OMA.Proof_arxiv_2004_12048

open OMA.S_arxiv_2004_12048

private theorem unit_of_ne (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (w : ZMod (p ^ k))
    (h : (ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)) w ≠ 0) : IsUnit w := by
  have h0 : ((w.val : ℕ) : ZMod p) ≠ 0 := by
    have : ((ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)) ((w.val : ℕ) : ZMod (p ^ k)))
        = ((w.val : ℕ) : ZMod p) := map_natCast _ _
    rw [← this, ZMod.natCast_zmod_val]; exact h
  have hc : Nat.Coprime w.val (p ^ k) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Fact.out]
    intro hd; exact h0 ((ZMod.natCast_eq_zero_iff _ _).2 hd)
  have := (ZMod.isUnit_iff_coprime w.val (p ^ k)).2 hc
  rwa [ZMod.natCast_zmod_val] at this

private theorem two_ne (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h2
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)

private theorem sq_cases (p k : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hk : 1 ≤ k) (x y : ZMod (p ^ k))
    (hx : (ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)) x ≠ 0) (h : y ^ 2 = x ^ 2) :
    y = x ∨ y = -x := by
  set c := ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) with hc
  have h2 := two_ne p hp
  have hprod : (y - x) * (y + x) = 0 := by
    have : (y - x) * (y + x) = y ^ 2 - x ^ 2 := by ring
    rw [this, h, sub_self]
  by_cases hy : c (y - x) = 0
  · left
    have : c (y + x) ≠ 0 := by
      have : y + x = (y - x) + 2 * x := by ring
      rw [this, map_add, hy, zero_add, map_mul, map_ofNat]
      exact mul_ne_zero h2 hx
    have hu := unit_of_ne p k hk _ this
    exact sub_eq_zero.1 ((hu.mul_left_eq_zero).1 hprod)
  · right
    have hu := unit_of_ne p k hk _ hy
    exact eq_neg_of_add_eq_zero_left ((hu.mul_right_eq_zero).1 hprod)

private theorem hensel (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a)
    (h1 : ∃ x : ℤ, (p : ℤ) ∣ x ^ 2 - a) : ∀ k : ℕ, 1 ≤ k → ∃ x : ℤ, (p : ℤ) ^ k ∣ x ^ 2 - a := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simpa using h1
  | succ k hk ih =>
    obtain ⟨x, c, hc⟩ := ih
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
    have hp1 : (p : ℤ) ∣ x ^ 2 - a := by
      obtain ⟨y, hy⟩ := h1
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact ⟨c * p ^ k', by rw [hc]; ring⟩
    have hpx : ¬ (p : ℤ) ∣ x := by
      intro hd
      apply ha
      have := dvd_sub (dvd_pow hd two_ne_zero) hp1
      simpa using this
    have hp2 : ¬ (p : ℤ) ∣ 2 := by
      intro hd
      have : p ∣ 2 := by exact_mod_cast hd
      exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)
    have hcop : IsCoprime (p : ℤ) (2 * x) := by
      rw [hpz.irreducible.coprime_iff_not_dvd]
      intro hd
      rcases hpz.dvd_or_dvd hd with h | h
      · exact hp2 h
      · exact hpx h
    obtain ⟨u, v, huv⟩ := hcop
    refine ⟨x + (-c * v) * p ^ k, ?_⟩
    have e : (x + (-c * v) * (p:ℤ) ^ k) ^ 2 - a =
        (p:ℤ) ^ (k + 1) * (c * u) + ((-c * v) ^ 2 * (p:ℤ) ^ (2 * k - (k + 1))) * (p:ℤ) ^ (k + 1) := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have : 2 * (k' + 1) - (k' + 1 + 1) = k' := by omega
      rw [this]
      have h3 : x ^ 2 - a = (p:ℤ) ^ (k' + 1) * c := hc
      have h4 : (p:ℤ) * u = 1 - 2 * x * v := by linear_combination huv
      calc (x + (-c * v) * (p:ℤ) ^ (k' + 1)) ^ 2 - a
          = (x ^ 2 - a) + 2 * x * (-c * v) * (p:ℤ) ^ (k' + 1) + (-c * v) ^ 2 * (p:ℤ) ^ (2 * (k' + 1)) := by ring
        _ = _ := by
          rw [h3]
          have : (p:ℤ) ^ (2 * (k' + 1)) = (p:ℤ) ^ k' * (p:ℤ) ^ (k' + 1 + 1) := by ring
          rw [this]
          linear_combination (-((p:ℤ) ^ (k' + 1) * c)) * h4
    rw [e]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_left _ _)

private theorem cast_pow (p k : ℕ) (x a : ℤ) (h : (p : ℤ) ^ k ∣ x ^ 2 - a) :
    ((x : ZMod (p ^ k))) ^ 2 = (a : ZMod (p ^ k)) := by
  have : ((x ^ 2 - a : ℤ) : ZMod (p ^ k)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast h
  push_cast at this
  exact sub_eq_zero.1 this

private theorem coe_iff (x y : ℚ) : (x : AddCircle (1:ℚ)) = y ↔ ∃ n : ℤ, x - y = n := by
  rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub]
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by simpa using hn.symm⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by simpa using hn.symm⟩

private theorem q_eq_iff (p r m : ℕ) [NeZero p] (a b : ZMod (p ^ r)) :
    q p r m a = q p r m b ↔ (m : ZMod (p ^ r)) * a ^ 2 = m * b ^ 2 := by
  have hP : ((p : ℚ) ^ r) ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne p)
  unfold q
  rw [coe_iff]
  have key : (m : ZMod (p ^ r)) * a ^ 2 = m * b ^ 2 ↔
      ((p ^ r : ℕ) : ℤ) ∣ ((m * a.val ^ 2 : ℕ) : ℤ) - ((m * b.val ^ 2 : ℕ) : ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    push_cast
    simp
    exact eq_comm
  rw [key]
  constructor
  · rintro ⟨n, hn⟩
    have h2 : ((m * a.val ^ 2 : ℕ) : ℚ) - ((m * b.val ^ 2 : ℕ) : ℚ) = (p : ℚ) ^ r * n := by
      field_simp at hn; linarith
    refine ⟨n, ?_⟩
    exact_mod_cast h2
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2 : ((m * a.val ^ 2 : ℕ) : ℚ) - ((m * b.val ^ 2 : ℕ) : ℚ) = (p : ℚ) ^ r * n := by
      exact_mod_cast hn
    field_simp
    linarith

private theorem part1 (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (k : ℕ) (hk : 1 ≤ k) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    (legendreSym p a = -1 → ∀ x : ZMod (p ^ k), x ^ 2 ≠ (a : ZMod (p ^ k))) ∧
      (legendreSym p a = 1 → ∃ x : ZMod (p ^ k), x ≠ -x ∧
        {y : ZMod (p ^ k) | y ^ 2 = (a : ZMod (p ^ k))} = {x, -x}) := by
  have hk0 : k ≠ 0 := by omega
  set c := ZMod.castHom (dvd_pow_self p hk0) (ZMod p) with hc
  have ha0 : (a : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hca : c (a : ZMod (p ^ k)) = (a : ZMod p) := map_intCast _ _
  constructor
  · intro h x hx
    rw [legendreSym.eq_neg_one_iff] at h
    apply h
    refine ⟨c x, ?_⟩
    rw [← hca, ← hx, map_pow, sq]
  · intro h
    rw [legendreSym.eq_one_iff p ha0] at h
    obtain ⟨t, ht⟩ := h
    have h1 : ∃ x : ℤ, (p : ℤ) ∣ x ^ 2 - a := by
      refine ⟨(t.val : ℤ), ?_⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ht]; ring
    obtain ⟨x, hx⟩ := hensel p hp a ha h1 k hk
    have hx2 := cast_pow p k x a hx
    have hcx : c (x : ZMod (p ^ k)) ≠ 0 := by
      intro h0
      apply ha0
      rw [← hca, ← hx2, map_pow, h0]; simp
    refine ⟨(x : ZMod (p ^ k)), ?_, ?_⟩
    · intro h
      have : (2 : ZMod (p ^ k)) * x = 0 := by rw [two_mul]; nth_rewrite 1 [h]; simp
      have := congrArg c this
      rw [map_mul, map_ofNat, map_zero] at this
      exact mul_ne_zero (two_ne p hp) hcx this
    · ext y
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hy
        exact sq_cases p k hp hk _ y hcx (by rw [hy, hx2])
      · rintro (rfl | rfl)
        · exact hx2
        · rw [neg_sq]; exact hx2

private theorem part2 (p r m : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hr : 1 ≤ r) (hm1 : 1 ≤ m) (hmp : m < p) :
    {f : ZMod (p ^ r) ≃+ ZMod (p ^ r) | ∀ a, q p r m (f a) = q p r m a} =
        {AddEquiv.refl _, AddEquiv.neg _} ∧
      AddEquiv.refl (ZMod (p ^ r)) ≠ AddEquiv.neg _ := by
  have hr0 : r ≠ 0 := by omega
  set c := ZMod.castHom (dvd_pow_self p hr0) (ZMod p) with hc
  have hmu : IsUnit (m : ZMod (p ^ r)) := by
    rw [ZMod.isUnit_iff_coprime]
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Fact.out]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hc1 : c 1 ≠ 0 := by rw [map_one]; exact one_ne_zero
  constructor
  · ext f
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hfa : ∀ a, f a = a * f 1 := by
      intro a
      conv_lhs => rw [← ZMod.natCast_zmod_val a, ← nsmul_one, map_nsmul, nsmul_eq_mul]
      rw [ZMod.natCast_zmod_val]
    constructor
    · intro hf
      have h1 := (q_eq_iff p r m _ _).1 (hf 1)
      have h2 : (f 1) ^ 2 = 1 ^ 2 := hmu.mul_right_injective (by simpa using h1)
      rcases sq_cases p r hp hr _ _ hc1 h2 with h | h
      · left
        exact AddEquiv.ext fun a => by rw [hfa, h]; simp
      · right
        exact AddEquiv.ext fun a => by rw [hfa, h]; simp
    · rintro (rfl | rfl)
      · intro a; rfl
      · intro a
        rw [q_eq_iff]
        simp
  · intro h
    have := congrArg (fun f : ZMod (p ^ r) ≃+ ZMod (p ^ r) => f 1) h
    simp only [AddEquiv.refl_apply, AddEquiv.neg_apply] at this
    have h2 : (2 : ZMod (p ^ r)) = 0 := by
      have : (1 : ZMod (p ^ r)) + 1 = 0 := by
        calc (1 : ZMod (p ^ r)) + 1 = -1 + 1 := by rw [← this]
          _ = 0 := by simp
      rw [← this]; norm_num
    have := congrArg c h2
    rw [map_ofNat, map_zero] at this
    exact two_ne p hp this

end OMA.Proof_arxiv_2004_12048

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_12048.main :=
  ⟨fun p _ hp k hk a ha => OMA.Proof_arxiv_2004_12048.part1 p hp k hk a ha,
    fun p r m _ hp hr hm1 hmp _ => OMA.Proof_arxiv_2004_12048.part2 p r m hp hr hm1 hmp⟩
