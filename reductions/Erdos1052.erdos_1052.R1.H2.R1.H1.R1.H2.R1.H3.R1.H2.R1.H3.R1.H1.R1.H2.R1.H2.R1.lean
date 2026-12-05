import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1

/-!
For a prime factor of a dyadic source, follow odd prime divisors of its successor,
omitting 5. The unitary divisor sum gives each such divisor at most one parent,
and a prime in the source has no parent. Thus the number of terminal primes
reached from the source bounds the number of its distinct prime factors.
There is one prime for each earlier layer and a pair at the top. After
discarding the terminal 3, the remaining terminals still bound the height.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2
-- Credit: @yuka30240

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1

open Finset

/-- One prime from each earlier layer and both top primes have distinct places in the source. -/
private theorem source_count {q j r s : ℕ} (hq : q.Prime) (h6 : q % 6 = 1)
    (hr : r.Prime) (hs : s.Prime) (hsr : s ≠ r)
    (hrY : r ∣ 2 ^ (q ^ (j + 1)) + 1) (hsY : s ∣ 2 ^ (q ^ (j + 1)) + 1)
    (ordR : orderOf (2 : ZMod r) = 2 * q ^ (j + 1))
    (ordS : orderOf (2 : ZMod s) = 2 * q ^ (j + 1)) :
    j + 2 ≤ (2 ^ (q ^ (j + 1)) + 1).primeFactors.card := by
  classical
  let Y := 2 ^ (q ^ (j + 1)) + 1
  have ho : Odd q := Nat.odd_iff.mpr (by omega)
  have Ypos : 0 < Y := by dsimp [Y]; positivity
  have witness (i : ℕ) (hi : i ∈ range j) :
      ∃ p ∈ Y.primeFactors, orderOf (2 : ZMod p) = 2 * q ^ (i + 1) := by
    have hij := mem_range.mp hi
    have hd : q ^ (i + 1) ∣ q ^ (j + 1) := pow_dvd_pow q (by omega)
    obtain ⟨p, hp, _, hpY, ord, _⟩ := FivePrimePower.layer_witness ho.pow hq h6 i hd
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpY, Ypos.ne'⟩, ord⟩
  choose! f hf hord using witness
  have inj : Set.InjOn f (range j : Finset ℕ) := by
    intro i hi k hk heq
    have oi := hord i hi
    rw [heq, hord k hk] at oi
    have h := Nat.pow_right_injective hq.two_le (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) oi)
    omega
  have outside {p : ℕ} (op : orderOf (2 : ZMod p) = 2 * q ^ (j + 1)) :
      p ∉ (range j).image f := by
    rintro hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    rw [hord i hi] at op
    have h := Nat.pow_right_injective hq.two_le (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) op)
    have hij := mem_range.mp hi
    omega
  have ss : s ∉ insert r ((range j).image f) := by simp [hsr, outside ordS]
  have subset : insert s (insert r ((range j).image f)) ⊆ Y.primeFactors := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact Nat.mem_primeFactors.mpr ⟨hs, hsY, Ypos.ne'⟩
    rcases mem_insert.mp hp with rfl | hp
    · exact Nat.mem_primeFactors.mpr ⟨hr, hrY, Ypos.ne'⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact hf i hi
  simpa only [card_insert_of_notMem ss, card_insert_of_notMem (outside ordR),
    card_image_of_injOn inj, card_range] using card_le_card subset

/-- Assign one child to each nonterminal vertex. These children are distinct nonroots. -/
private theorem roots_le_terminals (V R : Finset ℕ) (edge : ℕ → ℕ → Prop)
    (roots : R ⊆ V)
    (closed : ∀ p ∈ V, ∀ c, edge p c → c ∈ V)
    (unique : ∀ p ∈ V, ∀ p' ∈ V, ∀ c, edge p c → edge p' c → p = p')
    (noParent : ∀ c ∈ R, ∀ p ∈ V, ¬ edge p c) :
    ∀ L : Finset ℕ, (∀ t, t ∈ L ↔ t ∈ V ∧ ∀ c, ¬ edge t c) → R.card ≤ L.card := by
  classical
  intro L hL
  have sub : L ⊆ V := fun t ht => ((hL t).mp ht).1
  have child (p : ℕ) (hp : p ∈ V \ L) : ∃ c, edge p c := by
    obtain ⟨hv, hl⟩ := mem_sdiff.mp hp
    by_contra! h
    exact hl ((hL p).mpr ⟨hv, h⟩)
  choose! f hf using child
  have bound : (V \ L).card ≤ (V \ R).card := by
    apply card_le_card_of_injOn f
    · intro p hp
      have hv := (mem_sdiff.mp hp).1
      exact mem_sdiff.mpr ⟨closed p hv _ (hf p hp), fun hr => noParent _ hr p hv (hf p hp)⟩
    · intro p hp p' hp' eq
      exact unique p (mem_sdiff.mp hp).1 p' (mem_sdiff.mp hp').1 _
        (eq ▸ hf p hp) (hf p' hp')
  have left := card_sdiff_add_card_eq_card sub
  have right := card_sdiff_add_card_eq_card roots
  omega

/-- A common divisor of the two positive exponents would write the prime as a proper
power minus one with a base divisible by five. -/
private theorem smooth_coprime {t u v : ℕ} (ht : t.Prime) (hv : 0 < v)
    (fac : t + 1 = 2 ^ u * 5 ^ v) : u.Coprime v := by
  change u.gcd v = 1
  by_contra hg
  let g := u.gcd v
  obtain ⟨i, hi⟩ : g ∣ u := Nat.gcd_dvd_left u v
  obtain ⟨k, hk⟩ : g ∣ v := Nat.gcd_dvd_right u v
  have hkpos : k ≠ 0 := by rintro rfl; simp at hk; omega
  have power : (2 ^ i * 5 ^ k) ^ g = t + 1 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm i g, Nat.mul_comm k g, ← hi, ← hk, ← fac]
  have hp : ((2 ^ i * 5 ^ k) ^ g - 1).Prime := by rwa [power, Nat.add_sub_cancel]
  have eq := (Nat.prime_of_pow_sub_one_prime hg hp).1
  have five : 5 ∣ 2 ^ i * 5 ^ k := (dvd_pow_self 5 hkpos).mul_left _
  rw [eq] at five
  exact (by decide : ¬ 5 ∣ 2) five

/-- Count the Mersenne primes above 3 reached by a nonempty path from the source. -/
def H1 : Prop :=
  ∃ B : ℕ → ℕ, ∀ n q j : ℕ, let a := padicValNat 2 n; let e := n.factorization 5
    let Y := 2 ^ (q ^ (j + 1)) + 1
    Erdos1052.IsUnitaryPerfect n → (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    Odd a → (∀ d, d ∣ a → d % 6 = 1) → a % 14 ≠ 7 →
    1024 ∣ e → e % 4096 ≠ 2048 → e % 16384 ≠ 8192 → e % 65536 ≠ 32768 →
    q.Prime → 1200 < q → 1 ≤ j → q ^ (j + 1) ∣ a →
    ¬ (Y / (2 ^ (q ^ j) + 1)).Prime →
    ∀ T : Finset ℕ, (∀ t ∈ T, t.Prime ∧ (∃ u, u.Prime ∧ 2 < u ∧ t + 1 = 2 ^ u) ∧
      ∃ r ∈ Y.primeFactors, Relation.TransGen
        (fun p c : ℕ => c.Prime ∧ c ≠ 2 ∧ c ≠ 5 ∧ c ∣ p + 1) r t) → T.card ≤ B q

/-- Count the reachable primes with a successor supported on both 2 and 5. -/
def H2 : Prop :=
  ∃ B : ℕ → ℕ, ∀ n q j : ℕ, let a := padicValNat 2 n; let e := n.factorization 5
    let Y := 2 ^ (q ^ (j + 1)) + 1
    Erdos1052.IsUnitaryPerfect n → (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    Odd a → (∀ d, d ∣ a → d % 6 = 1) → a % 14 ≠ 7 →
    1024 ∣ e → e % 4096 ≠ 2048 → e % 16384 ≠ 8192 → e % 65536 ≠ 32768 →
    q.Prime → 1200 < q → 1 ≤ j → q ^ (j + 1) ∣ a →
    ¬ (Y / (2 ^ (q ^ j) + 1)).Prime →
    ∀ T : Finset ℕ, (∀ t ∈ T, t.Prime ∧
      (∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u.Coprime v ∧ Odd (u + v) ∧ t + 1 = 2 ^ u * 5 ^ v) ∧
      ∃ r ∈ Y.primeFactors, Relation.ReflTransGen
        (fun p c : ℕ => c.Prime ∧ c ≠ 2 ∧ c ≠ 5 ∧ c ∣ p + 1) r t) → T.card ≤ B q

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  classical
  rintro ⟨B, hM⟩ ⟨D, hF⟩
  refine ⟨fun q => q ^ (B q + D q), ?_⟩
  dsimp only
  intro n hn hs he _ _ hd h14 _ h1024 h4096 h16384 h65536 ha _ _ _ _ _
    q j r hq hlarge h6 hj hpow hr hrC ordR _ _ composite s hsp hsC hsr ordS _ _
  let a := padicValNat 2 n
  let Y := 2 ^ (q ^ (j + 1)) + 1
  let R := Y.primeFactors
  let P := (n.primeFactors.erase 2).erase 5
  let edge := fun p c : ℕ => c.Prime ∧ c ≠ 2 ∧ c ≠ 5 ∧ c ∣ p + 1
  let V := P.filter fun p => ∃ r ∈ R, Relation.ReflTransGen edge r p
  let L := V.filter fun p => ∀ c, ¬ edge p c
  have liftY : Y ∣ 2 ^ a + 1 := OddFiveEndpoint.pow_add_one_dvd_of_dvd ha hpow
  obtain ⟨hP, _, balance⟩ := OddFiveStructure.odd_balance hn hs
  obtain ⟨closed, seed, unique, exclusive, _⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.hK5 _) balance
  have rootmem (p : ℕ) (hp : p ∈ R) : p ∈ P := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have dp := (Nat.dvd_of_mem_primeFactors hp).trans liftY
    have htwo : p ≠ 2 := by
      rintro rfl
      have dpow : 2 ∣ 2 ^ a := dvd_pow_self 2 ha.pos.ne'
      exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_right dpow).mp dp)
    have hfive : p ≠ 5 := by
      rintro rfl
      have mod5 := OddFiveCompanion.pow_two_odd_mod_five ha
      have zero := Nat.mod_eq_zero_of_dvd dp
      change (2 ^ padicValNat 2 n + 1) % 5 = 0 at zero
      omega
    exact seed p pr htwo (by simpa using hfive) dp
  have rootV : R ⊆ V := fun p hp =>
    mem_filter.mpr ⟨rootmem p hp, p, hp, Relation.ReflTransGen.refl⟩
  have vmem {p : ℕ} (hp : p ∈ V) : p ∈ P := (mem_filter.mp hp).1
  have toLeaf : R.card ≤ L.card := by
    apply roots_le_terminals V R edge rootV
    · intro p hp c hc
      obtain ⟨r, hr, path⟩ := (mem_filter.mp hp).2
      exact mem_filter.mpr ⟨closed c hc.1 hc.2.1 (by simpa using hc.2.2.1) p (vmem hp)
        hc.2.2.2, r, hr, path.tail hc⟩
    · intro p hp p' hp' c h h'
      exact unique c h.1 h.2.1 (by simpa using h.2.2.1) p (vmem hp) p' (vmem hp')
        h.2.2.2 h'.2.2.2
    · intro c hc p hp h
      exact exclusive c h.1 h.2.1 (by simpa using h.2.2.1)
        ((Nat.dvd_of_mem_primeFactors hc).trans liftY) p (vmem hp) h.2.2.2
    · exact fun _ => mem_filter
  obtain ⟨_, factor, _⟩ := MixedFiveTotient.physical_top_data hn hs (by omega) ha hd h14 hq hpow
  have cofactor : Y / (2 ^ (q ^ j) + 1) ∣ Y := by
    exact ⟨2 ^ (q ^ j) + 1, factor.trans (Nat.mul_comm _ _)⟩
  have count : j + 2 ≤ R.card :=
    source_count hq h6 hr hsp hsr (hrC.trans cofactor) (hsC.trans cofactor) ordR ordS
  let T := L.erase 3
  have nonthree (t : ℕ) (ht : t ∈ T) := ne_of_mem_erase ht
  have info (t : ℕ) (ht : t ∈ T) :
      t.Prime ∧ (∃ r ∈ R, Relation.ReflTransGen edge r t) ∧
      ∃ u v : ℕ, 0 < u ∧ Odd (u + v) ∧ t + 1 = 2 ^ u * 5 ^ v := by
    obtain ⟨hv, terminal⟩ := mem_filter.mp (show t ∈ L from mem_of_mem_erase ht)
    have hp := vmem hv
    have prime := (hP t hp).1
    have residue := (OddFiveStructure.three_budget hP balance ha).2.2 t hp (nonthree t ht)
    exact ⟨prime, (mem_filter.mp hv).2,
      OddFiveStructure.root_shape prime (hP t hp).2 residue (fun c hc h2 dvd => by
        by_contra h5
        exact terminal c ⟨hc, h2, h5, dvd⟩)⟩
  have hm := hM n q j hn hs ha hd h14 h1024 h4096 h16384 h65536 hq hlarge hj hpow composite
  have hf := hF n q j hn hs ha hd h14 h1024 h4096 h16384 h65536 hq hlarge hj hpow composite
  have mersenneBound : (T.filter (fun t => ¬ 5 ∣ t + 1)).card ≤ B q := by
    apply hm
    intro t ht
    obtain ⟨htT, h5⟩ := mem_filter.mp ht
    obtain ⟨prime, ⟨r, hr, path⟩, u, v, _, _, fac⟩ := info t htT
    have vz : v = 0 := by
      by_contra hv
      exact h5 (fac ▸ (dvd_pow_self 5 hv).mul_left _)
    simp only [vz, pow_zero, mul_one] at fac
    have up : u.Prime := Nat.Prime.of_mersenne (by
      change (2 ^ u - 1).Prime
      rwa [← fac, Nat.add_sub_cancel])
    have big : 2 < u := by
      have := up.two_le
      have ht3 := nonthree t htT
      by_contra! h
      have : u = 2 := by omega
      rw [this] at fac
      omega
    refine ⟨prime, ⟨u, up, big, fac⟩, r, hr, ?_⟩
    apply (Relation.reflTransGen_iff_eq_or_transGen.mp path).resolve_left
    rintro rfl
    have eight : 8 ∣ t + 1 := by
      rw [fac]
      exact Nat.pow_dvd_pow 2 (by omega : 3 ≤ u)
    have residues := OddFiveEndpoint.o25_prime_dvd_two_pow_odd_add_one prime
      ((Nat.odd_iff.mpr (by omega) : Odd q).pow (n := j + 1)) (Nat.dvd_of_mem_primeFactors hr)
    omega
  have fiveBound : (T.filter (fun t => 5 ∣ t + 1)).card ≤ D q := by
    apply hf
    intro t ht
    obtain ⟨htT, h5⟩ := mem_filter.mp ht
    obtain ⟨prime, path, u, v, hu, oddUV, fac⟩ := info t htT
    have hv : 0 < v := by
      by_contra! h
      have vz : v = 0 := by omega
      rw [fac, vz, pow_zero, mul_one] at h5
      exact (by decide : ¬ 5 ∣ 2) (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 5) h5)
    exact ⟨prime, ⟨u, v, hu, hv, smooth_coprime prime hv fac, oddUV, fac⟩, path⟩
  have split := T.card_filter_add_card_filter_not (fun t => 5 ∣ t + 1)
  have erase : L.card ≤ T.card + 1 := by
    by_cases ht : 3 ∈ L
    · exact (card_erase_add_one ht).symm.le
    · simp [T, erase_eq_of_notMem ht]
  exact Nat.pow_le_pow_right hq.pos (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
