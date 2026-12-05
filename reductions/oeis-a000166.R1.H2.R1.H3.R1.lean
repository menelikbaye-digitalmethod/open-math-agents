import OMAReductions.R_oeis_a000166_R1_H2_R1

-- Reduction oeis-a000166.R1.H2.R1.H3.R1 of step oeis-a000166.R1.H2.R1.H3
-- Credit: @joe-salamy-2
--
-- The ramified cofactor step `numDerangements (n-2) + numDerangements (n-1) != 121*u*w^2`
-- splits by the three-adic shape of the squarefree part `u` of `n - 1`, with the same two
-- proved extras as the sibling reduction `oeis-a000166.R1.H2.R1.H2.R1`:
--  * `1 < u`: `n - 1` is not a square, because `n % 8 = 4` or `6` leaves `n - 1` equal to
--    `3` or `5` modulo eight, and squares are `0`, `1` or `4`.
--  * the support filter: a prime `p | u` satisfies `numDerangements (p-1) = 1 (mod p)`, and the
--    kernel-checked table `good600` (linear-time residue recurrence `dm`) leaves only `3` and
--    `11` below 600; here `11 | n - 1` is impossible because `n % 121` is `31` or `38`, so
--    `n % 11` is `9` or `5`.  Every prime factor of `u` therefore exceeds 600, except possibly 3.

namespace OMA.R_oeis_a000166_R1_H2_R1_H3_R1

/-! ## A linear-time modular evaluator for the derangement numbers -/

/-- `numDerangements n` modulo `m`, computed by the one-accumulator recurrence, so that the
kernel evaluates it in time linear in `n` (no pair of values is recomputed). -/
private def dm (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => ((k + 1) * dm m k + (if (k + 1) % 2 = 0 then 1 else m - 1)) % m

theorem dm_lt {m : ℕ} (hm : 2 ≤ m) (n : ℕ) : dm m n < m := by
  induction n with
  | zero => simp only [dm]; omega
  | succ k ih => simp only [dm]; exact Nat.mod_lt _ (by omega)

theorem dm_cast {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    ((dm m n : ℕ) : ZMod m) = ((numDerangements n : ℕ) : ZMod m) := by
  induction n with
  | zero => simp only [dm, numDerangements_zero, Nat.cast_one]
  | succ k ih =>
    have hs : ((numDerangements (k + 1) : ℕ) : ZMod m)
        = ((k : ZMod m) + 1) * ((numDerangements k : ℕ) : ZMod m) - (-1 : ZMod m) ^ k := by
      have h1 := numDerangements_succ k
      have h2 := congrArg (fun z : ℤ => (z : ZMod m)) h1
      push_cast at h2
      simpa using h2
    rw [hs, ← ih]
    rcases Nat.even_or_odd (k + 1) with he | ho
    · have hk : Odd k := by obtain ⟨j, hj⟩ := he; exact ⟨j - 1, by omega⟩
      have hmod : (k + 1) % 2 = 0 := by obtain ⟨j, hj⟩ := he; omega
      have hdm : dm m (k + 1) = ((k + 1) * dm m k + 1) % m := by
        simp only [dm]; rw [if_pos hmod]
      rw [hdm, ZMod.natCast_mod, Odd.neg_one_pow hk]
      push_cast
      ring
    · have hk : Even k := by obtain ⟨j, hj⟩ := ho; exact ⟨j, by omega⟩
      have hmod : (k + 1) % 2 ≠ 0 := by obtain ⟨j, hj⟩ := ho; omega
      have hm1 : ((m - 1 : ℕ) : ZMod m) = -1 := by
        have h1 : (1 : ℕ) ≤ m := by omega
        rw [Nat.cast_sub h1, ZMod.natCast_self]
        ring
      have hdm : dm m (k + 1) = ((k + 1) * dm m k + (m - 1)) % m := by
        simp only [dm]; rw [if_neg hmod]
      rw [hdm, ZMod.natCast_mod, Even.neg_one_pow hk]
      push_cast
      rw [hm1]
      ring

theorem dm_eq_mod {m : ℕ} (hm : 2 ≤ m) (n : ℕ) : numDerangements n % m = dm m n := by
  have h := dm_cast hm n
  have h2 : dm m n % m = numDerangements n % m :=
    (ZMod.natCast_eq_natCast_iff' (dm m n) (numDerangements n) m).mp h
  rw [Nat.mod_eq_of_lt (dm_lt hm n)] at h2
  exact h2.symm

set_option maxHeartbeats 10000000 in
/-- Every prime up to 600 other than 3 and 11 has `numDerangements (p-1)` not congruent to
one modulo `p`: the only "derangement-Wieferich" primes below 600 are 3 and 11. -/
theorem good600 : ∀ p : Fin 601, (p : ℕ).Prime → 2 < (p : ℕ) → (p : ℕ) ≠ 3 → (p : ℕ) ≠ 11 →
    dm (p : ℕ) ((p : ℕ) - 1) ≠ 1 := by decide +kernel

/-- The same table read at a natural-number prime. -/
theorem good600nat {p : ℕ} (hp : p.Prime) (h2 : 2 < p) (h3 : p ≠ 3) (h11 : p ≠ 11)
    (hle : p ≤ 600) : dm p (p - 1) ≠ 1 :=
  fun h => good600 ⟨p, by omega⟩ hp h2 h3 h11 h

/-- A prime satisfying the Wieferich-type condition `D (p-1) = 1` modulo `p` and below 600 is
3 or 11. -/
theorem prime_small {p : ℕ} (hp : p.Prime) (hle : p ≤ 600)
    (hex : ((-1 : ℤ) ^ (p - 1) * (numDerangements (p - 1) : ℤ)) ≡ 1 [ZMOD (p : ℤ)]) :
    p = 3 ∨ p = 11 := by
  by_contra h
  rw [not_or] at h
  obtain ⟨h3, h11⟩ := h
  rcases hp.eq_two_or_odd' with h2 | hodd
  · subst h2
    exact absurd hex (by decide +kernel)
  · have h2p : 2 < p := by obtain ⟨j, hj⟩ := hodd; have := hp.two_le; omega
    have hev : Even (p - 1) := by obtain ⟨j, hj⟩ := hodd; exact ⟨j, by omega⟩
    rw [Even.neg_one_pow hev, one_mul] at hex
    have hMOD : numDerangements (p - 1) % p = 1 % p := Int.natCast_modEq_iff.mp hex
    rw [dm_eq_mod (m := p) (by omega) (p - 1), Nat.mod_eq_of_lt (by omega : 1 < p)] at hMOD
    exact good600nat hp h2p h3 h11 (by omega) hMOD

/-- Squares modulo eight. -/
theorem sq8 : ∀ r : Fin 8, ((r : ℕ) ^ 2 % 8 = 0 ∨ (r : ℕ) ^ 2 % 8 = 1 ∨ (r : ℕ) ^ 2 % 8 = 4) := by
  decide +kernel

theorem sq_mod_eight (v : ℕ) : v ^ 2 % 8 = 0 ∨ v ^ 2 % 8 = 1 ∨ v ^ 2 % 8 = 4 := by
  rw [Nat.pow_mod]
  exact sq8 ⟨v % 8, Nat.mod_lt _ (by norm_num)⟩

def H1 : Prop := ∀ n u v w : ℕ,
  10000 < n → Even n → (n % 8 = 4 ∨ n % 8 = 6) →
  (∀ p : ℕ, p ≤ 71 → p.Prime →
    p ∣ numDerangements (n % p) → p^2 ∣ numDerangements (n % p^2)) →
  (∀ p : ℕ, (p=2 ∨ p=5 ∨ p=7 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29) →
    p ∣ n-1 → p^2 ∣ n-1) →
  (∀ d : ℕ, d ∣ n-3 → d%8=1 ∨ d%8=3) →
  (∀ d : ℕ, d ∣ n-5 → d%11 ∈ ({0,1,3,4,5,9}:Finset ℕ)) →
  (∀ d : ℕ, d ∣ n-7 → (if d%8=1 ∨ d%8=7 then (1:ℤ) else -1) * jacobiSym (d:ℤ) 103 ≠ -1) →
  (n%103=7 → n%8=4 ∧ n%10609=4642) →
  Squarefree u → n-1=u*v^2 → (∀ p : ℕ, p.Prime → p ∣ u →
      ((-1:ℤ)^(p-1) * numDerangements (p-1)) ≡ 1 [ZMOD (p:ℤ)]) →
  n%121 ∈ ({31,38}:Finset ℕ) → 1<u*v*(11*w) →
  1 < u → (∀ p : ℕ, p.Prime → p ∣ u → p = 3 ∨ 600 < p) →
  u = 3 →
  numDerangements (n-2)+numDerangements (n-1) ≠ 121*u*w^2

def H2 : Prop := ∀ n u v w : ℕ,
  10000 < n → Even n → (n % 8 = 4 ∨ n % 8 = 6) →
  (∀ p : ℕ, p ≤ 71 → p.Prime →
    p ∣ numDerangements (n % p) → p^2 ∣ numDerangements (n % p^2)) →
  (∀ p : ℕ, (p=2 ∨ p=5 ∨ p=7 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29) →
    p ∣ n-1 → p^2 ∣ n-1) →
  (∀ d : ℕ, d ∣ n-3 → d%8=1 ∨ d%8=3) →
  (∀ d : ℕ, d ∣ n-5 → d%11 ∈ ({0,1,3,4,5,9}:Finset ℕ)) →
  (∀ d : ℕ, d ∣ n-7 → (if d%8=1 ∨ d%8=7 then (1:ℤ) else -1) * jacobiSym (d:ℤ) 103 ≠ -1) →
  (n%103=7 → n%8=4 ∧ n%10609=4642) →
  Squarefree u → n-1=u*v^2 → (∀ p : ℕ, p.Prime → p ∣ u →
      ((-1:ℤ)^(p-1) * numDerangements (p-1)) ≡ 1 [ZMOD (p:ℤ)]) →
  n%121 ∈ ({31,38}:Finset ℕ) → 1<u*v*(11*w) →
  1 < u → (∀ p : ℕ, p.Prime → p ∣ u → p = 3 ∨ 600 < p) →
  3 ∣ u → u ≠ 3 →
  numDerangements (n-2)+numDerangements (n-1) ≠ 121*u*w^2

def H3 : Prop := ∀ n u v w : ℕ,
  10000 < n → Even n → (n % 8 = 4 ∨ n % 8 = 6) →
  (∀ p : ℕ, p ≤ 71 → p.Prime →
    p ∣ numDerangements (n % p) → p^2 ∣ numDerangements (n % p^2)) →
  (∀ p : ℕ, (p=2 ∨ p=5 ∨ p=7 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29) →
    p ∣ n-1 → p^2 ∣ n-1) →
  (∀ d : ℕ, d ∣ n-3 → d%8=1 ∨ d%8=3) →
  (∀ d : ℕ, d ∣ n-5 → d%11 ∈ ({0,1,3,4,5,9}:Finset ℕ)) →
  (∀ d : ℕ, d ∣ n-7 → (if d%8=1 ∨ d%8=7 then (1:ℤ) else -1) * jacobiSym (d:ℤ) 103 ≠ -1) →
  (n%103=7 → n%8=4 ∧ n%10609=4642) →
  Squarefree u → n-1=u*v^2 → (∀ p : ℕ, p.Prime → p ∣ u →
      ((-1:ℤ)^(p-1) * numDerangements (p-1)) ≡ 1 [ZMOD (p:ℤ)]) →
  n%121 ∈ ({31,38}:Finset ℕ) → 1<u*v*(11*w) →
  1 < u → (∀ p : ℕ, p.Prime → p ∣ u → p = 3 ∨ 600 < p) →
  ¬ 3 ∣ u →
  numDerangements (n-2)+numDerangements (n-1) ≠ 121*u*w^2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000166_R1_H2_R1.H3 := by
  intro h1 h2 h3 n u v w hlarge he h8 hbits hsmall hthree hfive hseven h103 hsf hshape hroot h121
    hbig
  have hdvd : u ∣ n - 1 := ⟨v ^ 2, hshape⟩
  have hu1 : 1 < u := by
    rcases Nat.eq_zero_or_pos u with h0 | hpos
    · rw [h0, zero_mul] at hshape
      omega
    · by_contra hle
      have hu : u = 1 := by omega
      rw [hu, one_mul] at hshape
      have hn : n = v ^ 2 + 1 := by omega
      rcases sq_mod_eight v with h | h | h
      · have hn8 : n % 8 = 1 := by rw [hn, Nat.add_mod, h]
        rw [hn8] at h8; omega
      · have hn8 : n % 8 = 2 := by rw [hn, Nat.add_mod, h]
        rw [hn8] at h8; omega
      · have hn8 : n % 8 = 5 := by rw [hn, Nat.add_mod, h]
        rw [hn8] at h8; omega
  have hsupp : ∀ p : ℕ, p.Prime → p ∣ u → p = 3 ∨ 600 < p := by
    intro p hp hpu
    have hpe : ((-1 : ℤ) ^ (p - 1) * (numDerangements (p - 1) : ℤ)) ≡ 1 [ZMOD (p : ℤ)] :=
      hroot p hp hpu
    rcases Nat.lt_or_ge 600 p with hlt | hge
    · exact Or.inr hlt
    · rcases prime_small hp (by omega) hpe with h | h
      · exact Or.inl h
      · exfalso
        have hd11 : 11 ∣ n - 1 := (h ▸ hpu).trans hdvd
        have h121' : n % 121 = 31 ∨ n % 121 = 38 := by simpa using h121
        have h11' : n % 11 = 9 ∨ n % 11 = 5 := by
          have hmod : n % 121 % 11 = n % 11 := Nat.mod_mod_of_dvd n (by norm_num : 11 ∣ 121)
          rcases h121' with h' | h'
          · left
            calc n % 11 = n % 121 % 11 := hmod.symm
              _ = 31 % 11 := by rw [h']
              _ = 9 := by norm_num
          · right
            calc n % 11 = n % 121 % 11 := hmod.symm
              _ = 38 % 11 := by rw [h']
              _ = 5 := by norm_num
        have hstep : (1 + (n - 1)) % 11 = 1 := by
          have h' : (1 + (n - 1)) % 11 = (1 + 0) % 11 :=
            Nat.ModEq.add_left 1 (Nat.modEq_zero_iff_dvd.mpr hd11)
          exact h'
        have hn : n = 1 + (n - 1) := by omega
        have h1 : n % 11 = 1 := by rw [hn]; exact hstep
        rcases h11' with h' | h' <;> omega
  by_cases h3u : 3 ∣ u
  · by_cases hu3 : u = 3
    · exact h1 n u v w hlarge he h8 hbits hsmall hthree hfive hseven h103 hsf hshape hroot h121
        hbig hu1 hsupp hu3
    · exact h2 n u v w hlarge he h8 hbits hsmall hthree hfive hseven h103 hsf hshape hroot h121
        hbig hu1 hsupp h3u hu3
  · exact h3 n u v w hlarge he h8 hbits hsmall hthree hfive hseven h103 hsf hshape hroot h121
      hbig hu1 hsupp h3u

end OMA.R_oeis_a000166_R1_H2_R1_H3_R1
