import OMAStatements.S_mo_511049
import Mathlib.NumberTheory.LucasPrimality

-- Problem: Conjecture related to odd perfect numbers: If $q=8m^2-8m+1$ is prime, then $q\nmid 2^m-1.$
-- Upstream: formal-conjectures statements/mo-511049.lean:0 (declaration OMA.S_mo_511049.main)
-- Disproof by explicit counterexample m = 206549846211, q = 341302711756649609682481.

namespace OMA.Disproof_mo_511049

/-- Binary modular exponentiation by structural recursion on a bit-length fuel `k`. -/
def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | k + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModAux k a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * a) % m

lemma powModAux_spec : ∀ k a e m : ℕ, e < 2 ^ k →
    ((powModAux k a e m : ℕ) : ZMod m) = (a : ZMod m) ^ e
  | 0, a, e, m, he => by
    have h0 : e = 0 := by omega
    subst h0
    simp [powModAux]
  | k + 1, a, e, m, he => by
    unfold powModAux
    split_ifs with h0 h2
    · subst h0
      simp [ZMod.natCast_mod]
    · have hhalf_lt : e / 2 < 2 ^ k := by
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      have ih := powModAux_spec k a (e / 2) m hhalf_lt
      rw [ZMod.natCast_mod, Nat.cast_mul, ih, ← pow_add, ← two_mul]
      have heq : 2 * (e / 2) = e := by omega
      rw [heq]
    · have hhalf_lt : e / 2 < 2 ^ k := by
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      have ih := powModAux_spec k a (e / 2) m hhalf_lt
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ih,
        ← pow_add, ← two_mul, ← pow_succ]
      have heq : 2 * (e / 2) + 1 = e := by omega
      rw [heq]

lemma zmod_pow_eq_one (k a e m : ℕ) (he : e < 2 ^ k) (hcomp : powModAux k a e m = 1) :
    (a : ZMod m) ^ e = 1 := by
  rw [← powModAux_spec k a e m he, hcomp, Nat.cast_one]

lemma zmod_pow_ne_one (k a e m r : ℕ) (he : e < 2 ^ k) (hcomp : powModAux k a e m = r)
    (hr1 : 1 < r) (hrm : r < m) : (a : ZMod m) ^ e ≠ 1 := by
  rw [← powModAux_spec k a e m he, hcomp]
  have hm1 : 1 < m := by omega
  have : Fact (1 < m) := ⟨hm1⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hrm, ZMod.val_one] at hv
  omega

lemma prime_dvd_pow_eq {r p e : ℕ} (hr : r.Prime) (hp : p.Prime) (hd : r ∣ p ^ e) : r = p :=
  (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hd)

lemma prime_587173 : Nat.Prime 587173 := by
  refine lucas_primality 587173 (2 : ZMod 587173) ?_ ?_
  · exact zmod_pow_eq_one 20 2 587172 587173 (by norm_num) rfl
  · intro r hr hd
    have hfac : 587173 - 1 = 2 ^ 2 * 3 * 167 * 293 := by norm_num
    rw [hfac] at hd
    have hp2 : Nat.Prime 2 := by norm_num
    have hp3 : Nat.Prime 3 := by norm_num
    have hp167 : Nat.Prime 167 := by norm_num
    have hp293 : Nat.Prime 293 := by norm_num
    have hcases : r = 2 ∨ r = 3 ∨ r = 167 ∨ r = 293 := by
      rcases hr.dvd_mul.mp hd with h1 | h293
      · rcases hr.dvd_mul.mp h1 with h2 | h167
        · rcases hr.dvd_mul.mp h2 with h2p | h3
          · exact Or.inl (prime_dvd_pow_eq hr hp2 h2p)
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp3).mp h3))
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp167).mp h167)))
      · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hr hp293).mp h293)))
    rcases hcases with rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one 20 2 293586 587173 587172 (by norm_num) rfl (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one 20 2 195724 587173 583661 (by norm_num) rfl (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one 20 2 3516 587173 89045 (by norm_num) rfl (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one 20 2 2004 587173 151343 (by norm_num) rfl (by norm_num) (by norm_num)

lemma prime_68849948737 : Nat.Prime 68849948737 := by
  refine lucas_primality 68849948737 (7 : ZMod 68849948737) ?_ ?_
  · exact zmod_pow_eq_one 37 7 68849948736 68849948737 (by norm_num) rfl
  · intro r hr hd
    have hfac : 68849948737 - 1 = 2 ^ 6 * 3 ^ 2 * 23 * 1063 * 4889 := by norm_num
    rw [hfac] at hd
    have hp2 : Nat.Prime 2 := by norm_num
    have hp3 : Nat.Prime 3 := by norm_num
    have hp23 : Nat.Prime 23 := by norm_num
    have hp1063 : Nat.Prime 1063 := by norm_num
    have hp4889 : Nat.Prime 4889 := by norm_num
    have hcases : r = 2 ∨ r = 3 ∨ r = 23 ∨ r = 1063 ∨ r = 4889 := by
      rcases hr.dvd_mul.mp hd with h1 | h4889
      · rcases hr.dvd_mul.mp h1 with h2 | h1063
        · rcases hr.dvd_mul.mp h2 with h3 | h23
          · rcases hr.dvd_mul.mp h3 with h2p | h3p
            · exact Or.inl (prime_dvd_pow_eq hr hp2 h2p)
            · exact Or.inr (Or.inl (prime_dvd_pow_eq hr hp3 h3p))
          · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp23).mp h23)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp1063).mp h1063))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hr hp4889).mp h4889))))
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one 37 7 34424974368 68849948737 68849948736 (by norm_num) rfl (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one 37 7 22949982912 68849948737 56498582996 (by norm_num) rfl (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one 37 7 2993476032 68849948737 66117357695 (by norm_num) rfl (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one 37 7 64769472 68849948737 33006011273 (by norm_num) rfl (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one 37 7 14082624 68849948737 42032231019 (by norm_num) rfl (by norm_num) (by norm_num)

set_option maxRecDepth 4096 in
lemma prime_q : Nat.Prime 341302711756649609682481 := by
  refine lucas_primality 341302711756649609682481 (11 : ZMod 341302711756649609682481) ?_ ?_
  · exact zmod_pow_eq_one 80 11 341302711756649609682480 341302711756649609682481 (by norm_num) rfl
  · intro r hr hd
    have hfac : 341302711756649609682481 - 1 =
        2 ^ 4 * 3 * 5 * 29 * 1213 * 587173 * 68849948737 := by norm_num
    rw [hfac] at hd
    have hp2 : Nat.Prime 2 := by norm_num
    have hp3 : Nat.Prime 3 := by norm_num
    have hp5 : Nat.Prime 5 := by norm_num
    have hp29 : Nat.Prime 29 := by norm_num
    have hp1213 : Nat.Prime 1213 := by norm_num
    have hcases : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 29 ∨ r = 1213 ∨ r = 587173 ∨ r = 68849948737 := by
      rcases hr.dvd_mul.mp hd with h1 | h688
      · rcases hr.dvd_mul.mp h1 with h2 | h587
        · rcases hr.dvd_mul.mp h2 with h3 | h1213
          · rcases hr.dvd_mul.mp h3 with h4 | h29
            · rcases hr.dvd_mul.mp h4 with h5 | h5p
              · rcases hr.dvd_mul.mp h5 with h2p | h3p
                · exact Or.inl (prime_dvd_pow_eq hr hp2 h2p)
                · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp3).mp h3p))
              · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp5).mp h5p)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp29).mp h29))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp1213).mp h1213)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr prime_587173).mp h587))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hr prime_68849948737).mp h688))))))
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one 80 11 170651355878324804841240 341302711756649609682481
        341302711756649609682480 (by norm_num) rfl (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one 80 11 113767570585549869894160 341302711756649609682481
        239226171677170282167869 (by norm_num) rfl (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one 80 11 68260542351329921936496 341302711756649609682481
        143841880718787912923482 (by norm_num) rfl (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one 80 11 11769059026091365851120 341302711756649609682481
        259209404667879402337814 (by norm_num) rfl (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one 80 11 281370743410263486960 341302711756649609682481
        249940283348460712097060 (by norm_num) rfl (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one 80 11 581264315213147760 341302711756649609682481
        133080600878164276484689 (by norm_num) rfl (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one 80 11 4957196309040 341302711756649609682481
        257246701273495984531856 (by norm_num) rfl (by norm_num) (by norm_num)

lemma dvd_two_pow_sub_one_of_zmod (q m : ℕ) (h : (2 : ZMod q) ^ m = 1) : q ∣ 2 ^ m - 1 := by
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  refine (ZMod.natCast_eq_zero_iff _ _).mp ?_
  rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, h, sub_self]

lemma q_dvd_mersenne : 341302711756649609682481 ∣ 2 ^ 206549846211 - 1 := by
  apply dvd_two_pow_sub_one_of_zmod
  have hord : (2 : ZMod 341302711756649609682481) ^ 68849948737 = 1 :=
    zmod_pow_eq_one 37 2 68849948737 341302711756649609682481 (by norm_num) rfl
  have hm : (206549846211 : ℕ) = 68849948737 * 3 := by norm_num
  rw [hm, pow_mul, hord, one_pow]

end OMA.Disproof_mo_511049

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511049.main) := by
  intro h
  have hm : 1 < (206549846211 : ℕ) := by norm_num
  have hq_val : 8 * 206549846211 ^ 2 - 8 * 206549846211 + 1 = 341302711756649609682481 := by
    norm_num
  have hspec := h 206549846211 hm
  rw [hq_val] at hspec
  exact hspec OMA.Disproof_mo_511049.prime_q OMA.Disproof_mo_511049.q_dvd_mersenne
