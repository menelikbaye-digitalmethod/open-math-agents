import OMAReductions.R_oeis_a089763_R1

/-! Every witness is chosen so that a large power of two divides `p - 1`; then one power of `3` proves it prime. -/

open Nat

theorem proth {p k M : ℕ} (a : 2 ^ (k + 1) * M + 1 = p) (b : M % 2 = 1) (h : 2 * p < 8 ^ (k + 1))
    (j : M < 2 ^ (k + 1) ∨ M / 2 ^ (k + 1) % 2 = 1) (e : (3 : ZMod p) ^ (2 ^ k * M) = -1) : p.Prime := by
  by_contra y
  have F2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  rw [show 8 ^ (k + 1) = (2 ^ (k + 1)) ^ 3 by rw [← pow_mul, mul_comm, pow_mul]; rfl] at h
  have K : 0 < 2 ^ k := by positivity
  have P : 1 < p := by nlinarith [show 0 < M by omega]
  have Q := minFac_prime P.ne'
  obtain ⟨r, R⟩ := minFac_dvd p
  generalize z : p.minFac = q at *
  have := Fact.mk Q
  have q2 : 2 < q := by
    refine Q.two_le.lt_of_ne fun x => ?_
    have : 2 ^ (k + 1) * M = 2 * (2 ^ k * M) := by ring
    subst x; omega
  have := Fact.mk q2
  have E : ((3 : ZMod q) ^ M) ^ 2 ^ k = -1 := by
    have := congrArg (ZMod.castHom (z ▸ minFac_dvd p) (ZMod q)) e
    rwa [map_pow, map_neg, map_one, map_ofNat, mul_comm, pow_mul] at this
  have O : orderOf ((3 : ZMod q) ^ M) = 2 ^ (k + 1) :=
    orderOf_eq_prime_pow (by rw [E]; exact ZMod.neg_one_ne_one) (by rw [pow_succ, pow_mul, E]; norm_num)
  obtain ⟨c, C⟩ : 2 ^ (k + 1) ∣ q - 1 := O ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one fun x => by
    rw [x, zero_pow K.ne'] at E; exact zero_ne_one (by linear_combination -E))
  generalize 2 ^ (k + 1) = F at *
  have q1 : q = F * c + 1 := by omega
  have r1 : 1 < r := by
    rcases r with _ | _ | r
    · omega
    · exact absurd (by rw [R, zero_add, mul_one]; exact Q) y
    · omega
  have F0 : 0 < F := by omega
  have w : F * (c * r) + r = F * M + 1 := by rw [a, R, q1]; ring
  have m : c * r ≤ M := by nlinarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le m
  have r2 : r = F * d + 1 := by nlinarith
  have c0 : 0 < c := Nat.pos_of_ne_zero fun x => by subst x; omega
  have d0 : 0 < d := Nat.pos_of_ne_zero fun x => by subst x; omega
  have g : c * r + d = F * (c * d) + (c + d) := by rw [r2]; ring
  have l : 2 * (c * d) < F := by
    by_contra x
    have : F ^ 2 * (c * d) ≤ p := by rw [R, q1, r2]; nlinarith
    nlinarith [sq_nonneg F, Nat.mul_le_mul_left (F ^ 2) (not_lt.1 x)]
  have n : c + d < F := by nlinarith
  rw [g] at b j
  rcases j with j | j
  · nlinarith [Nat.mul_pos c0 d0]
  · rw [Nat.mul_add_div F0, Nat.div_eq_of_lt n, add_zero, Nat.mul_mod] at j
    rw [F2, show 2 * 2 ^ k * (c * d) = 2 * (2 ^ k * (c * d)) by ring] at b
    rcases Nat.mod_two_eq_zero_or_one c with x | x <;> rcases Nat.mod_two_eq_zero_or_one d with y | y <;>
      simp [x, y] at j
    omega

def w (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, e => w p f (e / 64) ^ 64 * 3 ^ (e % 64) % p

theorem t (p f e : ℕ) (h : e < 64 ^ f) : (w p f e : ZMod p) = 3 ^ e := by
  induction f generalizing e with
  | zero => simp_all [w]
  | succ f i =>
    simp only [w, ZMod.natCast_mod, cast_mul, cast_pow, i (e / 64) (by omega), cast_ofNat]
    rw [← pow_mul, ← pow_add, div_add_mod']

def L := [
  17, 127, 1229, 13313, 133121, 1376513, 17297921, 173621249, 1256765441, 17503830017, 157436796929,
  1756512649217, 0xc17a2cb0001, 0x7d3351bc0001, 0x577118efc0001, 0x2b665e10e80001, 0x2765bd832d00001,
  0x1314350d7ae00001, 0xaac44144d8000001, 0x736d56b9b77000001, 0x5f1959f2138f000001, 0x2de471c16cacc000001,
  0x19ed4fccd41e30000001, 0x14e83dfe3f7e9d0000001, 0xd0a8dfbe6af0e40000001, 0x654533f983cc2940000001,
  0x59e452de38b864900000001, 0x2af70c9a2e1abc8400000001, 0x1bc3103d4e654135e00000001,
  0x166c7b21f42a0764a800000001, 0x9b1830df1ddcbcb87000000001, 0x64d8fe6c5a9dfe90fa000000001,
  0x4392b63599f5275380c000000001, 0x300464b55d539db35258000000001, 0x217024e0f337414d74cf0000000001,
  0xf5805616859086ba7f200000000001, 0x93f60b394fef51857e0f40000000001, 0x678fbbcbd5dedf3f0275400000000001,
  0x536c52a0627d16329f417b00000000001, 0x2ccea0c1ed9886609e7515400000000001,
  0x1930c6c4dcf0796c4262efe000000000001, 0xe6d61b6f9b39f68c3938dff000000000001,
  0xc9102a23a63007a7ecaa66bc000000000001, 0x70fb8af96429c444963b9ec9c000000000001,
  0x3c1323b97ecb20176405d2ccb0000000000001, 0x22bb86e629c2fc902d066503e20000000000001,
  0x1e62b23377911412174c671dcbc0000000000001, 0x12f4befc665d557fdf50f0420ff00000000000001,
  0x9171c5e57436b6a9bfa108e84cf00000000000001, 0x77db7d95a83e5d1607f2be1f018e00000000000001,
  0x365e73ed9660e743f5d6475e77ca400000000000001, 0x21f3166603e7f7d329eabe6fa9342000000000000001,
  0x1a3b8cc9b84f5f0e57258457eecaac000000000000001, 0xdfbce00aa13e33e9627cdec48b8c90000000000000001,
  0xa413a20835d2c4cbee48df85e3fbe78000000000000001, 0x5037f3969679aa3f40673056921aba98000000000000001,
  0x340c48032ecc189b42efde7054c3e4810000000000000001, 0x22ef7d61cbb23fbfead916d5b7dc1a4d40000000000000001,
  0x1c5864d4d1d57e3b1a79cf27906925e7b40000000000000001, 0xd544ea82600067b7341a1df8b38c49d3b00000000000000001,
  0x9830ba6c3e89878fd772bcc5f1d7989c9c00000000000000001,
  0x5eb25dbe238e1dc8b5840eb5665dd731c8c00000000000000001,
  0x433b4dcdfd12803a6f3e8d284f5dc968466800000000000000001,
  0x1da9ea61f61fac8457d898ec48b07c6b5224000000000000000001,
  0x1793870ba390e0372fe4e4fc27fb15973dfaa000000000000000001,
  0xc92fd444bdc20db3414b10228bf018dec4044000000000000000001,
  0x797ef9a413fb36dfc77acc82d59930952794f8000000000000000001,
  0x487f21f26dc15dfe7dd566ba22d922ec8650010000000000000000001,
  0x2d7c3eda6e1c6347bfdf9951761f709f18c04500000000000000000001,
  0x24157bbc6d333f517c8d7555d93f143d967329880000000000000000001,
  0x164b9b8b96dfea1736d7b582e63955b4ec31314900000000000000000001,
  0xb674a3890a0d8cd01c40179fb38563efe3d04cc000000000000000000001,
  0x7876dc13825578c53cbd182079a7881cc6bc3b1a800000000000000000001,
  0x61b57bcc4921f1b2155c77adf3be9c611fe84049e000000000000000000001,
  0x2efd73df7f5f5ad32ca837b4ab402f83d9bda4593d000000000000000000001,
  0x22d93f314b54086199fd2f53736ba1de9577de2af9e000000000000000000001,
  0x151fbc1e7bdaffb8c66f0ba152afb0fe55dd1227e94c000000000000000000001,
  0xbb20aee1837c4d03e7d0c225a1755271bc33bd02ad20000000000000000000001,
  0x74f582af16615e9438eeb5fe3ff83c429788a0cac39c0000000000000000000001,
  0x49fc544bb879ad8070dae4abbf4369880fc1916e122980000000000000000000001,
  0x2dd1c62b1160e17b1387df595dfc7d2d332d68d70424600000000000000000000001,
  0x20262be9d7b2cbb95cb71e37e876b9d40f89300194ef7700000000000000000000001,
  0x14b15e6075d822129cd1f6fece9d297d7272c2fdac4d06400000000000000000000001,
  0xa32b296bd895c01ee5ca0bc972df5fb5292cf33842ae01800000000000000000000001,
  0x655cb72ddaa4bea92297f7ff7ed5a4d9b87d4ed518f921a800000000000000000000001,
  0x3fc179fa37d4a99c4898fc6b7f041fa06f3d44c33d7f3e15000000000000000000000001,
  0x2928f2555e0ba2e1f0f83deddb9ea87610cfe190cc8b14b64000000000000000000000001,
  0x18b444c3df25c236bb29cbd88dda70ecd02720eb214f21d000000000000000000000000001,
  0xf6956a6365e0a2fda48863237e306444c84b0ebfc52f4d0ab0000000000000000000000001,
  0xa7518a2ef773353c23daa6e74adba1a8480df36428dca3b89c0000000000000000000000001,
  0x897fcb8e957dc0b7d9d17930d2108d3f7fd623b33ac283c55340000000000000000000000001,
  0x3c341b952f2ca150fed6a81be6e68b14c2c0e7de81d27ec31a600000000000000000000000001,
  0x257a6f05b13b79b23af7e257f7778cf50932c1b968891a02d82000000000000000000000000001,
  0x1979f09c84cf1f54a0242cb5f4ef5b9a579bc34bc27ee07ffeee000000000000000000000000001,
  0x107f0898335332dc630fadfa8ff8e22e21a3e9974b4ff8d24cd01400000000000000000000000001,
  0xd08411dde2fe15ff5d131a8b2d626ef814d19174ea7933a1f7cad000000000000000000000000001,
  0x8370b60f01b6507fd4ca8134f6e92cc7507665ee2d3a7d4d1d5d70000000000000000000000000001,
  0x48f934d50222ba3965b4d86011d83e5b0c6b4fbb451ca096d1cf54c000000000000000000000000001,
  0x333683c7cb88ac6d067854fc23c6ebc01c36aaa16d31c58f3b472f78000000000000000000000000001]

def P := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

theorem u : ∀ x < 101, x.Prime ↔ P.contains x = true := by decide +kernel

theorem all : ∀ i < 99, ∀ p ∈ L[i]?, p = 127 ∨ p = 1229 ∨ ∃ k < 200, 2 ^ (k + 1) * (p / 2 ^ (k + 1)) + 1 = p ∧
    p / 2 ^ (k + 1) % 2 = 1 ∧ 2 * p < 8 ^ (k + 1) ∧
    (p / 2 ^ (k + 1) < 2 ^ (k + 1) ∨ p / 2 ^ (k + 1) / 2 ^ (k + 1) % 2 = 1) ∧
    w p 60 (p / 2) = p - 1 ∧ p / 2 < 64 ^ 60 := by
  decide +kernel

abbrev V (i : ℕ) := ∀ p ∈ L[i]?, 10 ^ (i + 1) ≤ p ∧ p < 10 ^ (i + 2) ∧ p / 10 ^ (i + 1) % 10 = 1 ∧
    ∀ m < i + 3, 2 ≤ m → P.contains (p / 10 ^ (i + 2 - m) % 10) = P.contains m

theorem v : ∀ i < 70, V i := by decide +kernel

theorem x : ∀ i < 29, V (i + 70) := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a089763_R1.H1 := by
  intro n a b
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' a
  have : i < L.length := by change i < 99; omega
  have p := all i (by omega) _ (List.getElem?_eq_getElem this)
  have y : V i := by
    rcases lt_or_ge i 70 with h | h
    · exact v i h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      exact x j (by omega)
  obtain ⟨g, h, l, m⟩ := y _ (List.getElem?_eq_getElem this)
  have D x : (digits 10 L[i]).getD x 0 = L[i] / 10 ^ x % 10 := getD_digits _ _ (by decide)
  refine ⟨L[i], ?_, ?_, (D _).trans l, fun x y z => ?_⟩
  rotate_left
  · exact le_antisymm ((digits_length_le_iff (by decide) _).2 h) ((lt_digits_length_iff (by decide) _).2 g)
  · rw [D, u _ (by omega), u _ (by omega), m x (by omega) y]
  clear D g h l m
  generalize L[i] = p at p ⊢
  rcases p with rfl | rfl | ⟨k, -, c, d, e, f, g, h⟩
  · norm_num
  · norm_num
  refine proth c d e f ?_
  have T := t p 60 _ h
  rw [g, Nat.cast_sub (by omega), ZMod.natCast_self] at T
  rw [show 2 ^ k * (p / 2 ^ (k + 1)) = p / 2 by
    have : 2 ^ (k + 1) * (p / 2 ^ (k + 1)) = 2 * (2 ^ k * (p / 2 ^ (k + 1))) := by ring
    omega, ← T]
  simp
