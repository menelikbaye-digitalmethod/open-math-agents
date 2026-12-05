import OMAStatements.S_oeis_a349787
import Mathlib

namespace OMA.DisproofA349787

private def hasOddPowAux (p m : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if p ≤ 1 ∨ m = 0 then false
    else if m % p ≠ 0 then false
    else if (m / p) % p ≠ 0 then true
    else hasOddPowAux p (m / p / p) fuel

private lemma prime_dvd_sq_add_sq {p x y : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 3)
    (hdvd : p ∣ x ^ 2 + y ^ 2) : p ∣ x ∧ p ∣ y := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 : ((x : ZMod p) ^ 2 + (y : ZMod p) ^ 2) = 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact hdvd
  have hy0 : (y : ZMod p) = 0 := by
    by_contra hy
    have hsq : ((x : ZMod p) * (y : ZMod p)⁻¹) ^ 2 = -1 := by
      rw [mul_pow, inv_pow]
      have hy2 : (y : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hy
      calc
        (x : ZMod p) ^ 2 * ((y : ZMod p) ^ 2)⁻¹
            = (-((y : ZMod p) ^ 2)) * ((y : ZMod p) ^ 2)⁻¹ := by
              rw [eq_neg_of_add_eq_zero_left h0]
        _ = -1 := by rw [neg_mul, mul_inv_cancel₀ hy2]
    rw [sq] at hsq
    have hne : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp ⟨_, hsq.symm⟩
    exact hne hp4
  have hx0 : (x : ZMod p) = 0 := by
    rw [hy0, zero_pow two_ne_zero, add_zero] at h0
    exact sq_eq_zero_iff.mp (by simpa [sq] using h0)
  exact ⟨(ZMod.natCast_eq_zero_iff x p).mp hx0,
         (ZMod.natCast_eq_zero_iff y p).mp hy0⟩

private lemma odd_vp_not_sum_two_sq {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 3) :
    ∀ fuel m x y : ℕ, hasOddPowAux p m fuel = true → x ^ 2 + y ^ 2 ≠ m
  | 0, _, _, _, hodd, _ => by simp [hasOddPowAux] at hodd
  | fuel + 1, m, x, y, hodd, heq => by
    unfold hasOddPowAux at hodd
    split_ifs at hodd with h1 h2 h3
    · have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero (by simpa using h2)
      rw [← heq] at hdvd
      obtain ⟨hx, hy⟩ := prime_dvd_sq_add_sq hp hp4 hdvd
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      have hsq : p ^ 2 * (x' ^ 2 + y' ^ 2) = m := by
        calc
          p ^ 2 * (x' ^ 2 + y' ^ 2) = (p * x') ^ 2 + (p * y') ^ 2 := by ring
          _ = m := heq
      have hdiv : m / p = p * (x' ^ 2 + y' ^ 2) := by
        rw [← hsq, pow_two, mul_assoc]
        exact Nat.mul_div_right _ hp.pos
      rw [hdiv, Nat.mul_mod_right] at h3
      exact h3 rfl
    · have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero (by simpa using h2)
      rw [← heq] at hdvd
      obtain ⟨hx, hy⟩ := prime_dvd_sq_add_sq hp hp4 hdvd
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      have hsq : p ^ 2 * (x' ^ 2 + y' ^ 2) = m := by
        calc
          p ^ 2 * (x' ^ 2 + y' ^ 2) = (p * x') ^ 2 + (p * y') ^ 2 := by ring
          _ = m := heq
      have hdiv2 : m / p / p = x' ^ 2 + y' ^ 2 := by
        rw [← hsq, pow_two, mul_assoc, Nat.mul_div_right _ hp.pos, Nat.mul_div_right _ hp.pos]
      exact odd_vp_not_sum_two_sq hp hp4 fuel (m / p / p) x' y' hodd hdiv2.symm

private def primesK2 : List ℕ :=
  [3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 191, 199, 251, 331, 887, 983]

private lemma primesK2_spec :
    ∀ p ∈ primesK2, Nat.Prime p ∧ p % 4 = 3 := by
  intro p hp
  simp only [primesK2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by decide⟩

private def checkK2Pair (m : ℕ) : Bool :=
  m % 4 == 3 || m % 8 == 6 || primesK2.any (fun p => hasOddPowAux p m 20)

private lemma mod_4_8_not_sum_two_sq {m x y : ℕ} (h : m % 4 = 3 ∨ m % 8 = 6) :
    x ^ 2 + y ^ 2 ≠ m := by
  intro heq
  rcases h with h4 | h8
  · have hmod : ((x % 4) ^ 2 + (y % 4) ^ 2) % 4 = 3 := by
      have : (x ^ 2 + y ^ 2) % 4 = 3 := by rw [heq, h4]
      simpa [Nat.add_mod, Nat.pow_mod] using this
    have hx : x % 4 < 4 := Nat.mod_lt x (by decide)
    have hy : y % 4 < 4 := Nat.mod_lt y (by decide)
    interval_cases a : x % 4 <;> interval_cases b : y % 4 <;> simp_all
  · have hmod : ((x % 8) ^ 2 + (y % 8) ^ 2) % 8 = 6 := by
      have : (x ^ 2 + y ^ 2) % 8 = 6 := by rw [heq, h8]
      simpa [Nat.add_mod, Nat.pow_mod] using this
    have hx : x % 8 < 8 := Nat.mod_lt x (by decide)
    have hy : y % 8 < 8 := Nat.mod_lt y (by decide)
    interval_cases a : x % 8 <;> interval_cases b : y % 8 <;> simp_all

private lemma checkK2Pair_sound {m x y : ℕ} (h : checkK2Pair m = true) :
    x ^ 2 + y ^ 2 ≠ m := by
  unfold checkK2Pair at h
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
  rcases h with (h4 | h8) | ⟨p, hp_mem, hp_odd⟩
  · exact mod_4_8_not_sum_two_sq (Or.inl h4)
  · exact mod_4_8_not_sum_two_sq (Or.inr h8)
  · obtain ⟨hp, hp4⟩ := primesK2_spec p hp_mem
    exact odd_vp_not_sum_two_sq hp hp4 20 m x y hp_odd

private def forallPow2 (f : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => f lo
  | k + 1 => forallPow2 f lo k && forallPow2 f (lo + 2 ^ k) k

private lemma forallPow2_sound {f : ℕ → Bool} :
    ∀ k lo i : ℕ, forallPow2 f lo k = true → lo ≤ i → i < lo + 2 ^ k → f i = true
  | 0, lo, i, h, hlo, hhi => by
    have : i = lo := by omega
    subst this; exact h
  | k + 1, lo, i, h, hlo, hhi => by
    simp only [forallPow2, Bool.and_eq_true] at h
    by_cases hmid : i < lo + 2 ^ k
    · exact forallPow2_sound k lo i h.1 hlo hmid
    · have hge : lo + 2 ^ k ≤ i := by omega
      have hlt : i < (lo + 2 ^ k) + 2 ^ k := by
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        omega
      exact forallPow2_sound k (lo + 2 ^ k) i h.2 hge hlt

private def allPairsCheckK2 : Bool :=
  forallPow2 (fun a =>
    if a < 26 then
      forallPow2 (fun b =>
        if b ≤ a then
          let s := 2 ^ a + 2 ^ b
          if s ≤ 60104967 then checkK2Pair (60104967 - s) else true
        else true) 0 5
    else true) 0 5

private lemma allPairsCheckK2_true : allPairsCheckK2 = true := by
  decide

private def qrMasks : List (ℕ × ℕ) :=
  [(11, 571), (13, 5659), (17, 107287),
   (19, 199411), (23, 340831), (29, 332473075), (31, 303908791),
   (37, 96068509339), (41, 1870503675703), (43, 3678700564051),
   (47, 4626135339999), (53, 5310023542746835), (59, 156326468341437115),
   (61, 1662926210933060155), (67, 61808106872519771731), (71, 20052041432995567487)]

private lemma qrMasks_spec :
    ∀ pm ∈ qrMasks, 0 < pm.1 ∧ ∀ x : Fin pm.1, Nat.testBit pm.2 ((x.1 * x.1) % pm.1) = true := by
  decide

private lemma not_sq_of_mask {p mask v : ℕ}
    (hp : 0 < p) (hmask : ∀ x : Fin p, Nat.testBit mask ((x.1 * x.1) % p) = true)
    (hv : Nat.testBit mask (v % p) = false) : ∀ x : ℕ, x ^ 2 ≠ v := by
  intro x heq
  have hx : x % p < p := Nat.mod_lt x hp
  have h1 := hmask ⟨x % p, hx⟩
  have hmod : ((x % p) * (x % p)) % p = v % p := by
    rw [← Nat.mul_mod, ← sq, heq]
  rw [hmod, hv] at h1
  contradiction

private lemma not_sq_mod4 {v : ℕ} (hv : 2 ≤ v % 4) : ∀ x : ℕ, x ^ 2 ≠ v := by
  intro x heq
  have hmod : (x % 4) ^ 2 % 4 = v % 4 := by
    rw [← Nat.pow_mod, heq]
  have hx : x % 4 < 4 := Nat.mod_lt x (by decide)
  interval_cases a : x % 4 <;> omega

private lemma not_sq_mod3 {v : ℕ} (hv : v % 3 = 2) : ∀ x : ℕ, x ^ 2 ≠ v := by
  intro x heq
  have hmod : (x % 3) ^ 2 % 3 = 2 := by
    rw [← Nat.pow_mod, heq, hv]
  have hx : x % 3 < 3 := Nat.mod_lt x (by decide)
  interval_cases a : x % 3 <;> omega

private lemma not_sq_mod5 {v : ℕ} (hv : v % 5 = 2 ∨ v % 5 = 3) : ∀ x : ℕ, x ^ 2 ≠ v := by
  intro x heq
  have hmod : (x % 5) ^ 2 % 5 = v % 5 := by
    rw [← Nat.pow_mod, heq]
  have hx : x % 5 < 5 := Nat.mod_lt x (by decide)
  interval_cases a : x % 5 <;> omega

private lemma not_sq_mod7 {v : ℕ} (hv : v % 7 = 3 ∨ v % 7 = 5 ∨ v % 7 = 6) : ∀ x : ℕ, x ^ 2 ≠ v := by
  intro x heq
  have hmod : (x % 7) ^ 2 % 7 = v % 7 := by
    rw [← Nat.pow_mod, heq]
  have hx : x % 7 < 7 := Nat.mod_lt x (by decide)
  interval_cases a : x % 7 <;> omega

private def checkK3Val (v : ℕ) : Bool :=
  let r4 := v % 4
  if 2 ≤ r4 then true
  else if v % 3 == 2 then true
  else let r5 := v % 5
  if r5 == 2 || r5 == 3 then true
  else let r7 := v % 7
  if r7 == 3 || r7 == 5 || r7 == 6 then true
  else qrMasks.any fun pm => !(Nat.testBit pm.2 (v % pm.1))

private lemma checkK3Val_sound {v x : ℕ} (h : checkK3Val v = true) : x ^ 2 ≠ v := by
  unfold checkK3Val at h
  dsimp only at h
  by_cases h4 : 2 ≤ v % 4
  · exact not_sq_mod4 h4 x
  · rw [if_neg h4] at h
    by_cases h3 : (v % 3 == 2) = true
    · exact not_sq_mod3 (by simpa using h3) x
    · rw [if_neg h3] at h
      by_cases h5 : (v % 5 == 2 || v % 5 == 3) = true
      · exact not_sq_mod5 (by simpa using h5) x
      · rw [if_neg h5] at h
        by_cases h7 : (v % 7 == 3 || v % 7 == 5 || v % 7 == 6) = true
        · exact not_sq_mod7 (by simp only [Bool.or_eq_true, beq_iff_eq] at h7; tauto) x
        · rw [if_neg h7] at h
          simp only [List.any_eq_true, Bool.not_eq_true'] at h
          obtain ⟨⟨p, mask⟩, hmem, hv⟩ := h
          obtain ⟨hp, hmask⟩ := qrMasks_spec (p, mask) hmem
          exact not_sq_of_mask hp hmask hv x

private def checkK3ForY (m y : ℕ) : Bool :=
  if y < 392 then
    let y3 := y * y * y
    if y3 ≤ m then checkK3Val (m - y3) else true
  else true

private def checkK3ForA (a : ℕ) : Bool :=
  if a < 26 then
    forallPow2 (fun b =>
      if b ≤ a then
        let s := 2 ^ a + 2 ^ b
        if s ≤ 60104967 then
          let m := 60104967 - s
          forallPow2 (fun y => checkK3ForY m y) 0 9
        else true
      else true) 0 5
  else true

private lemma checkK3_chunk0 : forallPow2 checkK3ForA 0 3 = true := by decide
private lemma checkK3_chunk1 : forallPow2 checkK3ForA 8 2 = true := by decide
private lemma checkK3_chunk2 : forallPow2 checkK3ForA 12 2 = true := by decide
private lemma checkK3_chunk3 : forallPow2 checkK3ForA 16 2 = true := by decide
private lemma checkK3_chunk4 : forallPow2 checkK3ForA 20 2 = true := by decide
private lemma checkK3_chunk5 : forallPow2 checkK3ForA 24 1 = true := by decide

private lemma checkK3ForA_true (a : ℕ) (ha : a < 26) : checkK3ForA a = true := by
  by_cases h0 : a < 8
  · exact forallPow2_sound 3 0 a checkK3_chunk0 (Nat.zero_le a) h0
  · by_cases h1 : a < 12
    · exact forallPow2_sound 2 8 a checkK3_chunk1 (by omega) h1
    · by_cases h2 : a < 16
      · exact forallPow2_sound 2 12 a checkK3_chunk2 (by omega) h2
      · by_cases h3 : a < 20
        · exact forallPow2_sound 2 16 a checkK3_chunk3 (by omega) h3
        · by_cases h4 : a < 24
          · exact forallPow2_sound 2 20 a checkK3_chunk4 (by omega) h4
          · exact forallPow2_sound 1 24 a checkK3_chunk5 (by omega) (by omega)

end OMA.DisproofA349787

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a349787.main) := by
  intro h
  obtain ⟨x, y, a, b, k, _, hba, hk, heq⟩ := h 60104967 (by decide)
  have ha_le : 2 ^ a ≤ 60104967 :=
    le_trans (Nat.le_add_left (2 ^ a) (x ^ 2 + y ^ k))
      (le_trans (Nat.le_add_right _ (2 ^ b)) heq.symm.le)
  have ha : a < 26 := by
    by_contra ha26
    have ha_ge : 26 ≤ a := by omega
    have hpow : 2 ^ 26 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha_ge
    have h26 : 2 ^ 26 = 67108864 := by norm_num
    omega
  have hb32 : b < 0 + 2 ^ 5 := by omega
  have ha32 : a < 0 + 2 ^ 5 := by omega
  have hs : 2 ^ a + 2 ^ b ≤ 60104967 :=
    le_trans (by rw [add_assoc]; exact Nat.le_add_left (2 ^ a + 2 ^ b) (x ^ 2 + y ^ k)) heq.symm.le
  rcases hk with rfl | rfl
  · have h1 := OMA.DisproofA349787.forallPow2_sound 5 0 a OMA.DisproofA349787.allPairsCheckK2_true (Nat.zero_le a) ha32
    simp only [ha, ↓reduceIte] at h1
    have h2 := OMA.DisproofA349787.forallPow2_sound 5 0 b h1 (Nat.zero_le b) hb32
    simp only [hba, ↓reduceIte, hs] at h2
    exact @OMA.DisproofA349787.checkK2Pair_sound _ x y h2 (by omega)
  · have hy3 : y ^ 3 ≤ 60104967 :=
      le_trans (Nat.le_add_left (y ^ 3) (x ^ 2))
        (le_trans (Nat.le_add_right _ (2 ^ a)) (le_trans (Nat.le_add_right _ (2 ^ b)) heq.symm.le))
    have hy : y < 392 := by
      by_contra hy392
      have hy_ge : 392 ≤ y := by omega
      have hpow : 392 ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left hy_ge 3
      have h392 : 392 ^ 3 = 60236288 := by norm_num
      omega
    have hy512 : y < 0 + 2 ^ 9 := by omega
    have h1 := OMA.DisproofA349787.checkK3ForA_true a ha
    unfold OMA.DisproofA349787.checkK3ForA at h1
    simp only [ha, ↓reduceIte] at h1
    have h2 := OMA.DisproofA349787.forallPow2_sound 5 0 b h1 (Nat.zero_le b) hb32
    simp only [hba, ↓reduceIte, hs] at h2
    have h3 := OMA.DisproofA349787.forallPow2_sound 9 0 y h2 (Nat.zero_le y) hy512
    unfold OMA.DisproofA349787.checkK3ForY at h3
    have hy3m : y * y * y ≤ 60104967 - (2 ^ a + 2 ^ b) := by
      have : y * y * y = y ^ 3 := by ring
      omega
    simp only [hy, ↓reduceIte, hy3m] at h3
    exact @OMA.DisproofA349787.checkK3Val_sound _ x h3 (by
      have : y * y * y = y ^ 3 := by ring
      omega)
