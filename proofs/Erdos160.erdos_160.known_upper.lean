import FormalConjectures.ErdosProblems.«160»
import Mathlib.NumberTheory.Bertrand

namespace OMA.E160

private def dig (p u k : ℕ) := u / (8 * p) ^ k % (8 * p)
private def blk (p u k : ℕ) (hp : 0 < p) : Fin 8 :=
  ⟨dig p u k / p, (Nat.div_lt_iff_lt_mul hp).mpr (Nat.mod_lt _ (by positivity))⟩
private def crd (p u k : ℕ) : ZMod p := dig p u k
private abbrev Pal (p : ℕ) := Fin 8 × Fin 8 × Fin 8 × ZMod p × ZMod p
private def col (p : ℕ) (hp : 0 < p) (u : ℕ) : Pal p :=
  (blk p u 0 hp, blk p u 1 hp, blk p u 2 hp, crd p u 1 - crd p u 0 ^ 2, crd p u 2 - crd p u 0 ^ 3)
private abbrev pk (b x y z : ℤ) := x + b * (y + b * z)

private lemma dig_pk (p u : ℕ) (hp : 0 < p) (hu : u < (8 * p) ^ 3) :
    (u : ℤ) = pk (8 * p) (dig p u 0) (dig p u 1) (dig p u 2) := by
  let b := 8 * p; have hb : 0 < b := by dsimp [b]; positivity
  have h2 : u / b / b < b := by
    rw [Nat.div_lt_iff_lt_mul hb, Nat.div_lt_iff_lt_mul hb]; simpa [b, pow_succ] using hu
  have h : u = u % b + b * (u / b % b + b * (u / b / b)) := by
    rw [Nat.mod_add_div (u / b) b, Nat.mod_add_div u b]
  change (u : ℤ) = pk (b : ℕ) (u / b ^ 0 % b : ℕ) (u / b ^ 1 % b : ℕ) (u / b ^ 2 % b : ℕ)
  rw [pow_two, ← Nat.div_div_eq_div_mul, Nat.mod_eq_of_lt h2]; simp only [pow_zero, Nat.div_one, pow_one, pk]; exact_mod_cast h

private lemma crd0 {p u : ℕ} (hp : 0 < p) (hu : u < (8 * p) ^ 3) : crd p u 0 = u := by
  simpa [crd] using (congrArg (fun x : ℤ => (x : ZMod p)) (dig_pk p u hp hu)).symm

private lemma col_diff {p u v : ℕ} [NeZero p] (hp : 0 < p) (hu : u < (8 * p) ^ 3) (hv : v < (8 * p) ^ 3)
    (h : col p hp u = col p hp v) :
    (u : ℤ) - v = pk (8 * p) (((crd p u 0).val : ℤ) - (crd p v 0).val)
      (((crd p u 1).val : ℤ) - (crd p v 1).val) (((crd p u 2).val : ℤ) - (crd p v 2).val) := by
  have dd (k) (hb : blk p u k hp = blk p v k hp) : (dig p u k : ℤ) - dig p v k = ((crd p u k).val : ℤ) - (crd p v k).val := by
    have hb' : dig p u k / p = dig p v k / p := congrArg Fin.val hb
    have ha := Nat.mod_add_div (dig p u k) p; have hc := Nat.mod_add_div (dig p v k) p
    rw [hb'] at ha; simp [crd, ZMod.val_natCast]; omega
  obtain ⟨h0, h1, h2, _, _⟩ := (show _ ∧ _ ∧ _ ∧ _ ∧ _ from by simpa [col, Prod.mk.injEq] using h)
  rw [← dd 0 h0, ← dd 1 h1, ← dd 2 h2, dig_pk p u hp hu, dig_pk p v hp hv]; ring

private lemma col_crds {p u v : ℕ} (hp : 0 < p) (h : col p hp u = col p hp v) :
    crd p v 1 - crd p u 1 = crd p v 0 ^ 2 - crd p u 0 ^ 2 ∧
    crd p v 2 - crd p u 2 = crd p v 0 ^ 3 - crd p u 0 ^ 3 := by
  have h1 : crd p u 1 - crd p u 0 ^ 2 = crd p v 1 - crd p v 0 ^ 2 := congrArg (fun a : Pal p => a.2.2.2.1) h
  have h2 : crd p u 2 - crd p u 0 ^ 3 = crd p v 2 - crd p v 0 ^ 3 := congrArg (fun a : Pal p => a.2.2.2.2) h
  exact ⟨by linear_combination -h1, by linear_combination -h2⟩

private lemma secants {p : ℕ} [NeZero p] (hp : 0 < p) {u v w x s t : ℕ}
    (hu : u < (8 * p) ^ 3) (hv : v < (8 * p) ^ 3) (hw : w < (8 * p) ^ 3) (hx : x < (8 * p) ^ 3)
    (hs : s ≤ 3) (ht : t ≤ 3) (e1 : col p hp v = col p hp u) (e2 : col p hp x = col p hp w)
    (rel : (t : ℤ) * (v - u) = (s : ℤ) * (x - w)) :
    (t : ZMod p) * (crd p v 1 - crd p u 1) = (s : ZMod p) * (crd p x 1 - crd p w 1) ∧
    (t : ZMod p) * (crd p v 2 - crd p u 2) = (s : ZMod p) * (crd p x 2 - crd p w 2) := by
  let V (n k : ℕ) : ℤ := (crd p n k).val
  let D (k : ℕ) := (t : ℤ) * (V v k - V u k) - (s : ℤ) * (V x k - V w k)
  have bnd (k : ℕ) : -(8 * (p : ℤ)) < D k ∧ D k < 8 * p := by
    have sm (n) : 0 ≤ V n k ∧ V n k < p := ⟨Int.natCast_nonneg _, by dsimp [V]; exact_mod_cast (crd p n k).val_lt⟩
    have := sm u; have := sm v; have := sm w; have := sm x; dsimp only [D]
    interval_cases s <;> interval_cases t <;> omega
  rw [col_diff hp hv hu e1, col_diff hp hx hw e2] at rel
  have eqn : pk (8 * p) (D 0) (D 1) (D 2) = 0 := by dsimp [D, V]; linear_combination rel
  have lz {a b : ℤ} (ha : -(8 * (p : ℤ)) < a ∧ a < 8 * p) (h : a + (8 * p : ℤ) * b = 0) : a = 0 :=
    Int.eq_zero_of_abs_lt_dvd ⟨-b, by linarith⟩ (abs_lt.mpr ha)
  have e0 : D 0 = 0 := lz (bnd 0) eqn
  have h' : D 1 + (8 * p : ℤ) * D 2 = 0 := by simpa [e0, (show (0 : ℤ) < 8 * p by positivity).ne', mul_eq_zero] using eqn
  have e1' : D 1 = 0 := lz (bnd 1) h'
  have e2' : D 2 = 0 := by simpa [e1', (show (0 : ℤ) < 8 * p by positivity).ne', mul_eq_zero] using h'
  exact ⟨by simpa [D, V, sub_eq_zero] using congrArg (fun z : ℤ => (z : ZMod p)) e1',
         by simpa [D, V, sub_eq_zero] using congrArg (fun z : ℤ => (z : ZMod p)) e2'⟩

private lemma uniq_pair {p a d : ℕ} [Fact p.Prime] (hp : 3 < p) (hd : 0 < d) (hm : a + 3 * d < (8 * p) ^ 3)
    {i j k l : ℕ} (hij : i < j) (hjl : j ≤ 3) (hkl : k < l) (hl : l ≤ 3)
    (e1 : col p (by omega) (a + j * d) = col p (by omega) (a + i * d))
    (e2 : col p (by omega) (a + l * d) = col p (by omega) (a + k * d)) : i = k ∧ j = l := by
  let f (m : ℕ) : ZMod p := a + (m : ZMod p) * d
  have b (m : ℕ) (hm' : m ≤ 3) : a + m * d < (8 * p) ^ 3 :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right d hm') _) hm
  have hD : (d : ZMod p) ≠ 0 := fun h => by
    have h0 : crd p (a + j * d) 0 = crd p (a + i * d) 0 := by
      rw [crd0 (by omega) (b j hjl), crd0 (by omega) (b i (by omega))]; push_cast; simp [h]
    obtain ⟨h1, h2⟩ := col_crds (by omega) e1; rw [h0, sub_self, sub_eq_zero] at h1 h2
    have hh := col_diff (by omega) (b j hjl) (b i (by omega)) e1
    rw [h0, h1, h2] at hh; simp at hh
    exact (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hij hd) a).ne' (by omega)
  have inj {v w : ℕ} (hv : v ≤ 3) (hw : w ≤ 3) (e : f v = f w) : v = w :=
    ((ZMod.natCast_eq_natCast_iff ..).mp (mul_right_cancel₀ hD (add_left_cancel e : (v : ZMod p) * d = w * d))).eq_of_lt_of_lt
      (by omega) (by omega)
  have h1 := col_crds (by omega) e1.symm; have h2 := col_crds (by omega) e2.symm
  have hsec := secants (s := j - i) (t := l - k) (by omega) (b i (by omega)) (b j hjl) (b k (by omega)) (b l hl)
    (by omega) (by omega) e1 e2 (by zify [hij.le, hkl.le]; ring)
  rw [h1.1, h2.1, h1.2, h2.2] at hsec
  simp only [crd0 (by omega) (b i (by omega)), crd0 (by omega) (b j hjl),
    crd0 (by omega) (b k (by omega)), crd0 (by omega) (b l hl), Nat.cast_add, Nat.cast_mul] at hsec
  have hne : ((l - k : ℕ) : ZMod p) ≠ 0 := fun he =>
    Nat.not_dvd_of_pos_of_lt (by omega : 0 < l - k) (by omega : l - k < p) ((ZMod.natCast_eq_zero_iff (l - k) p).mp he)
  have hji : f j ≠ f i := fun h => hij.ne' (inj hjl (by omega) h)
  have one : ((l - k : ℕ) : ZMod p) * (f j - f i) = ((j - i : ℕ) : ZMod p) * (f l - f k) := by
    simp only [f, Nat.cast_sub hkl.le, Nat.cast_sub hij.le]; ring
  have hnz := mul_ne_zero hne (sub_ne_zero.mpr hji)
  have sum : f i + f j = f k + f l := mul_left_cancel₀ hnz (by linear_combination hsec.1 - (f l + f k) * one)
  have quad : f i ^ 2 + f i * f j + f j ^ 2 = f k ^ 2 + f k * f l + f l ^ 2 :=
    mul_left_cancel₀ hnz (by linear_combination hsec.2 - (f l ^ 2 + f l * f k + f k ^ 2) * one)
  have prod : f i * f j = f k * f l := by linear_combination (f i + f j + f k + f l) * sum - quad
  rcases mul_eq_zero.mp (show (f i - f k) * (f i - f l) = 0 by linear_combination f i * sum - prod) with h | h
  · exact ⟨inj (by omega) (by omega) (sub_eq_zero.mp h), inj hjl hl (by linear_combination sum - h)⟩
  · have := inj (by omega) hl (sub_eq_zero.mp h)
    have := inj hjl (by omega) (show f j = f k by linear_combination sum - h)
    omega

private lemma fin_bnd {p n : ℕ} [Fact p.Prime] (hp : 3 < p) (hn : n < (8 * p) ^ 3) :
    Erdos160.erdos_160.h n ≤ 512 * p ^ 2 := by
  classical
  let e := Fintype.equivFin (Pal p); let c (u : ℕ) := e (col p (by omega) u)
  rw [← show Fintype.card (Pal p) = 512 * p ^ 2 by simp [Pal]; ring]
  refine Nat.sInf_le ⟨fun u => c u.val, fun A ⟨hsub, a, d, hcardA, hA⟩ => ?_⟩
  have mem (j : ℕ) (hj : j ≤ 3) : a + j * d ∈ A := hA ▸ ⟨j, by exact_mod_cast (show j < 4 by omega), by simp⟩
  have hd : 0 < d := by_contra fun hd0 => by
    have hz : d = 0 := by omega
    have : A = {a} := Set.eq_singleton_iff_unique_mem.mpr ⟨by simpa using mem 0 (by decide),
      fun b hb => let ⟨i, _, hi⟩ := hA ▸ hb; by simp [hz, ← hi]⟩
    rw [this] at hcardA; norm_num at hcardA
  have hm : a + 3 * d < (8 * p) ^ 3 := lt_of_le_of_lt (Finset.mem_Icc.mp (hsub (mem 3 (by decide)))).2 hn
  have oth (i j k l : ℕ) (h : c (a + i * d) = c (a + j * d)) (hij : i < j) (hj : j ≤ 3) (hkl : k < l) (hl : l ≤ 3)
      (hne : ¬ (i = k ∧ j = l)) : c (a + k * d) ≠ c (a + l * d) := fun H =>
    hne (uniq_pair hp hd hm hij hj hkl hl (e.injective h.symm) (e.injective H.symm))
  have ⟨i, j, k, hij, hik, hjk⟩ : ∃ i j k : Fin 4, c (a + i.val * d) ≠ c (a + j.val * d) ∧
      c (a + i.val * d) ≠ c (a + k.val * d) ∧ c (a + j.val * d) ≠ c (a + k.val * d) := by
    by_cases h1 : c (a + 0 * d) = c (a + 1 * d)
    · refine ⟨0, 2, 3, ?_, ?_, ?_⟩ <;> apply oth 0 1 _ _ h1 <;> decide
    by_cases h2 : c (a + 0 * d) = c (a + 2 * d)
    · refine ⟨0, 1, 3, ?_, ?_, ?_⟩ <;> apply oth 0 2 _ _ h2 <;> decide
    by_cases h3 : c (a + 1 * d) = c (a + 2 * d)
    · refine ⟨0, 1, 3, ?_, ?_, ?_⟩ <;> apply oth 1 2 _ _ h3 <;> decide
    exact ⟨0, 1, 2, h1, h2, h3⟩
  let T := (fun u : Finset.Icc 1 n => c u.val) '' {u | u.val ∈ A}
  have hin (m : Fin 4) : c (a + m.val * d) ∈ T := ⟨⟨_, hsub (mem m.val (by omega))⟩, mem m.val (by omega), rfl⟩
  have sz : ({c (a + i.val * d), c (a + j.val * d), c (a + k.val * d)} : Set _).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨_, _, _, hij, hik, hjk, rfl⟩
  exact sz ▸ Set.ncard_le_ncard (Set.insert_subset (hin i) (Set.insert_subset (hin j) (Set.singleton_subset_iff.mpr (hin k))))

end OMA.E160

open Filter OMA.E160 in
theorem OMA.solution : type_of% @Erdos160.erdos_160.known_upper := by
  refine Asymptotics.IsBigO.of_bound 8192 ?_
  filter_upwards [eventually_ge_atTop 64] with n hn
  let x := (n : ℝ) ^ ((1 : ℝ) / 3)
  have hx : 1 ≤ x := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
  have hx3 : x ^ 3 = n := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hx2 : x ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have h4 : 3 < ⌈x⌉₊ := by
    by_contra! bad
    have := pow_le_pow_left₀ (by linarith) (Nat.le_ceil x |>.trans (by exact_mod_cast bad : (⌈x⌉₊ : ℝ) ≤ 3)) 3
    rw [hx3] at this
    have : (64 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨p, hp, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈x⌉₊ (by omega)
  let : Fact p.Prime := ⟨hp⟩
  have hxp : x < p := (Nat.le_ceil x).trans_lt (by exact_mod_cast hl)
  have hnp : n < (8 * p) ^ 3 := by
    have H := pow_lt_pow_left₀ (show x < 8 * (p : ℝ) by linarith) (by linarith) (by decide : 3 ≠ 0)
    rw [hx3] at H; exact_mod_cast H
  have hpb : (p : ℝ) ≤ 4 * x := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ x)
    have : (p : ℝ) ≤ 2 * ⌈x⌉₊ := by exact_mod_cast hu
    linarith
  have hr : (Erdos160.erdos_160.h n : ℝ) ≤ 512 * (p : ℝ) ^ 2 := by exact_mod_cast fin_bnd (p := p) (n := n) (by omega) hnp
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← hx2]
  nlinarith [mul_nonneg (by linarith : 0 ≤ 4 * x - p) (by positivity : (0 : ℝ) ≤ 4 * x + p)]
