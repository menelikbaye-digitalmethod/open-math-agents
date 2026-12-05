import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2

/-!
# The singleton 607 branch of Erdos 1052 (S = {z}, z | F_k, k >= 8) has no solutions

Proof outline.
* Euler product: by the exact six-prime residual identity, the product of (1 + 1/q) over the
  remaining simple odd primes Q (all = 1 mod 3) lies in [U/((1+2^-256)(1+Z^-2)), U) with
  U = 131719/131072.
* A smallest-child map q -> minFac of the odd, z-free part of q + 1 is injective
  (a repeated parent prime would be squared in n), so telescoping bounds the product over
  primes above a cut-off K by a closed expression in K and the open parent slots.
* A depth-first search over the possible next primes q = 2^b z^c (product of slots) - 1,
  checked in the kernel from a certificate, closes every branch: for z >= 4 * 10^11 uniformly,
  and for z = 167772161 exactly.
* Small z: layers k = 8..13, 15..19 by explicit Fermat factors; k = 14 by a kernel scan of all
  z = 1 mod 2^16, z = 2 mod 3 below 4 * 10^11; k >= 20 by a kernel scan leaving only
  z = 167772161 (a factor of F_23).

Credit: the Fermat-layer lemmas, the residual Euler-product identity and the case split are
by cole-dexter (note #251968), reused here; the search, chain bound and scans are new.
-/

namespace OMA.A5Erdos1052R2H2

open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2
  (component_divisor next_prime no_second_source no_second_five power_divides
   lift_power_of_two lucas_certificate)

def fq (x : ℕ) : ℚ := ((x : ℚ) + 1) / ((x : ℚ) - 1)
def hq (W : ℕ) : ℚ := (W : ℚ) / ((W : ℚ) - 2)
def h2q (V : ℕ) : ℚ := (V : ℚ) / ((V : ℚ) - 4)

lemma prod_one_le {s : Finset ℕ} {f : ℕ → ℚ} (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  Finset.prod_induction f (fun x => 1 ≤ x) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb)
    le_rfl h

lemma prod_mono_set {s t : Finset ℕ} (f : ℕ → ℚ) (hst : s ⊆ t) (h1 : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have hA : 1 ≤ ∏ i ∈ t \ s, f i := prod_one_le (fun i hi => h1 i (Finset.mem_sdiff.mp hi).1)
  have hB : 0 ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg (fun i hi => le_trans zero_le_one (h1 i (hst hi)))
  exact le_mul_of_one_le_left hB hA

lemma list_prod_ge_finset (l : List ℕ) (g : ℕ → ℚ) (h1 : ∀ i, 1 ≤ g i) :
    ∏ i ∈ l.toFinset, g i ≤ (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.toFinset_cons, List.map_cons, List.prod_cons]
    by_cases ha : a ∈ t.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      have h0 : 0 ≤ (t.map g).prod := by
        apply List.prod_nonneg
        intro x hx
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        exact le_trans zero_le_one (h1 y)
      calc ∏ i ∈ t.toFinset, g i ≤ (t.map g).prod := ih
        _ ≤ g a * (t.map g).prod := le_mul_of_one_le_left h0 (h1 a)
    · rw [Finset.prod_insert ha]
      exact mul_le_mul_of_nonneg_left ih (le_trans zero_le_one (h1 a))

lemma fq_one_le {x : ℕ} (hx : 2 ≤ x) : 1 ≤ fq x := by
  unfold fq
  have h : (2 : ℚ) ≤ x := by exact_mod_cast hx
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma fq_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : fq b ≤ fq a := by
  unfold fq
  have h : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have h' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma one_add_le_fq {x : ℕ} (hx : 2 ≤ x) : 1 + 1 / (x : ℚ) ≤ fq x := by
  unfold fq
  have h : (2 : ℚ) ≤ x := by exact_mod_cast hx
  rw [one_add_div (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma tele_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * fq p ≤ fq c := by
  unfold fq
  have h : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have h' : (2 : ℚ) * c ≤ p + 1 := by exact_mod_cast hp
  rw [one_add_div (by linarith), div_mul_div_comm,
    div_le_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith

lemma one_le_hq {W : ℕ} (hW : 3 ≤ W) : 1 ≤ hq W := by
  unfold hq
  have h : (3 : ℚ) ≤ W := by exact_mod_cast hW
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma one_le_h2q {W : ℕ} (hW : 5 ≤ W) : 1 ≤ h2q W := by
  unfold h2q
  have h : (5 : ℚ) ≤ W := by exact_mod_cast hW
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma h2q_anti {a b : ℕ} (ha : 5 ≤ a) (hab : a ≤ b) : h2q b ≤ h2q a := by
  unfold h2q
  have h : (5 : ℚ) ≤ a := by exact_mod_cast ha
  have h' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma hq_anti {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) : hq b ≤ hq a := by
  unfold hq
  have h : (3 : ℚ) ≤ a := by exact_mod_cast ha
  have h' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma h2q_two_mul {V : ℕ} (hV : 3 ≤ V) : h2q (2 * V) = hq V := by
  unfold h2q hq
  have h : (3 : ℚ) ≤ V := by exact_mod_cast hV
  push_cast
  rw [div_eq_div_iff (by linarith) (by linarith)]
  ring

lemma hq_mul_h2q {m : ℕ} (hm : 5 ≤ m) : hq m * h2q (2 * m) ≤ h2q m := by
  rw [h2q_two_mul (by omega)]
  unfold hq h2q
  have h : (5 : ℚ) ≤ m := by exact_mod_cast hm
  rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith

lemma spacing (s : Finset ℕ) : ∀ V : ℕ, 5 ≤ V → (∀ W ∈ s, V ≤ W) →
    (∀ W ∈ s, ∀ W' ∈ s, W < W' → 2 * W ≤ W') → ∏ W ∈ s, hq W ≤ h2q V := by
  induction s using Finset.strongInduction with
  | H s ih =>
    intro V hV hle hsp
    by_cases hs : s.Nonempty
    · have hm : s.min' hs ∈ s := s.min'_mem hs
      have hVm : V ≤ s.min' hs := hle _ hm
      rw [← Finset.mul_prod_erase s _ hm]
      have h1 : ∏ W ∈ s.erase (s.min' hs), hq W ≤ h2q (2 * s.min' hs) := by
        apply ih (s.erase (s.min' hs)) (Finset.erase_ssubset hm) (2 * s.min' hs) (by omega)
        · intro W hW
          have hWs := Finset.mem_of_mem_erase hW
          have hne := Finset.ne_of_mem_erase hW
          have : s.min' hs ≤ W := s.min'_le W hWs
          exact hsp _ hm W hWs (lt_of_le_of_ne this (Ne.symm hne))
        · intro W hW W' hW' hlt
          exact hsp W (Finset.mem_of_mem_erase hW) W' (Finset.mem_of_mem_erase hW') hlt
      have hmpos : 0 ≤ hq (s.min' hs) := le_trans zero_le_one (one_le_hq (by omega))
      calc hq (s.min' hs) * ∏ W ∈ s.erase (s.min' hs), hq W
          ≤ hq (s.min' hs) * h2q (2 * s.min' hs) := mul_le_mul_of_nonneg_left h1 hmpos
        _ ≤ h2q (s.min' hs) := hq_mul_h2q (by omega)
        _ ≤ h2q V := h2q_anti hV hVm
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.prod_empty]
      exact one_le_h2q hV

/-- Telescoping along an injective smallest-child map. -/
lemma telescope (X Y : Finset ℕ) (c : ℕ → ℕ) (hY : Y ⊆ X) (hX2 : ∀ q ∈ X, 2 ≤ q)
    (hcX : ∀ p ∈ Y, c p ∈ X) (hinj : Set.InjOn c Y) (hcle : ∀ p ∈ Y, 2 * c p ≤ p + 1) :
    ∏ q ∈ X, (1 + 1 / (q : ℚ)) ≤ ∏ q ∈ X \ Y, fq q := by
  have hcY : Y.image c ⊆ X := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact hcX p hp
  have hfpos : ∀ q ∈ X, 0 < fq q := fun q hq => lt_of_lt_of_le zero_lt_one (fq_one_le (hX2 q hq))
  have hYpos : 0 < ∏ q ∈ Y, fq q := Finset.prod_pos (fun q hq => hfpos q (hY hq))
  have key : (∏ q ∈ X, (1 + 1 / (q : ℚ))) * ∏ q ∈ Y, fq q ≤ ∏ q ∈ X, fq q := by
    rw [← Finset.prod_sdiff hcY, Finset.prod_image hinj]
    rw [← Finset.prod_sdiff hcY (f := fq), Finset.prod_image hinj (f := fq)]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    apply mul_le_mul
    · apply Finset.prod_le_prod
      · intro i hi
        have : (0 : ℚ) ≤ (i : ℚ) := by positivity
        positivity
      · intro i hi
        exact one_add_le_fq (hX2 i (Finset.mem_sdiff.mp hi).1)
    · apply Finset.prod_le_prod
      · intro i hi
        have h1 : (0 : ℚ) ≤ (c i : ℚ) := by positivity
        have h2 := hfpos i (hY hi)
        positivity
      · intro i hi
        exact tele_step (hX2 _ (hcX i hi)) (hcle i hi)
    · apply Finset.prod_nonneg
      intro i hi
      have h1 : (0 : ℚ) ≤ (c i : ℚ) := by positivity
      have h2 := hfpos i (hY hi)
      positivity
    · apply Finset.prod_nonneg
      intro i hi
      exact le_of_lt (hfpos i (Finset.mem_sdiff.mp hi).1)
  rw [← Finset.prod_sdiff hY (f := fq)] at key
  exact le_of_mul_le_mul_right key hYpos


def gQ (K Z : ℕ) : ℚ := if (K + 3) / 2 ≤ Z then h2q Z else hq ((K + 3) / 2) * h2q (Z ^ 2)

lemma fact_z_of {z b c : ℕ} (hz : z.Prime) (hz2 : z ≠ 2) : (2 ^ b * z ^ c).factorization z = c := by
  rw [Nat.factorization_mul (by positivity) (pow_ne_zero _ hz.ne_zero), Nat.factorization_pow,
    Nat.factorization_pow]
  simp [hz.factorization, Nat.prime_two.factorization, hz2]

lemma pow_family_bound (z c0 : ℕ) (hz : 5 ≤ z) (hc0 : 1 ≤ c0) (D : Finset ℕ) (hD : ∀ c ∈ D, c0 ≤ c) :
    ∏ c ∈ D, hq (z ^ c) ≤ h2q (z ^ c0) := by
  have hinj : Set.InjOn (fun c => z ^ c) (D : Set ℕ) := by
    intro a _ b _ hab
    exact Nat.pow_right_injective (by omega) hab
  rw [← Finset.prod_image (f := hq) hinj]
  apply spacing
  · calc 5 ≤ z := hz
      _ = z ^ 1 := (pow_one z).symm
      _ ≤ z ^ c0 := Nat.pow_le_pow_right (by omega) hc0
  · intro W hW
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hW
    exact Nat.pow_le_pow_right (by omega) (hD c hc)
  · intro W hW W' hW' hlt
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hW
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hW'
    have hcc : c < c' := (Nat.pow_lt_pow_iff_right (by omega)).mp hlt
    calc 2 * z ^ c ≤ z * z ^ c := Nat.mul_le_mul_right _ (by omega)
      _ = z ^ (c + 1) := by ring
      _ ≤ z ^ c' := Nat.pow_le_pow_right (by omega) hcc

lemma leaves_bound (z Z K : ℕ) (hz : z.Prime) (hz2 : z ≠ 2) (hK : 151 ≤ K) (hZ5 : 5 ≤ Z)
    (hmode : (Z ≤ z ∧ (K + 3) / 2 ≤ Z) ∨ (z = Z ∧ (K + 3) / 2 ≤ Z ^ 2))
    (L : Finset ℕ) (hL : ∀ W ∈ L, K + 2 ≤ W ∧ ∃ b c, 1 ≤ b ∧ W = 2 ^ b * z ^ c) :
    ∏ W ∈ L, hq W ≤ hq (2 ^ Nat.log2 (K + 1)) * gQ K Z := by
  have hzZ : Z ≤ z := by rcases hmode with h | h <;> omega
  have hV : 128 ≤ 2 ^ Nat.log2 (K + 1) := by
    have : 7 ≤ Nat.log2 (K + 1) := (Nat.le_log2 (by omega)).mpr (by omega)
    calc 128 = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ Nat.log2 (K + 1) := Nat.pow_le_pow_right (by omega) this
  have hVle : 2 ^ Nat.log2 (K + 1) ≤ K + 1 := Nat.log2_self_le (by omega)
  set V := 2 ^ Nat.log2 (K + 1) with hVdef
  set W0 := (K + 3) / 2 with hW0
  let B : ℕ → ℚ := fun c => if c = 0 then hq V else hq (max W0 (z ^ c))
  have hB1 : ∀ c, 1 ≤ B c := by
    intro c
    simp only [B]
    split_ifs
    · exact one_le_hq (by omega)
    · exact one_le_hq (by omega)
  -- fiber bounds
  have hfib : ∀ c, ∏ W ∈ L with W.factorization z = c, hq W ≤ B c := by
    intro c
    have hform : ∀ W ∈ L.filter (fun W => W.factorization z = c),
        K + 2 ≤ W ∧ ∃ b, 1 ≤ b ∧ W = 2 ^ b * z ^ c := by
      intro W hW
      obtain ⟨hWL, hWc⟩ := Finset.mem_filter.mp hW
      obtain ⟨h1, b, c', hb, rfl⟩ := hL W hWL
      rw [fact_z_of hz hz2] at hWc
      subst hWc
      exact ⟨h1, b, hb, rfl⟩
    have hsp : ∀ W ∈ L.filter (fun W => W.factorization z = c),
        ∀ W' ∈ L.filter (fun W => W.factorization z = c), W < W' → 2 * W ≤ W' := by
      intro W hW W' hW' hlt
      obtain ⟨_, b, _, rfl⟩ := hform W hW
      obtain ⟨_, b', _, rfl⟩ := hform W' hW'
      have hzc : 0 < z ^ c := pow_pos hz.pos c
      have hbb : 2 ^ b < 2 ^ b' := lt_of_mul_lt_mul_right hlt (Nat.zero_le _)
      have hbb' : b < b' := (Nat.pow_lt_pow_iff_right (by omega)).mp hbb
      have : 2 * 2 ^ b ≤ 2 ^ b' := by
        calc 2 * 2 ^ b = 2 ^ (b + 1) := by ring
          _ ≤ 2 ^ b' := Nat.pow_le_pow_right (by omega) hbb'
      calc 2 * (2 ^ b * z ^ c) = (2 * 2 ^ b) * z ^ c := by ring
        _ ≤ 2 ^ b' * z ^ c := Nat.mul_le_mul_right _ this
    by_cases hc : c = 0
    · subst hc
      have hB : B 0 = hq V := by simp [B]
      rw [hB, ← h2q_two_mul (by omega)]
      apply spacing _ _ (by omega) _ hsp
      intro W hW
      obtain ⟨h1, b, hb, hWe⟩ := hform W hW
      rw [pow_zero, mul_one] at hWe
      subst hWe
      have : Nat.log2 (K + 1) < b := by
        have : 2 ^ Nat.log2 (K + 1) < 2 ^ b := by omega
        exact (Nat.pow_lt_pow_iff_right (by omega)).mp this
      calc 2 * V = 2 ^ (Nat.log2 (K + 1) + 1) := by rw [hVdef]; ring
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) this
    · have hB : B c = hq (max W0 (z ^ c)) := by simp [B, hc]
      have hzc : z ≤ z ^ c := by
        calc z = z ^ 1 := (pow_one z).symm
          _ ≤ z ^ c := Nat.pow_le_pow_right hz.pos (by omega)
      rw [hB, ← h2q_two_mul (by omega)]
      apply spacing _ _ (by omega) _ hsp
      intro W hW
      obtain ⟨h1, b, hb, hWe⟩ := hform W hW
      have h2b : 2 ≤ 2 ^ b := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
      have hW2 : 2 * z ^ c ≤ W := by rw [hWe]; exact Nat.mul_le_mul_right _ h2b
      have hWeven : 2 ∣ W := by
        rw [hWe]
        exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
      obtain ⟨w, hw⟩ := hWeven
      rcases le_total W0 (z ^ c) with h | h
      · rw [max_eq_right h]; exact hW2
      · rw [max_eq_left h]; omega
  have hmaps : ∀ W ∈ L, W.factorization z ∈ L.image (fun W => W.factorization z) :=
    fun W hW => Finset.mem_image_of_mem _ hW
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  set C := L.image (fun W => W.factorization z)
  have step1 : ∏ c ∈ C, ∏ W ∈ L with W.factorization z = c, hq W ≤ ∏ c ∈ C, B c := by
    apply Finset.prod_le_prod
    · intro c _
      apply Finset.prod_nonneg
      intro W hW
      have := (hL W (Finset.mem_filter.mp hW).1).1
      exact le_trans zero_le_one (one_le_hq (by omega))
    · intro c _
      exact hfib c
  refine le_trans step1 ?_
  have step2 : ∏ c ∈ C, B c ≤ B 0 * ∏ c ∈ C.erase 0, B c := by
    rw [← Finset.erase_insert_eq_erase, Finset.mul_prod_erase _ _ (Finset.mem_insert_self 0 C)]
    exact prod_mono_set B (Finset.subset_insert 0 C) (fun i _ => hB1 i)
  refine le_trans step2 ?_
  have hB0 : B 0 = hq V := by simp [B]
  rw [hB0]
  apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (one_le_hq (by omega)))
  have hD : ∀ c ∈ C.erase 0, B c = hq (max W0 (z ^ c)) := by
    intro c hc
    simp [B, Finset.ne_of_mem_erase hc]
  rw [Finset.prod_congr rfl hD]
  set D := C.erase 0
  have hD1 : ∀ c ∈ D, 1 ≤ c := fun c hc => Nat.one_le_iff_ne_zero.mpr (Finset.ne_of_mem_erase hc)
  by_cases hW0Z : W0 ≤ Z
  · have hg : gQ K Z = h2q Z := by simp [gQ, ← hW0, hW0Z]
    rw [hg]
    have hcongr : ∀ c ∈ D, hq (max W0 (z ^ c)) = hq (z ^ c) := by
      intro c hc
      have : z ≤ z ^ c := by
        calc z = z ^ 1 := (pow_one z).symm
          _ ≤ z ^ c := Nat.pow_le_pow_right hz.pos (hD1 c hc)
      rw [max_eq_right (by omega)]
    rw [Finset.prod_congr rfl hcongr]
    calc ∏ c ∈ D, hq (z ^ c) ≤ h2q (z ^ 1) := pow_family_bound z 1 (by omega) le_rfl D hD1
      _ = h2q z := by rw [pow_one]
      _ ≤ h2q Z := h2q_anti hZ5 hzZ
  · have hzeq : z = Z := by rcases hmode with h | h <;> omega
    have hW0Z2 : W0 ≤ Z ^ 2 := by rcases hmode with h | h <;> omega
    have hg : gQ K Z = hq W0 * h2q (Z ^ 2) := by simp [gQ, ← hW0, hW0Z]
    rw [hg]
    subst hzeq
    have hstep : ∏ c ∈ D, hq (max W0 (z ^ c)) ≤
        hq (max W0 (z ^ 1)) * ∏ c ∈ D.erase 1, hq (max W0 (z ^ c)) := by
      rw [← Finset.erase_insert_eq_erase, Finset.mul_prod_erase _ (fun c => hq (max W0 (z ^ c)))
        (Finset.mem_insert_self 1 D)]
      exact prod_mono_set _ (Finset.subset_insert 1 D) (fun i _ => one_le_hq (by omega))
    refine le_trans hstep ?_
    have h1 : hq (max W0 (z ^ 1)) = hq W0 := by rw [pow_one, max_eq_left (by omega)]
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (one_le_hq (by omega)))
    have hD2 : ∀ c ∈ D.erase 1, 2 ≤ c := by
      intro c hc
      have := hD1 c (Finset.mem_of_mem_erase hc)
      have := Finset.ne_of_mem_erase hc
      omega
    have hcongr : ∀ c ∈ D.erase 1, hq (max W0 (z ^ c)) = hq (z ^ c) := by
      intro c hc
      have : z ^ 2 ≤ z ^ c := Nat.pow_le_pow_right hz.pos (hD2 c hc)
      rw [max_eq_right (by omega)]
    rw [Finset.prod_congr rfl hcongr]
    exact pow_family_bound z 2 hZ5 (by omega) _ hD2


def dpart (z N : ℕ) : ℕ :=
  (N / 2 ^ N.factorization 2) / z ^ ((N / 2 ^ N.factorization 2).factorization z)

lemma dpart_decomp (z N : ℕ) : N = 2 ^ N.factorization 2 *
    z ^ ((N / 2 ^ N.factorization 2).factorization z) * dpart z N := by
  unfold dpart
  rw [mul_assoc, Nat.ordProj_mul_ordCompl_eq_self, Nat.ordProj_mul_ordCompl_eq_self]

lemma dpart_dvd (z N : ℕ) : dpart z N ∣ N :=
  (Nat.ordCompl_dvd _ z).trans (Nat.ordCompl_dvd N 2)

lemma dpart_ne_zero (z : ℕ) {N : ℕ} (hN : N ≠ 0) : dpart z N ≠ 0 := by
  intro h
  have := dpart_decomp z N
  rw [h, mul_zero] at this
  exact hN this

lemma dpart_not_two (z : ℕ) {N : ℕ} (hN : N ≠ 0) : ¬ 2 ∣ dpart z N := by
  intro h
  exact Nat.not_dvd_ordCompl Nat.prime_two hN (h.trans (Nat.ordCompl_dvd _ z))

lemma dpart_not_z {z N : ℕ} (hz : z.Prime) (hN : N ≠ 0) : ¬ z ∣ dpart z N := by
  have h2 : N / 2 ^ N.factorization 2 ≠ 0 := (Nat.ordCompl_pos 2 hN).ne'
  exact Nat.not_dvd_ordCompl hz h2

lemma dvd_dpart {z N r : ℕ} (hz : z.Prime) (hr : r.Prime) (hr2 : r ≠ 2) (hrz : r ≠ z)
    (hrN : r ∣ N) : r ∣ dpart z N := by
  rw [dpart_decomp z N] at hrN
  rcases (Nat.Prime.dvd_mul hr).mp hrN with h | h
  · rcases (Nat.Prime.dvd_mul hr).mp h with h' | h'
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h')) hr2
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow h')) hrz
  · exact h

theorem chain_bound (z Z K : ℕ) (hz : z.Prime) (hz2 : z ≠ 2) (hK : 151 ≤ K) (hZ5 : 5 ≤ Z)
    (hmode : (Z ≤ z ∧ (K + 3) / 2 ≤ Z) ∨ (z = Z ∧ (K + 3) / 2 ≤ Z ^ 2))
    (X : Finset ℕ) (slots : List ℕ)
    (hXK : ∀ q ∈ X, K < q)
    (hXodd : ∀ q ∈ X, ¬ 2 ∣ q)
    (hc : ∀ q ∈ X, ∀ r, r.Prime → r ∣ q + 1 → r ≠ 2 → r ≠ z → r ∈ X ∨ r ∈ slots)
    (hPU : ∀ q ∈ X, ∀ q' ∈ X, ∀ r, r.Prime → r ≠ 2 → r ≠ z → r ∣ q + 1 → r ∣ q' + 1 → q = q') :
    ∏ q ∈ X, (1 + 1 / (q : ℚ)) ≤
      (slots.map (fun s => fq (max (K + 1) (2 * s - 1)))).prod *
        (hq (2 ^ Nat.log2 (K + 1)) * gQ K Z) := by
  let d : ℕ → ℕ := fun q => dpart z (q + 1)
  let c : ℕ → ℕ := fun q => (d q).minFac
  have hcp : ∀ q, d q ≠ 1 → (c q).Prime := fun q h => Nat.minFac_prime h
  have hcdvd : ∀ q, c q ∣ q + 1 := fun q => (Nat.minFac_dvd _).trans (dpart_dvd z (q + 1))
  have hc2 : ∀ q, c q ≠ 2 := by
    intro q h
    have : 2 ∣ d q := h ▸ Nat.minFac_dvd (d q)
    exact dpart_not_two z (Nat.succ_ne_zero q) this
  have hcz : ∀ q, c q ≠ z := by
    intro q h
    have : z ∣ d q := h ▸ Nat.minFac_dvd (d q)
    exact dpart_not_z hz (Nat.succ_ne_zero q) this
  have h2c : ∀ q ∈ X, d q ≠ 1 → 2 * c q ≤ q + 1 := by
    intro q hq hd
    have hcop : Nat.Coprime 2 (c q) :=
      (Nat.coprime_primes Nat.prime_two (hcp q hd)).mpr (Ne.symm (hc2 q))
    have h2 : 2 ∣ q + 1 := by
      have := hXodd q hq
      omega
    exact Nat.le_of_dvd (Nat.succ_pos q) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 (hcdvd q))
  have hinj : ∀ q ∈ X, ∀ q' ∈ X, d q ≠ 1 → d q' ≠ 1 → c q = c q' → q = q' := by
    intro q hq q' hq' hd hd' hcc
    exact hPU q hq q' hq' (c q) (hcp q hd) (hc2 q) (hcz q) (hcdvd q) (hcc ▸ hcdvd q')
  let Y := X.filter (fun q => d q ≠ 1 ∧ c q ∈ X)
  have hYX : Y ⊆ X := Finset.filter_subset _ _
  have htel := telescope X Y c hYX (fun q hq => by have := hXK q hq; omega)
    (fun p hp => (Finset.mem_filter.mp hp).2.2)
    (fun p hp p' hp' h => hinj p (Finset.mem_filter.mp hp).1 p' (Finset.mem_filter.mp hp').1
      (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp').2.1 h)
    (fun p hp => h2c p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2.1)
  refine le_trans htel ?_
  rw [← Finset.prod_filter_mul_prod_filter_not (X \ Y) (fun q => d q = 1)]
  set Lv := (X \ Y).filter (fun q => d q = 1)
  set Bt := (X \ Y).filter (fun q => ¬ d q = 1)
  have hLvX : ∀ q ∈ Lv, q ∈ X := fun q hq => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1
  have hBtX : ∀ q ∈ Bt, q ∈ X := fun q hq => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1
  -- leaves
  have hleaf : ∏ q ∈ Lv, fq q ≤ hq (2 ^ Nat.log2 (K + 1)) * gQ K Z := by
    have hfh : ∀ q ∈ Lv, fq q = hq (q + 1) := by
      intro q _
      unfold fq hq
      push_cast
      ring_nf
    rw [Finset.prod_congr rfl hfh]
    have hinj1 : Set.InjOn (fun q => q + 1) (Lv : Set ℕ) := fun a _ b _ h => by simpa using h
    rw [← Finset.prod_image (f := hq) hinj1]
    apply leaves_bound z Z K hz hz2 hK hZ5 hmode
    intro W hW
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hW
    have hqX := hLvX q hq
    have hd1 : d q = 1 := (Finset.mem_filter.mp hq).2
    refine ⟨by have := hXK q hqX; omega, (q + 1).factorization 2,
      ((q + 1) / 2 ^ (q + 1).factorization 2).factorization z, ?_, ?_⟩
    · have h2 : 2 ∣ q + 1 := by
        have := hXodd q hqX
        omega
      exact Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero q) h2
    · have := dpart_decomp z (q + 1)
      simp only [d] at hd1
      rw [hd1, mul_one] at this
      exact this
  -- bottoms
  have hbot : ∏ q ∈ Bt, fq q ≤ (slots.map (fun s => fq (max (K + 1) (2 * s - 1)))).prod := by
    have hslot : ∀ q ∈ Bt, c q ∈ slots := by
      intro q hq
      have hqX := hBtX q hq
      have hd : ¬ d q = 1 := (Finset.mem_filter.mp hq).2
      have hnY : q ∉ Y := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).2
      have hcX : c q ∉ X := by
        intro h
        exact hnY (Finset.mem_filter.mpr ⟨hqX, hd, h⟩)
      rcases hc q hqX (c q) (hcp q hd) (hcdvd q) (hc2 q) (hcz q) with h | h
      · exact absurd h hcX
      · exact h
    have step1 : ∏ q ∈ Bt, fq q ≤ ∏ q ∈ Bt, fq (max (K + 1) (2 * c q - 1)) := by
      apply Finset.prod_le_prod
      · intro q hq
        exact le_trans zero_le_one (fq_one_le (by have := hXK q (hBtX q hq); omega))
      · intro q hq
        have hqX := hBtX q hq
        have hd : ¬ d q = 1 := (Finset.mem_filter.mp hq).2
        have := h2c q hqX hd
        have := hXK q hqX
        exact fq_anti (by omega) (by omega)
    refine le_trans step1 ?_
    have hinjB : Set.InjOn c (Bt : Set ℕ) := by
      intro q hq q' hq' h
      exact hinj q (hBtX q hq) q' (hBtX q' hq') (Finset.mem_filter.mp hq).2
        (Finset.mem_filter.mp hq').2 h
    rw [← Finset.prod_image (f := fun s => fq (max (K + 1) (2 * s - 1))) hinjB]
    have hsub : Bt.image c ⊆ slots.toFinset := by
      intro s hs
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hs
      exact List.mem_toFinset.mpr (hslot q hq)
    refine le_trans (prod_mono_set _ hsub (fun i _ => fq_one_le (by omega))) ?_
    exact list_prod_ge_finset slots _ (fun i => fq_one_le (by omega))
  have hLvpos : 0 ≤ ∏ q ∈ Lv, fq q :=
    Finset.prod_nonneg (fun q hq => le_trans zero_le_one
      (fq_one_le (by have := hXK q (hLvX q hq); omega)))
  have hlistpos : 0 ≤ (slots.map (fun s => fq (max (K + 1) (2 * s - 1)))).prod := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact le_trans zero_le_one (fq_one_le (by omega))
  have hgpos : 0 ≤ hq (2 ^ Nat.log2 (K + 1)) * gQ K Z := le_trans hLvpos hleaf
  calc (∏ q ∈ Lv, fq q) * ∏ q ∈ Bt, fq q
      ≤ (hq (2 ^ Nat.log2 (K + 1)) * gQ K Z) *
          (slots.map (fun s => fq (max (K + 1) (2 * s - 1)))).prod :=
        mul_le_mul hleaf hbot (Finset.prod_nonneg (fun q hq => le_trans zero_le_one
          (fq_one_le (by have := hXK q (hBtX q hq); omega)))) hgpos
    _ = _ := mul_comm _ _

inductive Cert where
  | node : Nat → List Cert → Cert
  | comp : Nat → Cert
  | prune : Cert

/-- b-loop: candidates p*m - 1 for p = 2, 4, 8, ... with p*m ≤ K+1. -/
def bl (K last m : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, p =>
    if p * m ≤ K + 1 then
      (if last < p * m - 1 ∧ (p * m - 1) % 3 = 1 then [p * m - 1] else []) ++ bl K last m fuel (2 * p)
    else []

def cl (K last Z : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, m => if 2 * m ≤ K + 1 then bl K last m 64 2 ++ cl K last Z fuel (m * Z) else []

def sl (K last Z : Nat) : List Nat → Nat → List Nat
  | [], m => cl K last Z 64 m
  | s :: rest, m => sl K last Z rest m ++ (if 2 * m * s ≤ K + 1 then sl K last Z rest (m * s) else [])

def cands (K last Z : Nat) (slots : List Nat) : List Nat := sl K last Z slots 1

def ubN (K : Nat) (slots : List Nat) : Nat := (slots.map (fun s => max (K+1) (2*s-1) + 1)).prod
def ubD (K : Nat) (slots : List Nat) : Nat := (slots.map (fun s => max (K+1) (2*s-1) - 1)).prod

def gN (K Z : Nat) : Nat := if (K+3)/2 ≤ Z then Z else (K+3)/2 * Z^2
def gD (K Z : Nat) : Nat := if (K+3)/2 ≤ Z then Z - 4 else ((K+3)/2 - 2) * (Z^2 - 4)

def mN (K : Nat) : Nat := 2 ^ Nat.log2 (K+1)
def mD (K : Nat) : Nat := 2 ^ Nat.log2 (K+1) - 2

def lowN (Z : Nat) : Nat := 131719 * 2^256 * Z^2
def lowD (Z : Nat) : Nat := 131072 * (2^256 + 1) * (Z^2 + 1)

def nodeOK (Z : Nat) (uni : Bool) (K Pn Pd : Nat) (slots : List Nat) : Bool :=
  decide (Pn * (ubN K slots * mN K * gN K Z) * lowD Z < Pd * (ubD K slots * mD K * gD K Z) * lowN Z) &&
  decide (151 ≤ K) && decide (K + 1 < 2^63) && decide ((K+3)/2 ≤ Z^2) &&
  (!uni || decide ((K+3)/2 ≤ Z))

def chk (Z : Nat) (uni : Bool) : Nat → Cert → Nat → Nat → Nat → List Nat → Bool
  | 0, _, _, _, _, _ => false
  | fuel+1, Cert.node K acts, Pn, Pd, last, slots =>
    nodeOK Z uni K Pn Pd slots && (acts.length == (cands K last Z slots).length) &&
    ((cands K last Z slots).zip acts).all (fun x => match x.2 with
       | Cert.comp d => decide (1 < d) && decide (d < x.1) && x.1 % d == 0
       | Cert.prune => decide (Pd * x.1 * 131719 ≤ Pn * (x.1 + 1) * 131072)
       | Cert.node _ _ => chk Z uni fuel x.2 (Pn * (x.1 + 1)) (Pd * x.1) x.1
           (slots.filter (fun s => (x.1 + 1) % s != 0) ++ [x.1]))
  | _+1, _, _, _, _, _ => false

lemma ub_cast (K : ℕ) (slots : List ℕ) :
    (ubN K slots : ℚ) / (ubD K slots) = (slots.map (fun s => fq (max (K + 1) (2 * s - 1)))).prod := by
  induction slots with
  | nil => simp [ubN, ubD]
  | cons a t ih =>
    simp only [ubN, ubD, List.map_cons, List.prod_cons] at ih ⊢
    have h1 : 1 ≤ max (K + 1) (2 * a - 1) := le_trans (by omega) (le_max_left _ _)
    rw [Nat.cast_mul, Nat.cast_mul, ← ih, mul_div_mul_comm, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub h1, Nat.cast_one]
    unfold fq
    rfl

lemma m_cast (K : ℕ) (hK : 151 ≤ K) : (mN K : ℚ) / (mD K) = hq (2 ^ Nat.log2 (K + 1)) := by
  have hV : 128 ≤ 2 ^ Nat.log2 (K + 1) := by
    have : 7 ≤ Nat.log2 (K + 1) := (Nat.le_log2 (by omega)).mpr (by omega)
    calc 128 = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ Nat.log2 (K + 1) := Nat.pow_le_pow_right (by omega) this
  unfold mN mD hq
  rw [Nat.cast_sub (by omega)]
  push_cast
  rfl

lemma g_cast (K Z : ℕ) (hK : 151 ≤ K) (hZ : 5 ≤ Z) : (gN K Z : ℚ) / (gD K Z) = gQ K Z := by
  unfold gN gD gQ hq h2q
  split_ifs with h
  · rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  · have hZ2 : 25 ≤ Z ^ 2 := by nlinarith
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    rw [div_mul_div_comm]

lemma mem_bl (K last m : ℕ) : ∀ j fuel p, j < fuel → p * 2 ^ j * m ≤ K + 1 →
    last < p * 2 ^ j * m - 1 → (p * 2 ^ j * m - 1) % 3 = 1 →
    p * 2 ^ j * m - 1 ∈ bl K last m fuel p := by
  intro j
  induction j with
  | zero =>
    intro fuel p hj h1 h2 h3
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [pow_zero, mul_one] at h1 h2 h3 ⊢
    simp only [bl, if_pos h1, if_pos (And.intro h2 h3)]
    exact List.mem_append_left _ (List.mem_singleton_self _)
  | succ j ih =>
    intro fuel p hj h1 h2 h3
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have he : p * 2 ^ (j + 1) * m = 2 * p * 2 ^ j * m := by ring
    rw [he] at h1 h2 h3 ⊢
    have hpm : p * m ≤ K + 1 := by
      have : p * m ≤ 2 * p * 2 ^ j * m := by
        have h1j : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        calc p * m = 1 * p * 1 * m := by ring
          _ ≤ 2 * p * 2 ^ j * m := by gcongr <;> omega
      omega
    simp only [bl, if_pos hpm]
    exact List.mem_append_right _ (ih f (2 * p) (by omega) h1 h2 h3)

lemma mem_cl (K last Z : ℕ) (hZ : 1 ≤ Z) : ∀ c fuel m, c < fuel → ∀ b, 1 ≤ b → b < 64 →
    2 ^ b * Z ^ c * m ≤ K + 1 → last < 2 ^ b * Z ^ c * m - 1 → (2 ^ b * Z ^ c * m - 1) % 3 = 1 →
    2 ^ b * Z ^ c * m - 1 ∈ cl K last Z fuel m := by
  intro c
  induction c with
  | zero =>
    intro fuel m hc b hb hb64 h1 h2 h3
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [pow_zero, mul_one] at h1 h2 h3 ⊢
    have h2b : 2 ≤ 2 ^ b := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
    have hm : 2 * m ≤ K + 1 := le_trans (Nat.mul_le_mul_right _ h2b) h1
    simp only [cl, if_pos hm]
    apply List.mem_append_left
    have he : 2 ^ b * m = 2 * 2 ^ (b - 1) * m := by
      rw [← pow_succ']
      congr 2
      omega
    rw [he] at h1 h2 h3 ⊢
    exact mem_bl K last m (b - 1) 64 2 (by omega) h1 h2 h3
  | succ c ih =>
    intro fuel m hc b hb hb64 h1 h2 h3
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have he : 2 ^ b * Z ^ (c + 1) * m = 2 ^ b * Z ^ c * (m * Z) := by ring
    rw [he] at h1 h2 h3 ⊢
    have h2b : 2 ≤ 2 ^ b := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
    have hZc : 1 ≤ Z ^ c := Nat.one_le_pow _ _ (by omega)
    have hm : 2 * m ≤ K + 1 := by
      have : 2 * m ≤ 2 ^ b * Z ^ c * (m * Z) := by
        calc 2 * m = 2 * 1 * (m * 1) := by ring
          _ ≤ 2 ^ b * Z ^ c * (m * Z) := by gcongr
      omega
    simp only [cl, if_pos hm]
    exact List.mem_append_right _ (ih f (m * Z) (by omega) b hb hb64 h1 h2 h3)

lemma mem_sl (K last Z : ℕ) (hZ : 1 ≤ Z) (b c : ℕ) (hb : 1 ≤ b) (hb64 : b < 64)
    (hc64 : c < 64) : ∀ (slots : List ℕ) (m : ℕ) (F : Finset ℕ), F ⊆ slots.toFinset →
    (∀ p ∈ F, 1 ≤ p) → 2 ^ b * Z ^ c * (m * ∏ p ∈ F, p) ≤ K + 1 →
    last < 2 ^ b * Z ^ c * (m * ∏ p ∈ F, p) - 1 →
    (2 ^ b * Z ^ c * (m * ∏ p ∈ F, p) - 1) % 3 = 1 →
    2 ^ b * Z ^ c * (m * ∏ p ∈ F, p) - 1 ∈ sl K last Z slots m := by
  intro slots
  induction slots with
  | nil =>
    intro m F hF _ h1 h2 h3
    have hF0 : F = ∅ := by
      simpa using hF
    subst hF0
    simp only [Finset.prod_empty, mul_one] at h1 h2 h3 ⊢
    exact mem_cl K last Z hZ c 64 m hc64 b hb hb64 h1 h2 h3
  | cons s rest ih =>
    intro m F hF hF1 h1 h2 h3
    by_cases hs : s ∈ F
    · have hprod : m * ∏ p ∈ F, p = (m * s) * ∏ p ∈ F.erase s, p := by
        rw [← Finset.mul_prod_erase F (fun p => p) hs]
        ring
      have hF' : F.erase s ⊆ rest.toFinset := by
        intro x hx
        have hxF := Finset.mem_of_mem_erase hx
        have hxs := Finset.ne_of_mem_erase hx
        have := hF hxF
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at this
        rcases this with h | h
        · exact absurd h hxs
        · exact List.mem_toFinset.mpr h
      rw [hprod] at h1 h2 h3 ⊢
      have hP1 : 1 ≤ ∏ p ∈ F.erase s, p :=
        Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr
          (fun p hp => Nat.one_le_iff_ne_zero.mp (hF1 p (Finset.mem_of_mem_erase hp))))
      have h2b : 2 ≤ 2 ^ b := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
      have hZc : 1 ≤ Z ^ c := Nat.one_le_pow _ _ (by omega)
      have hcond : 2 * m * s ≤ K + 1 := by
        have : 2 * m * s ≤ 2 ^ b * Z ^ c * (m * s * ∏ p ∈ F.erase s, p) := by
          calc 2 * m * s = 2 * 1 * (m * s * 1) := by ring
            _ ≤ 2 ^ b * Z ^ c * (m * s * ∏ p ∈ F.erase s, p) := by gcongr
        omega
      simp only [sl, if_pos hcond]
      exact List.mem_append_right _ (ih (m * s) (F.erase s) hF'
        (fun p hp => hF1 p (Finset.mem_of_mem_erase hp)) h1 h2 h3)
    · have hF' : F ⊆ rest.toFinset := by
        intro x hx
        have := hF hx
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at this
        rcases this with h | h
        · exact absurd (h ▸ hx) hs
        · exact List.mem_toFinset.mpr h
      simp only [sl]
      exact List.mem_append_left _ (ih m F hF' hF1 h1 h2 h3)

lemma exists_zip {α β : Type} : ∀ (l1 : List α) (l2 : List β) (x : α), x ∈ l1 →
    l1.length = l2.length → ∃ y, (x, y) ∈ l1.zip l2 := by
  intro l1
  induction l1 with
  | nil => intro l2 x hx; simp at hx
  | cons a t ih =>
    intro l2 x hx hlen
    cases l2 with
    | nil => simp at hlen
    | cons b u =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rcases List.mem_cons.mp hx with h | h
      · exact ⟨b, by rw [h]; simp⟩
      · obtain ⟨y, hy⟩ := ih u x h hlen
        exact ⟨y, by simp [hy]⟩

theorem chk_sound (Z : ℕ) (uni : Bool) (z : ℕ) (Q six : Finset ℕ)
    (hz : z.Prime) (hz2 : z ≠ 2) (hZ5 : 5 ≤ Z)
    (hmode : (uni = true ∧ Z ≤ z) ∨ z = Z)
    (hQp : ∀ q ∈ Q, q.Prime) (hQ3 : ∀ q ∈ Q, q % 3 = 1)
    (hdiv : ∀ q ∈ Q, ∀ r, r.Prime → r ∣ q + 1 → r ≠ 2 → r ≠ z → r ∈ Q ∨ r ∈ six)
    (hsqf : ∀ q ∈ Q, ∀ r, r.Prime → r ≠ 2 → r ≠ z → ¬ r ^ 2 ∣ q + 1)
    (hPU : ∀ q ∈ Q, ∀ q' ∈ Q, ∀ r, r.Prime → r ≠ 2 → r ≠ z → r ∣ q + 1 → r ∣ q' + 1 → q = q')
    (hlow : (lowN Z : ℚ) / (lowD Z) ≤ ∏ q ∈ Q, (1 + 1 / (q : ℚ)))
    (hup : ∏ q ∈ Q, (1 + 1 / (q : ℚ)) < 131719 / 131072) :
    ∀ fuel cert Pn Pd last slots, chk Z uni fuel cert Pn Pd last slots = true → 0 < Pd →
      (Pn : ℚ) / Pd = ∏ q ∈ Q.filter (fun q => q ≤ last), (1 + 1 / (q : ℚ)) → 151 ≤ last →
      (∀ s, s.Prime → s ≠ 2 → s ≠ z → ((s ∈ Q ∧ s ≤ last) ∨ s ∈ six) →
        ∀ p ∈ Q, last < p → s ∣ p + 1 → s ∈ slots) → False := by
  have hQodd : ∀ q ∈ Q, ¬ 2 ∣ q := by
    intro q hq h2
    have := (Nat.Prime.eq_one_or_self_of_dvd (hQp q hq) 2 h2)
    have := hQ3 q hq
    omega
  have hQ1 : ∀ q ∈ Q, 1 ≤ 1 + 1 / (q : ℚ) := fun q _ => by
    have : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    linarith
  have h2le : ∀ q ∈ Q, ∀ r, r.Prime → r ≠ 2 → r ∣ q + 1 → 2 * r ≤ q + 1 := by
    intro q hq r hr hr2 hrd
    have hcop : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2)
    have h2 : 2 ∣ q + 1 := by have := hQodd q hq; omega
    exact Nat.le_of_dvd (Nat.succ_pos q) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hrd)
  intro fuel
  induction fuel with
  | zero => intro cert Pn Pd last slots h; simp [chk] at h
  | succ fuel ih =>
    intro cert Pn Pd last slots h hPd hP hlast hI
    cases cert with
    | comp d => simp [chk] at h
    | prune => simp [chk] at h
    | node K acts =>
      simp only [chk, Bool.and_eq_true] at h
      obtain ⟨⟨hnode, hlen⟩, hall⟩ := h
      simp only [nodeOK, Bool.and_eq_true, decide_eq_true_eq] at hnode
      obtain ⟨⟨⟨⟨hineq, hK⟩, hK63⟩, hKZ2⟩, huni⟩ := hnode
      have huni' : uni = true → (K + 3) / 2 ≤ Z := by
        intro hu
        subst hu
        simpa using huni
      have hlen' : (cands K last Z slots).length = acts.length := by
        have := beq_iff_eq.mp hlen
        exact this.symm
      rw [List.all_eq_true] at hall
      have hsplit : ∏ q ∈ Q, (1 + 1 / (q : ℚ)) =
          (Pn : ℚ) / Pd * ∏ q ∈ Q.filter (fun q => ¬ q ≤ last), (1 + 1 / (q : ℚ)) := by
        rw [hP, Finset.prod_filter_mul_prod_filter_not]
      by_cases hbig : ∀ q ∈ Q.filter (fun q => ¬ q ≤ last), K < q
      · have hmode' : (Z ≤ z ∧ (K + 3) / 2 ≤ Z) ∨ (z = Z ∧ (K + 3) / 2 ≤ Z ^ 2) := by
          rcases hmode with ⟨hu, hzZ⟩ | hzZ
          · exact Or.inl ⟨hzZ, huni' hu⟩
          · exact Or.inr ⟨hzZ, hKZ2⟩
        have hXQ : ∀ q ∈ Q.filter (fun q => ¬ q ≤ last), q ∈ Q :=
          fun q hq => (Finset.mem_filter.mp hq).1
        have hXl : ∀ q ∈ Q.filter (fun q => ¬ q ≤ last), last < q :=
          fun q hq => by have := (Finset.mem_filter.mp hq).2; omega
        have hcb := chain_bound z Z K hz hz2 hK hZ5 hmode' (Q.filter (fun q => ¬ q ≤ last)) slots
          hbig (fun q hq => hQodd q (hXQ q hq))
          (by
            intro q hq r hr hrd hr2 hrz
            rcases hdiv q (hXQ q hq) r hr hrd hr2 hrz with hrQ | hr6
            · by_cases hrl : r ≤ last
              · exact Or.inr (hI r hr hr2 hrz (Or.inl ⟨hrQ, hrl⟩) q (hXQ q hq) (hXl q hq) hrd)
              · exact Or.inl (Finset.mem_filter.mpr ⟨hrQ, hrl⟩)
            · exact Or.inr (hI r hr hr2 hrz (Or.inr hr6) q (hXQ q hq) (hXl q hq) hrd))
          (fun q hq q' hq' r hr hr2 hrz h1 h2 =>
            hPU q (hXQ q hq) q' (hXQ q' hq') r hr hr2 hrz h1 h2)
        rw [← ub_cast, ← m_cast K hK, ← g_cast K Z hK hZ5] at hcb
        have hV : 128 ≤ 2 ^ Nat.log2 (K + 1) := by
          have : 7 ≤ Nat.log2 (K + 1) := (Nat.le_log2 (by omega)).mpr (by omega)
          calc 128 = 2 ^ 7 := by norm_num
            _ ≤ 2 ^ Nat.log2 (K + 1) := Nat.pow_le_pow_right (by omega) this
        have hubD : 0 < ubD K slots := by
          unfold ubD
          apply List.prod_pos
          intro x hx
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
          have := le_max_left (K + 1) (2 * y - 1)
          omega
        have hmD : 0 < mD K := by unfold mD; omega
        have hgD : 0 < gD K Z := by
          unfold gD
          split_ifs with hh
          · omega
          · have : 25 ≤ Z ^ 2 := by nlinarith
            apply Nat.mul_pos <;> omega
        have hlowD : 0 < lowD Z := by unfold lowD; positivity
        have hineqQ : (Pn : ℚ) * (ubN K slots * mN K * gN K Z) * lowD Z <
            Pd * (ubD K slots * mD K * gD K Z) * lowN Z := by exact_mod_cast hineq
        have hPpos : 0 ≤ (Pn : ℚ) / Pd := by positivity
        have h1 := mul_le_mul_of_nonneg_left hcb hPpos
        rw [← hsplit] at h1
        have h2 : (Pn : ℚ) / Pd * ((ubN K slots : ℚ) / (ubD K slots) *
            ((mN K : ℚ) / (mD K) * ((gN K Z : ℚ) / (gD K Z)))) < (lowN Z : ℚ) / (lowD Z) := by
          have hD1 : (0 : ℚ) < ubD K slots := by exact_mod_cast hubD
          have hD2 : (0 : ℚ) < mD K := by exact_mod_cast hmD
          have hD3 : (0 : ℚ) < gD K Z := by exact_mod_cast hgD
          have hD4 : (0 : ℚ) < lowD Z := by exact_mod_cast hlowD
          have hD5 : (0 : ℚ) < Pd := by exact_mod_cast hPd
          rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
            div_lt_div_iff₀ (by positivity) hD4]
          calc (Pn : ℚ) * (ubN K slots * (mN K * gN K Z)) * lowD Z
              = (Pn : ℚ) * (ubN K slots * mN K * gN K Z) * lowD Z := by ring
            _ < Pd * (ubD K slots * mD K * gD K Z) * lowN Z := hineqQ
            _ = lowN Z * (Pd * (ubD K slots * (mD K * gD K Z))) := by ring
        linarith
      · obtain ⟨q0, hq0X, hq0K⟩ : ∃ q0 ∈ Q.filter (fun q => ¬ q ≤ last), q0 ≤ K := by
          by_contra hc
          apply hbig
          intro q hq
          by_contra hq'
          exact hc ⟨q, hq, by omega⟩
        have hXne : (Q.filter (fun q => ¬ q ≤ last)).Nonempty := ⟨q0, hq0X⟩
        have hqsX := (Q.filter (fun q => ¬ q ≤ last)).min'_mem hXne
        set qs := (Q.filter (fun q => ¬ q ≤ last)).min' hXne with hqsdef
        have hqsQ : qs ∈ Q := (Finset.mem_filter.mp hqsX).1
        have hqsl : last < qs := by have := (Finset.mem_filter.mp hqsX).2; omega
        have hqsK : qs ≤ K := le_trans ((Q.filter (fun q => ¬ q ≤ last)).min'_le q0 hq0X) hq0K
        have hmin : ∀ q ∈ Q, last < q → qs ≤ q := fun q hq hql =>
          (Q.filter (fun q => ¬ q ≤ last)).min'_le q (Finset.mem_filter.mpr ⟨hq, by omega⟩)
        have hqsp := hQp qs hqsQ
        have hnot : qs ∉ Q.filter (fun q => q ≤ last) := by
          simp only [Finset.mem_filter, not_and, not_le]
          intro _
          exact hqsl
        -- completeness of the candidate list
        have hmem : qs ∈ cands K last Z slots := by
          have hN0 : qs + 1 ≠ 0 := Nat.succ_ne_zero qs
          have hdec := dpart_decomp z (qs + 1)
          have ha1 : 1 ≤ (qs + 1).factorization 2 :=
            Nat.prime_two.factorization_pos_of_dvd hN0 (by have := hQodd qs hqsQ; omega)
          have hsqd : Squarefree (dpart z (qs + 1)) := by
            rw [Nat.squarefree_iff_prime_squarefree]
            intro r hr hrr
            have hrd : r ∣ dpart z (qs + 1) := (dvd_mul_right r r).trans hrr
            have hr2 : r ≠ 2 := fun h => dpart_not_two z hN0 (h ▸ hrd)
            have hrz : r ≠ z := fun h => dpart_not_z hz hN0 (h ▸ hrd)
            apply hsqf qs hqsQ r hr hr2 hrz
            rw [pow_two]
            exact hrr.trans (dpart_dvd z (qs + 1))
          have hF : (dpart z (qs + 1)).primeFactors ⊆ slots.toFinset := by
            intro r hr
            have hrp := Nat.prime_of_mem_primeFactors hr
            have hrd := Nat.dvd_of_mem_primeFactors hr
            have hrN : r ∣ qs + 1 := hrd.trans (dpart_dvd z (qs + 1))
            have hr2 : r ≠ 2 := fun h => dpart_not_two z hN0 (h ▸ hrd)
            have hrz : r ≠ z := fun h => dpart_not_z hz hN0 (h ▸ hrd)
            apply List.mem_toFinset.mpr
            rcases hdiv qs hqsQ r hrp hrN hr2 hrz with hrQ | hr6
            · have hlt : r < qs := by
                have := h2le qs hqsQ r hrp hr2 hrN
                have := hrp.two_le
                omega
              have hrl : r ≤ last := by
                by_contra hc
                have := hmin r hrQ (by omega)
                omega
              exact hI r hrp hr2 hrz (Or.inl ⟨hrQ, hrl⟩) qs hqsQ hqsl hrN
            · exact hI r hrp hr2 hrz (Or.inr hr6) qs hqsQ hqsl hrN
          have hprodF : ∏ p ∈ (dpart z (qs + 1)).primeFactors, p = dpart z (qs + 1) :=
            Nat.prod_primeFactors_of_squarefree hsqd
          have hF1 : ∀ p ∈ (dpart z (qs + 1)).primeFactors, 1 ≤ p :=
            fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le
          have hdpos : 1 ≤ dpart z (qs + 1) := Nat.one_le_iff_ne_zero.mpr (dpart_ne_zero z hN0)
          have h2a : 2 ^ (qs + 1).factorization 2 ≤ qs + 1 := by
            have : 2 ^ (qs + 1).factorization 2 ∣ qs + 1 := Nat.ordProj_dvd (qs + 1) 2
            exact Nat.le_of_dvd (Nat.succ_pos qs) this
          have ha64 : (qs + 1).factorization 2 < 64 := by
            by_contra hc
            have : 2 ^ 64 ≤ 2 ^ (qs + 1).factorization 2 := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have hzb : z ^ ((qs + 1) / 2 ^ (qs + 1).factorization 2).factorization z ≤ qs + 1 := by
            have : z ^ ((qs + 1) / 2 ^ (qs + 1).factorization 2).factorization z ∣ qs + 1 := by
              conv_rhs => rw [hdec]
              exact Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _
            exact Nat.le_of_dvd (Nat.succ_pos qs) this
          have hq3 : (qs + 1 - 1) % 3 = 1 := by simpa using hQ3 qs hqsQ
          unfold cands
          rcases hmode with ⟨hu, hzZ⟩ | hzZ
          · have hW0 := huni' hu
            have hb0 : ((qs + 1) / 2 ^ (qs + 1).factorization 2).factorization z = 0 := by
              by_contra hb
              have hzle : z ≤ z ^ ((qs + 1) / 2 ^ (qs + 1).factorization 2).factorization z := by
                calc z = z ^ 1 := (pow_one z).symm
                  _ ≤ _ := Nat.pow_le_pow_right hz.pos (by omega)
              have h2le' : 2 ≤ 2 ^ (qs + 1).factorization 2 := by
                calc 2 = 2 ^ 1 := by norm_num
                  _ ≤ _ := Nat.pow_le_pow_right (by omega) ha1
              have : 2 * z ≤ qs + 1 := by
                calc 2 * z = 2 * z * 1 := by ring
                  _ ≤ 2 ^ (qs + 1).factorization 2 *
                      z ^ ((qs + 1) / 2 ^ (qs + 1).factorization 2).factorization z *
                      dpart z (qs + 1) := by gcongr
                  _ = qs + 1 := hdec.symm
              omega
            have heq : 2 ^ (qs + 1).factorization 2 * Z ^ 0 *
                (1 * ∏ p ∈ (dpart z (qs + 1)).primeFactors, p) = qs + 1 := by
              rw [hprodF, pow_zero, mul_one, one_mul]
              conv_rhs => rw [hdec, hb0, pow_zero, mul_one]
            have key := mem_sl K last Z (by omega) _ 0 ha1 ha64 (by norm_num) slots 1 _ hF hF1
              (by rw [heq]; omega) (by rw [heq]; omega) (by rw [heq]; exact hq3)
            rw [heq] at key
            simpa using key
          · have hc64 : ((qs + 1) / 2 ^ (qs + 1).factorization 2).factorization z < 64 := by
              by_contra hc
              have h1 : 2 ^ 64 ≤ 2 ^ ((qs + 1) / 2 ^ (qs + 1).factorization 2).factorization z :=
                Nat.pow_le_pow_right (by omega) (by omega)
              have h2 : 2 ^ ((qs + 1) / 2 ^ (qs + 1).factorization 2).factorization z ≤
                  z ^ ((qs + 1) / 2 ^ (qs + 1).factorization 2).factorization z :=
                Nat.pow_le_pow_left hz.two_le _
              omega
            have heq : 2 ^ (qs + 1).factorization 2 *
                Z ^ ((qs + 1) / 2 ^ (qs + 1).factorization 2).factorization z *
                (1 * ∏ p ∈ (dpart z (qs + 1)).primeFactors, p) = qs + 1 := by
              rw [hprodF, one_mul, ← hzZ]
              exact hdec.symm
            have key := mem_sl K last Z (by omega) _ _ ha1 ha64 hc64 slots 1 _ hF hF1
              (by rw [heq]; omega) (by rw [heq]; omega) (by rw [heq]; exact hq3)
            rw [heq] at key
            simpa using key
        obtain ⟨act, hact⟩ := exists_zip _ _ qs hmem hlen'
        have hx := hall (qs, act) hact
        cases act with
        | comp dd =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
          obtain ⟨⟨h1, h2⟩, h3⟩ := hx
          have : dd ∣ qs := Nat.dvd_of_mod_eq_zero h3
          rcases hqsp.eq_one_or_self_of_dvd dd this with h | h <;> omega
        | prune =>
          simp only [decide_eq_true_eq] at hx
          have hxQ : (Pd : ℚ) * qs * 131719 ≤ Pn * (qs + 1) * 131072 := by exact_mod_cast hx
          have hsub : insert qs (Q.filter (fun q => q ≤ last)) ⊆ Q := by
            intro q hq
            rcases Finset.mem_insert.mp hq with h | h
            · rw [h]; exact hqsQ
            · exact (Finset.mem_filter.mp h).1
          have h1 := prod_mono_set (fun q => 1 + 1 / (q : ℚ)) hsub hQ1
          rw [Finset.prod_insert hnot, ← hP] at h1
          have hqpos : (0 : ℚ) < qs := by exact_mod_cast hqsp.pos
          have hPdpos : (0 : ℚ) < Pd := by exact_mod_cast hPd
          have h2 : (131719 : ℚ) / 131072 ≤ (1 + 1 / (qs : ℚ)) * ((Pn : ℚ) / Pd) := by
            rw [show (1 + 1 / (qs : ℚ)) * ((Pn : ℚ) / Pd) = (Pn * (qs + 1)) / (Pd * qs) by
              field_simp]
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            linarith
          linarith
        | node K' acts' =>
          dsimp only at hx
          apply ih (Cert.node K' acts') (Pn * (qs + 1)) (Pd * qs) qs
            (slots.filter (fun s => (qs + 1) % s != 0) ++ [qs]) hx
          · exact Nat.mul_pos hPd hqsp.pos
          · have hfilt : Q.filter (fun q => q ≤ qs) = insert qs (Q.filter (fun q => q ≤ last)) := by
              ext q
              simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨hq, hqq⟩
                by_cases hql : q ≤ last
                · exact Or.inr ⟨hq, hql⟩
                · left
                  have := hmin q hq (by omega)
                  omega
              · rintro (h | ⟨hq, hql⟩)
                · rw [h]; exact ⟨hqsQ, le_rfl⟩
                · exact ⟨hq, by omega⟩
            rw [hfilt, Finset.prod_insert hnot, ← hP]
            have hqpos : (0 : ℚ) < qs := by exact_mod_cast hqsp.pos
            have hPdpos : (0 : ℚ) < Pd := by exact_mod_cast hPd
            push_cast
            field_simp
          · omega
          · intro s hs hs2 hsz hscase p hp hqp hsp
            simp only [List.mem_append, List.mem_filter, List.mem_singleton, bne_iff_ne, ne_eq]
            by_cases hseq : s = qs
            · exact Or.inr hseq
            left
            have hsn : ¬ s ∣ qs + 1 := fun hd => by
              have := hPU qs hqsQ p hp s hs hs2 hsz hd hsp
              omega
            have hsslot : s ∈ slots := by
              rcases hscase with ⟨hsQ, hsle⟩ | hs6
              · by_cases hsl : s ≤ last
                · exact hI s hs hs2 hsz (Or.inl ⟨hsQ, hsl⟩) p hp (by omega) hsp
                · exfalso
                  have := hmin s hsQ (by omega)
                  omega
              · exact hI s hs hs2 hsz (Or.inr hs6) p hp (by omega) hsp
            refine ⟨hsslot, ?_⟩
            intro h0
            exact hsn (Nat.dvd_of_mod_eq_zero h0)

def F14 : ℕ := 2 ^ 16384 + 1

lemma F14_eq : Nat.fermatNumber 14 = F14 := by
  unfold Nat.fermatNumber F14
  norm_num

def scanG (g : ℕ → Bool) (step : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, z => g z && scanG g step c (z + step)

lemma scanG_sound (g : ℕ → Bool) (step : ℕ) :
    ∀ c z, scanG g step c z = true → ∀ i < c, g (z + step * i) = true := by
  intro c
  induction c with
  | zero => intro z _ i hi; omega
  | succ c ih =>
    intro z h i hi
    simp only [scanG, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := ih (z + step) h.2 i (by omega)
      have he : z + step + step * i = z + step * (i + 1) := by ring
      rw [he] at this
      exact this

def g14 (F z : ℕ) : Bool := (F % z != 0) && (F % (z + 196608) != 0) && (F % (z + 393216) != 0) &&
  (F % (z + 589824) != 0) && (F % (z + 786432) != 0) && (F % (z + 983040) != 0) &&
  (F % (z + 1179648) != 0) && (F % (z + 1376256) != 0) && (F % (z + 1572864) != 0) &&
  (F % (z + 1769472) != 0)

lemma g14_sound (F z : ℕ) (h : g14 F z = true) : ∀ r < 10, F % (z + 196608 * r) ≠ 0 := by
  simp only [g14, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  intro r hr
  interval_cases r <;> simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul] <;> assumption

lemma scan14_sound (c z : ℕ) (h : scanG (g14 F14) 1966080 c z = true) :
    ∀ i < 10 * c, F14 % (z + 196608 * i) ≠ 0 := by
  intro i hi
  have h1 := scanG_sound (g14 F14) 1966080 c z h (i / 10) (by omega)
  have h2 := g14_sound F14 _ h1 (i % 10) (Nat.mod_lt _ (by norm_num))
  have he : z + 1966080 * (i / 10) + 196608 * (i % 10) = z + 196608 * i := by omega
  rw [he] at h2
  exact h2

def sqm (z : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => sqm z k (x * x % z)

lemma sqm_mod (z : ℕ) : ∀ k x, sqm z k x % z = x ^ (2 ^ k) % z := by
  intro k
  induction k with
  | zero => intro x; simp [sqm]
  | succ k ih =>
    intro x
    simp only [sqm]
    rw [ih, ← Nat.pow_mod]
    congr 1
    rw [← pow_two, ← pow_mul, pow_succ]
    ring_nf

lemma sqm_add (z : ℕ) : ∀ b a x, sqm z (a + b) x = sqm z a (sqm z b x) := by
  intro b
  induction b with
  | zero => intro a x; simp [sqm]
  | succ b ih =>
    intro a x
    rw [← Nat.add_assoc]
    simp only [sqm]
    exact ih a (x * x % z)

def allK (z : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, y => (y % z != z - 1) && allK z c (y * y % z)

lemma allK_sound (z : ℕ) : ∀ c y, allK z c y = true → ∀ j < c, sqm z j y % z ≠ z - 1 := by
  intro c
  induction c with
  | zero => intro y _ j hj; omega
  | succ c ih =>
    intro y h j hj
    simp only [allK, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    cases j with
    | zero => simpa [sqm] using h.1
    | succ j =>
      simp only [sqm]
      exact ih _ h.2 j (by omega)

def chk20 (z : ℕ) : Bool := (z == 167772161) || allK z 17 (sqm z 20 2)

lemma fermat_mod {z k : ℕ} (hz : 2 ≤ z) (hF : z ∣ Nat.fermatNumber k) : 2 ^ (2 ^ k) % z = z - 1 := by
  unfold Nat.fermatNumber at hF
  have h0 : (2 ^ 2 ^ k + 1) % z = 0 := Nat.mod_eq_zero_of_dvd hF
  have h1 : (2 ^ 2 ^ k % z + 1) % z = 0 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    exact h0
  have hlt := Nat.mod_lt (2 ^ 2 ^ k) (by omega : 0 < z)
  by_contra hne
  have : 2 ^ 2 ^ k % z + 1 < z := by omega
  rw [Nat.mod_eq_of_lt this] at h1
  omega

-- uses note #251968 (cole-dexter)
/-- One repeated-squaring step in ZMod p for 2^(2^k). -/
lemma sq_step {p k a b : ℕ} (h : (2 : ZMod p) ^ (2 ^ k) = (a : ZMod p))
    (hsq : (a * a) % p = b) : (2 : ZMod p) ^ (2 ^ (k + 1)) = (b : ZMod p) := by
  rw [pow_succ, pow_mul, h, sq, ← Nat.cast_mul, ← ZMod.natCast_mod, hsq]

/-- Divisibility of a Fermat number from 2^(2^k) = p - 1 in ZMod p. -/
lemma dvd_fermat_of_neg_one {p k : ℕ}
    (h : (2 : ZMod p) ^ (2 ^ k) = ((p - 1 : ℕ) : ZMod p)) (hp : 1 ≤ p) :
    p ∣ Nat.fermatNumber k := by
  rw [Nat.fermatNumber, ← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [h]
  have hsum : ((p - 1 : ℕ) : ZMod p) + 1 = ((p : ℕ) : ZMod p) := by
    have : p - 1 + 1 = p := by omega
    calc
      ((p - 1 : ℕ) : ZMod p) + 1 = ((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) := by simp
      _ = ((p - 1 + 1 : ℕ) : ZMod p) := (Nat.cast_add (p - 1) 1).symm
      _ = ((p : ℕ) : ZMod p) := by rw [this]
  rw [hsum, ZMod.natCast_self]

lemma prime_3853149761 : Nat.Prime 3853149761 := by
  apply lucas_certificate (a := 6) [(2, 6), (5, 1), (719, 1), (16747, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_1238926361552897 : Nat.Prime 1238926361552897 := by
  apply lucas_certificate (a := 3) [(2, 11), (157, 1), (3853149761, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_3853149761
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_6487031809 : Nat.Prime 6487031809 := by
  apply lucas_certificate (a := 7) [(2, 14), (3, 2), (29, 1), (37, 1), (41, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_1214251009 : Nat.Prime 1214251009 := by
  apply lucas_certificate (a := 7) [(2, 21), (3, 1), (193, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_825753601 : Nat.Prime 825753601 := by
  apply lucas_certificate (a := 23) [(2, 19), (3, 2), (5, 2), (7, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_2821517 : Nat.Prime 2821517 := by
  apply lucas_certificate (a := 2) [(2, 2), (449, 1), (1571, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_31065037602817 : Nat.Prime 31065037602817 := by
  apply lucas_certificate (a := 5) [(2, 19), (3, 1), (7, 1), (2821517, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2821517
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma dvd_F8_1238926361552897 : 1238926361552897 ∣ Nat.fermatNumber 8 := by
  apply dvd_fermat_of_neg_one (p := 1238926361552897) (k := 8) ?_ (by decide)
  have h0 : (2 : ZMod 1238926361552897) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 1238926361552897) := by simp
  have h1 := sq_step (p := 1238926361552897) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 1238926361552897) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 1238926361552897) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 1238926361552897) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 1238926361552897) (k := 4) (a := 65536) (b := 4294967296) h4 (by decide)
  have h6 := sq_step (p := 1238926361552897) (k := 5) (a := 4294967296) (b := 369476548468183) h5 (by decide)
  have h7 := sq_step (p := 1238926361552897) (k := 6) (a := 369476548468183) (b := 536649842807837) h6 (by decide)
  have h8 := sq_step (p := 1238926361552897) (k := 7) (a := 536649842807837) (b := 1238926361552896) h7 (by decide)
  simpa using h8

lemma dvd_F9_2424833 : 2424833 ∣ Nat.fermatNumber 9 := by
  apply dvd_fermat_of_neg_one (p := 2424833) (k := 9) ?_ (by decide)
  have h0 : (2 : ZMod 2424833) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 2424833) := by simp
  have h1 := sq_step (p := 2424833) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 2424833) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 2424833) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 2424833) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 2424833) (k := 4) (a := 65536) (b := 588053) h4 (by decide)
  have h6 := sq_step (p := 2424833) (k := 5) (a := 588053) (b := 896679) h5 (by decide)
  have h7 := sq_step (p := 2424833) (k := 6) (a := 896679) (b := 2253235) h6 (by decide)
  have h8 := sq_step (p := 2424833) (k := 7) (a := 2253235) (b := 1126485) h7 (by decide)
  have h9 := sq_step (p := 2424833) (k := 8) (a := 1126485) (b := 2424832) h8 (by decide)
  simpa using h9

lemma dvd_F9_f2 : 7455602825647884208337395736200454918783366342657 ∣ Nat.fermatNumber 9 := by
  apply dvd_fermat_of_neg_one (p := 7455602825647884208337395736200454918783366342657) (k := 9) ?_ (by decide)
  have h0 : (2 : ZMod 7455602825647884208337395736200454918783366342657) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 7455602825647884208337395736200454918783366342657) := by simp
  have h1 := sq_step (p := 7455602825647884208337395736200454918783366342657) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 7455602825647884208337395736200454918783366342657) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 7455602825647884208337395736200454918783366342657) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 7455602825647884208337395736200454918783366342657) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 7455602825647884208337395736200454918783366342657) (k := 4) (a := 65536) (b := 4294967296) h4 (by decide)
  have h6 := sq_step (p := 7455602825647884208337395736200454918783366342657) (k := 5) (a := 4294967296) (b := 18446744073709551616) h5 (by decide)
  have h7 := sq_step (p := 7455602825647884208337395736200454918783366342657) (k := 6) (a := 18446744073709551616) (b := 340282366920938463463374607431768211456) h6 (by decide)
  have h8 := sq_step (p := 7455602825647884208337395736200454918783366342657) (k := 7) (a := 340282366920938463463374607431768211456) (b := 7269532623614071092258058543823933517401990161470) h7 (by decide)
  have h9 := sq_step (p := 7455602825647884208337395736200454918783366342657) (k := 8) (a := 7269532623614071092258058543823933517401990161470) (b := 7455602825647884208337395736200454918783366342656) h8 (by decide)
  simpa using h9

lemma dvd_F10_6487031809 : 6487031809 ∣ Nat.fermatNumber 10 := by
  apply dvd_fermat_of_neg_one (p := 6487031809) (k := 10) ?_ (by decide)
  have h0 : (2 : ZMod 6487031809) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 6487031809) := by simp
  have h1 := sq_step (p := 6487031809) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 6487031809) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 6487031809) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 6487031809) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 6487031809) (k := 4) (a := 65536) (b := 4294967296) h4 (by decide)
  have h6 := sq_step (p := 6487031809) (k := 5) (a := 4294967296) (b := 5270345414) h5 (by decide)
  have h7 := sq_step (p := 6487031809) (k := 6) (a := 5270345414) (b := 6215265871) h6 (by decide)
  have h8 := sq_step (p := 6487031809) (k := 7) (a := 6215265871) (b := 6133425661) h7 (by decide)
  have h9 := sq_step (p := 6487031809) (k := 8) (a := 6133425661) (b := 3318068028) h8 (by decide)
  have h10 := sq_step (p := 6487031809) (k := 9) (a := 3318068028) (b := 6487031808) h9 (by decide)
  simpa using h10

lemma dvd_F11_974849 : 974849 ∣ Nat.fermatNumber 11 := by
  apply dvd_fermat_of_neg_one (p := 974849) (k := 11) ?_ (by decide)
  have h0 : (2 : ZMod 974849) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 974849) := by simp
  have h1 := sq_step (p := 974849) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 974849) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 974849) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 974849) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 974849) (k := 4) (a := 65536) (b := 757451) h4 (by decide)
  have h6 := sq_step (p := 974849) (k := 5) (a := 757451) (b := 236035) h5 (by decide)
  have h7 := sq_step (p := 974849) (k := 6) (a := 236035) (b := 875724) h6 (by decide)
  have h8 := sq_step (p := 974849) (k := 7) (a := 875724) (b := 262554) h7 (by decide)
  have h9 := sq_step (p := 974849) (k := 8) (a := 262554) (b := 105579) h8 (by decide)
  have h10 := sq_step (p := 974849) (k := 9) (a := 105579) (b := 501775) h9 (by decide)
  have h11 := sq_step (p := 974849) (k := 10) (a := 501775) (b := 974848) h10 (by decide)
  simpa using h11

lemma dvd_F11_f4 : 3560841906445833920513 ∣ Nat.fermatNumber 11 := by
  apply dvd_fermat_of_neg_one (p := 3560841906445833920513) (k := 11) ?_ (by decide)
  have h0 : (2 : ZMod 3560841906445833920513) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 3560841906445833920513) := by simp
  have h1 := sq_step (p := 3560841906445833920513) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 3560841906445833920513) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 3560841906445833920513) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 3560841906445833920513) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 3560841906445833920513) (k := 4) (a := 65536) (b := 4294967296) h4 (by decide)
  have h6 := sq_step (p := 3560841906445833920513) (k := 5) (a := 4294967296) (b := 18446744073709551616) h5 (by decide)
  have h7 := sq_step (p := 3560841906445833920513) (k := 6) (a := 18446744073709551616) (b := 3069296506375449095284) h6 (by decide)
  have h8 := sq_step (p := 3560841906445833920513) (k := 7) (a := 3069296506375449095284) (b := 2357136660529220622262) h7 (by decide)
  have h9 := sq_step (p := 3560841906445833920513) (k := 8) (a := 2357136660529220622262) (b := 1355227689250626971162) h8 (by decide)
  have h10 := sq_step (p := 3560841906445833920513) (k := 9) (a := 1355227689250626971162) (b := 1569071231249504001526) h9 (by decide)
  have h11 := sq_step (p := 3560841906445833920513) (k := 10) (a := 1569071231249504001526) (b := 3560841906445833920512) h10 (by decide)
  simpa using h11

lemma dvd_F12_114689 : 114689 ∣ Nat.fermatNumber 12 := by
  apply dvd_fermat_of_neg_one (p := 114689) (k := 12) ?_ (by decide)
  have h0 : (2 : ZMod 114689) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 114689) := by simp
  have h1 := sq_step (p := 114689) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 114689) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 114689) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 114689) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 114689) (k := 4) (a := 65536) (b := 93624) h4 (by decide)
  have h6 := sq_step (p := 114689) (k := 5) (a := 93624) (b := 2484) h5 (by decide)
  have h7 := sq_step (p := 114689) (k := 6) (a := 2484) (b := 91739) h6 (by decide)
  have h8 := sq_step (p := 114689) (k := 7) (a := 91739) (b := 50612) h7 (by decide)
  have h9 := sq_step (p := 114689) (k := 8) (a := 50612) (b := 110418) h8 (by decide)
  have h10 := sq_step (p := 114689) (k := 9) (a := 110418) (b := 5890) h9 (by decide)
  have h11 := sq_step (p := 114689) (k := 10) (a := 5890) (b := 56022) h10 (by decide)
  have h12 := sq_step (p := 114689) (k := 11) (a := 56022) (b := 114688) h11 (by decide)
  simpa using h12

lemma dvd_F12_26017793 : 26017793 ∣ Nat.fermatNumber 12 := by
  apply dvd_fermat_of_neg_one (p := 26017793) (k := 12) ?_ (by decide)
  have h0 : (2 : ZMod 26017793) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 26017793) := by simp
  have h1 := sq_step (p := 26017793) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 26017793) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 26017793) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 26017793) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 26017793) (k := 4) (a := 65536) (b := 2031451) h4 (by decide)
  have h6 := sq_step (p := 26017793) (k := 5) (a := 2031451) (b := 6946499) h5 (by decide)
  have h7 := sq_step (p := 26017793) (k := 6) (a := 6946499) (b := 605137) h6 (by decide)
  have h8 := sq_step (p := 26017793) (k := 7) (a := 605137) (b := 16370087) h7 (by decide)
  have h9 := sq_step (p := 26017793) (k := 8) (a := 16370087) (b := 18907417) h8 (by decide)
  have h10 := sq_step (p := 26017793) (k := 9) (a := 18907417) (b := 9735085) h9 (by decide)
  have h11 := sq_step (p := 26017793) (k := 10) (a := 9735085) (b := 13549078) h10 (by decide)
  have h12 := sq_step (p := 26017793) (k := 11) (a := 13549078) (b := 26017792) h11 (by decide)
  simpa using h12

lemma dvd_F13_f1 : 2710954639361 ∣ Nat.fermatNumber 13 := by
  apply dvd_fermat_of_neg_one (p := 2710954639361) (k := 13) ?_ (by decide)
  have h0 : (2 : ZMod 2710954639361) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 2710954639361) := by simp
  have h1 := sq_step (p := 2710954639361) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 2710954639361) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 2710954639361) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 2710954639361) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 2710954639361) (k := 4) (a := 65536) (b := 4294967296) h4 (by decide)
  have h6 := sq_step (p := 2710954639361) (k := 5) (a := 4294967296) (b := 1722039479257) h5 (by decide)
  have h7 := sq_step (p := 2710954639361) (k := 6) (a := 1722039479257) (b := 116939979071) h6 (by decide)
  have h8 := sq_step (p := 2710954639361) (k := 7) (a := 116939979071) (b := 2648737067683) h7 (by decide)
  have h9 := sq_step (p := 2710954639361) (k := 8) (a := 2648737067683) (b := 1574622026290) h8 (by decide)
  have h10 := sq_step (p := 2710954639361) (k := 9) (a := 1574622026290) (b := 917487127022) h9 (by decide)
  have h11 := sq_step (p := 2710954639361) (k := 10) (a := 917487127022) (b := 1439319910768) h10 (by decide)
  have h12 := sq_step (p := 2710954639361) (k := 11) (a := 1439319910768) (b := 2080789819822) h11 (by decide)
  have h13 := sq_step (p := 2710954639361) (k := 12) (a := 2080789819822) (b := 2710954639360) h12 (by decide)
  simpa using h13

lemma dvd_F13_f2 : 2663848877152141313 ∣ Nat.fermatNumber 13 := by
  apply dvd_fermat_of_neg_one (p := 2663848877152141313) (k := 13) ?_ (by decide)
  have h0 : (2 : ZMod 2663848877152141313) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 2663848877152141313) := by simp
  have h1 := sq_step (p := 2663848877152141313) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 2663848877152141313) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 2663848877152141313) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 2663848877152141313) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 2663848877152141313) (k := 4) (a := 65536) (b := 4294967296) h4 (by decide)
  have h6 := sq_step (p := 2663848877152141313) (k := 5) (a := 4294967296) (b := 2463650810796703738) h5 (by decide)
  have h7 := sq_step (p := 2663848877152141313) (k := 6) (a := 2463650810796703738) (b := 1219222423055755081) h6 (by decide)
  have h8 := sq_step (p := 2663848877152141313) (k := 7) (a := 1219222423055755081) (b := 2646224227946674161) h7 (by decide)
  have h9 := sq_step (p := 2663848877152141313) (k := 8) (a := 2646224227946674161) (b := 1020437421519370238) h8 (by decide)
  have h10 := sq_step (p := 2663848877152141313) (k := 9) (a := 1020437421519370238) (b := 1645259443175892308) h9 (by decide)
  have h11 := sq_step (p := 2663848877152141313) (k := 10) (a := 1645259443175892308) (b := 1890768205728257391) h10 (by decide)
  have h12 := sq_step (p := 2663848877152141313) (k := 11) (a := 1890768205728257391) (b := 1007126374703831118) h11 (by decide)
  have h13 := sq_step (p := 2663848877152141313) (k := 12) (a := 1007126374703831118) (b := 2663848877152141312) h12 (by decide)
  simpa using h13

lemma dvd_F15_1214251009 : 1214251009 ∣ Nat.fermatNumber 15 := by
  apply dvd_fermat_of_neg_one (p := 1214251009) (k := 15) ?_ (by decide)
  have h0 : (2 : ZMod 1214251009) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 1214251009) := by simp
  have h1 := sq_step (p := 1214251009) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 1214251009) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 1214251009) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 1214251009) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 1214251009) (k := 4) (a := 65536) (b := 652214269) h4 (by decide)
  have h6 := sq_step (p := 1214251009) (k := 5) (a := 652214269) (b := 201225188) h5 (by decide)
  have h7 := sq_step (p := 1214251009) (k := 6) (a := 201225188) (b := 101305731) h6 (by decide)
  have h8 := sq_step (p := 1214251009) (k := 7) (a := 101305731) (b := 391125352) h7 (by decide)
  have h9 := sq_step (p := 1214251009) (k := 8) (a := 391125352) (b := 511906844) h8 (by decide)
  have h10 := sq_step (p := 1214251009) (k := 9) (a := 511906844) (b := 499081137) h9 (by decide)
  have h11 := sq_step (p := 1214251009) (k := 10) (a := 499081137) (b := 480822969) h10 (by decide)
  have h12 := sq_step (p := 1214251009) (k := 11) (a := 480822969) (b := 685339716) h11 (by decide)
  have h13 := sq_step (p := 1214251009) (k := 12) (a := 685339716) (b := 424107494) h12 (by decide)
  have h14 := sq_step (p := 1214251009) (k := 13) (a := 424107494) (b := 579903821) h13 (by decide)
  have h15 := sq_step (p := 1214251009) (k := 14) (a := 579903821) (b := 1214251008) h14 (by decide)
  simpa using h15

lemma dvd_F16_825753601 : 825753601 ∣ Nat.fermatNumber 16 := by
  apply dvd_fermat_of_neg_one (p := 825753601) (k := 16) ?_ (by decide)
  have h0 : (2 : ZMod 825753601) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 825753601) := by simp
  have h1 := sq_step (p := 825753601) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 825753601) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 825753601) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 825753601) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 825753601) (k := 4) (a := 65536) (b := 166199291) h4 (by decide)
  have h6 := sq_step (p := 825753601) (k := 5) (a := 166199291) (b := 719950978) h5 (by decide)
  have h7 := sq_step (p := 825753601) (k := 6) (a := 719950978) (b := 113806991) h6 (by decide)
  have h8 := sq_step (p := 825753601) (k := 7) (a := 113806991) (b := 90414577) h7 (by decide)
  have h9 := sq_step (p := 825753601) (k := 8) (a := 90414577) (b := 234909129) h8 (by decide)
  have h10 := sq_step (p := 825753601) (k := 9) (a := 234909129) (b := 726734450) h9 (by decide)
  have h11 := sq_step (p := 825753601) (k := 10) (a := 726734450) (b := 444887051) h10 (by decide)
  have h12 := sq_step (p := 825753601) (k := 11) (a := 444887051) (b := 582500677) h11 (by decide)
  have h13 := sq_step (p := 825753601) (k := 12) (a := 582500677) (b := 547762015) h12 (by decide)
  have h14 := sq_step (p := 825753601) (k := 13) (a := 547762015) (b := 218604178) h13 (by decide)
  have h15 := sq_step (p := 825753601) (k := 14) (a := 218604178) (b := 498470358) h14 (by decide)
  have h16 := sq_step (p := 825753601) (k := 15) (a := 498470358) (b := 825753600) h15 (by decide)
  simpa using h16

lemma dvd_F17_31065037602817 : 31065037602817 ∣ Nat.fermatNumber 17 := by
  apply dvd_fermat_of_neg_one (p := 31065037602817) (k := 17) ?_ (by decide)
  have h0 : (2 : ZMod 31065037602817) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 31065037602817) := by simp
  have h1 := sq_step (p := 31065037602817) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 31065037602817) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 31065037602817) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 31065037602817) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 31065037602817) (k := 4) (a := 65536) (b := 4294967296) h4 (by decide)
  have h6 := sq_step (p := 31065037602817) (k := 5) (a := 4294967296) (b := 14094780788846) h5 (by decide)
  have h7 := sq_step (p := 31065037602817) (k := 6) (a := 14094780788846) (b := 23863838007525) h6 (by decide)
  have h8 := sq_step (p := 31065037602817) (k := 7) (a := 23863838007525) (b := 2948439122828) h7 (by decide)
  have h9 := sq_step (p := 31065037602817) (k := 8) (a := 2948439122828) (b := 12495367303868) h8 (by decide)
  have h10 := sq_step (p := 31065037602817) (k := 9) (a := 12495367303868) (b := 146254547590) h9 (by decide)
  have h11 := sq_step (p := 31065037602817) (k := 10) (a := 146254547590) (b := 14756822583080) h10 (by decide)
  have h12 := sq_step (p := 31065037602817) (k := 11) (a := 14756822583080) (b := 10718684629945) h11 (by decide)
  have h13 := sq_step (p := 31065037602817) (k := 12) (a := 10718684629945) (b := 24345465612770) h12 (by decide)
  have h14 := sq_step (p := 31065037602817) (k := 13) (a := 24345465612770) (b := 28610940716071) h13 (by decide)
  have h15 := sq_step (p := 31065037602817) (k := 14) (a := 28610940716071) (b := 652724177539) h14 (by decide)
  have h16 := sq_step (p := 31065037602817) (k := 15) (a := 652724177539) (b := 12660474327985) h15 (by decide)
  have h17 := sq_step (p := 31065037602817) (k := 16) (a := 12660474327985) (b := 31065037602816) h16 (by decide)
  simpa using h17

lemma dvd_F18_13631489 : 13631489 ∣ Nat.fermatNumber 18 := by
  apply dvd_fermat_of_neg_one (p := 13631489) (k := 18) ?_ (by decide)
  have h0 : (2 : ZMod 13631489) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 13631489) := by simp
  have h1 := sq_step (p := 13631489) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 13631489) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 13631489) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 13631489) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 13631489) (k := 4) (a := 65536) (b := 1048261) h4 (by decide)
  have h6 := sq_step (p := 13631489) (k := 5) (a := 1048261) (b := 3164342) h5 (by decide)
  have h7 := sq_step (p := 13631489) (k := 6) (a := 3164342) (b := 9153547) h6 (by decide)
  have h8 := sq_step (p := 13631489) (k := 7) (a := 9153547) (b := 3341897) h7 (by decide)
  have h9 := sq_step (p := 13631489) (k := 8) (a := 3341897) (b := 10252398) h8 (by decide)
  have h10 := sq_step (p := 13631489) (k := 9) (a := 10252398) (b := 2803299) h9 (by decide)
  have h11 := sq_step (p := 13631489) (k := 10) (a := 2803299) (b := 32346) h10 (by decide)
  have h12 := sq_step (p := 13631489) (k := 11) (a := 32346) (b := 10270552) h11 (by decide)
  have h13 := sq_step (p := 13631489) (k := 12) (a := 10270552) (b := 580251) h12 (by decide)
  have h14 := sq_step (p := 13631489) (k := 13) (a := 580251) (b := 7076190) h13 (by decide)
  have h15 := sq_step (p := 13631489) (k := 14) (a := 7076190) (b := 11792823) h14 (by decide)
  have h16 := sq_step (p := 13631489) (k := 15) (a := 11792823) (b := 1598622) h15 (by decide)
  have h17 := sq_step (p := 13631489) (k := 16) (a := 1598622) (b := 1635631) h16 (by decide)
  have h18 := sq_step (p := 13631489) (k := 17) (a := 1635631) (b := 13631488) h17 (by decide)
  simpa using h18

lemma dvd_F18_f2 : 81274690703860512587777 ∣ Nat.fermatNumber 18 := by
  apply dvd_fermat_of_neg_one (p := 81274690703860512587777) (k := 18) ?_ (by decide)
  have h0 : (2 : ZMod 81274690703860512587777) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 81274690703860512587777) := by simp
  have h1 := sq_step (p := 81274690703860512587777) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 81274690703860512587777) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 81274690703860512587777) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 81274690703860512587777) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 81274690703860512587777) (k := 4) (a := 65536) (b := 4294967296) h4 (by decide)
  have h6 := sq_step (p := 81274690703860512587777) (k := 5) (a := 4294967296) (b := 18446744073709551616) h5 (by decide)
  have h7 := sq_step (p := 81274690703860512587777) (k := 6) (a := 18446744073709551616) (b := 25855605151777247597751) h6 (by decide)
  have h8 := sq_step (p := 81274690703860512587777) (k := 7) (a := 25855605151777247597751) (b := 29861937464182673973188) h7 (by decide)
  have h9 := sq_step (p := 81274690703860512587777) (k := 8) (a := 29861937464182673973188) (b := 54682363270937173604437) h8 (by decide)
  have h10 := sq_step (p := 81274690703860512587777) (k := 9) (a := 54682363270937173604437) (b := 72615204318521639508108) h9 (by decide)
  have h11 := sq_step (p := 81274690703860512587777) (k := 10) (a := 72615204318521639508108) (b := 28566458183629092520628) h10 (by decide)
  have h12 := sq_step (p := 81274690703860512587777) (k := 11) (a := 28566458183629092520628) (b := 6908221700960968684588) h11 (by decide)
  have h13 := sq_step (p := 81274690703860512587777) (k := 12) (a := 6908221700960968684588) (b := 73379524006391106697565) h12 (by decide)
  have h14 := sq_step (p := 81274690703860512587777) (k := 13) (a := 73379524006391106697565) (b := 8172464363536267207547) h13 (by decide)
  have h15 := sq_step (p := 81274690703860512587777) (k := 14) (a := 8172464363536267207547) (b := 66256524079696495488677) h14 (by decide)
  have h16 := sq_step (p := 81274690703860512587777) (k := 15) (a := 66256524079696495488677) (b := 80887735892844728548425) h15 (by decide)
  have h17 := sq_step (p := 81274690703860512587777) (k := 16) (a := 80887735892844728548425) (b := 66567317205068245190383) h16 (by decide)
  have h18 := sq_step (p := 81274690703860512587777) (k := 17) (a := 66567317205068245190383) (b := 81274690703860512587776) h17 (by decide)
  simpa using h18

lemma dvd_F19_70525124609 : 70525124609 ∣ Nat.fermatNumber 19 := by
  apply dvd_fermat_of_neg_one (p := 70525124609) (k := 19) ?_ (by decide)
  have h0 : (2 : ZMod 70525124609) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 70525124609) := by simp
  have h1 := sq_step (p := 70525124609) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 70525124609) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 70525124609) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 70525124609) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 70525124609) (k := 4) (a := 65536) (b := 4294967296) h4 (by decide)
  have h6 := sq_step (p := 70525124609) (k := 5) (a := 4294967296) (b := 17914453655) h5 (by decide)
  have h7 := sq_step (p := 70525124609) (k := 6) (a := 17914453655) (b := 53638755428) h6 (by decide)
  have h8 := sq_step (p := 70525124609) (k := 7) (a := 53638755428) (b := 9063827964) h7 (by decide)
  have h9 := sq_step (p := 70525124609) (k := 8) (a := 9063827964) (b := 52464261589) h8 (by decide)
  have h10 := sq_step (p := 70525124609) (k := 9) (a := 52464261589) (b := 22031873826) h9 (by decide)
  have h11 := sq_step (p := 70525124609) (k := 10) (a := 22031873826) (b := 60560501547) h10 (by decide)
  have h12 := sq_step (p := 70525124609) (k := 11) (a := 60560501547) (b := 62625610890) h11 (by decide)
  have h13 := sq_step (p := 70525124609) (k := 12) (a := 62625610890) (b := 63745862117) h12 (by decide)
  have h14 := sq_step (p := 70525124609) (k := 13) (a := 63745862117) (b := 53742094424) h13 (by decide)
  have h15 := sq_step (p := 70525124609) (k := 14) (a := 53742094424) (b := 42002089058) h14 (by decide)
  have h16 := sq_step (p := 70525124609) (k := 15) (a := 42002089058) (b := 45617700793) h15 (by decide)
  have h17 := sq_step (p := 70525124609) (k := 16) (a := 45617700793) (b := 15503258458) h16 (by decide)
  have h18 := sq_step (p := 70525124609) (k := 17) (a := 15503258458) (b := 58006288948) h17 (by decide)
  have h19 := sq_step (p := 70525124609) (k := 18) (a := 58006288948) (b := 70525124608) h18 (by decide)
  simpa using h19

lemma dvd_F19_f3 : 37590055514133754286524446080499713 ∣ Nat.fermatNumber 19 := by
  apply dvd_fermat_of_neg_one (p := 37590055514133754286524446080499713) (k := 19) ?_ (by decide)
  have h0 : (2 : ZMod 37590055514133754286524446080499713) ^ (2 ^ 0) = ((2 : ℕ) : ZMod 37590055514133754286524446080499713) := by simp
  have h1 := sq_step (p := 37590055514133754286524446080499713) (k := 0) (a := 2) (b := 4) h0 (by decide)
  have h2 := sq_step (p := 37590055514133754286524446080499713) (k := 1) (a := 4) (b := 16) h1 (by decide)
  have h3 := sq_step (p := 37590055514133754286524446080499713) (k := 2) (a := 16) (b := 256) h2 (by decide)
  have h4 := sq_step (p := 37590055514133754286524446080499713) (k := 3) (a := 256) (b := 65536) h3 (by decide)
  have h5 := sq_step (p := 37590055514133754286524446080499713) (k := 4) (a := 65536) (b := 4294967296) h4 (by decide)
  have h6 := sq_step (p := 37590055514133754286524446080499713) (k := 5) (a := 4294967296) (b := 18446744073709551616) h5 (by decide)
  have h7 := sq_step (p := 37590055514133754286524446080499713) (k := 6) (a := 18446744073709551616) (b := 17184406999719661755321511084809380) h6 (by decide)
  have h8 := sq_step (p := 37590055514133754286524446080499713) (k := 7) (a := 17184406999719661755321511084809380) (b := 33813868812760709496222565272778439) h7 (by decide)
  have h9 := sq_step (p := 37590055514133754286524446080499713) (k := 8) (a := 33813868812760709496222565272778439) (b := 2720424525854456000263575705033188) h8 (by decide)
  have h10 := sq_step (p := 37590055514133754286524446080499713) (k := 9) (a := 2720424525854456000263575705033188) (b := 35281900354631469724507162529124995) h9 (by decide)
  have h11 := sq_step (p := 37590055514133754286524446080499713) (k := 10) (a := 35281900354631469724507162529124995) (b := 7168422852765542804992854073801472) h10 (by decide)
  have h12 := sq_step (p := 37590055514133754286524446080499713) (k := 11) (a := 7168422852765542804992854073801472) (b := 1261318785571326256777487964852034) h11 (by decide)
  have h13 := sq_step (p := 37590055514133754286524446080499713) (k := 12) (a := 1261318785571326256777487964852034) (b := 2230333700614629722535985510663553) h12 (by decide)
  have h14 := sq_step (p := 37590055514133754286524446080499713) (k := 13) (a := 2230333700614629722535985510663553) (b := 10592642766246551293887240061561919) h13 (by decide)
  have h15 := sq_step (p := 37590055514133754286524446080499713) (k := 14) (a := 10592642766246551293887240061561919) (b := 17033430172537861606387587059918407) h14 (by decide)
  have h16 := sq_step (p := 37590055514133754286524446080499713) (k := 15) (a := 17033430172537861606387587059918407) (b := 5456307150096128012886335843745776) h15 (by decide)
  have h17 := sq_step (p := 37590055514133754286524446080499713) (k := 16) (a := 5456307150096128012886335843745776) (b := 24233620761838337248607024050852669) h16 (by decide)
  have h18 := sq_step (p := 37590055514133754286524446080499713) (k := 17) (a := 24233620761838337248607024050852669) (b := 1749356434540586322680518150010252) h17 (by decide)
  have h19 := sq_step (p := 37590055514133754286524446080499713) (k := 18) (a := 1749356434540586322680518150010252) (b := 37590055514133754286524446080499712) h18 (by decide)
  simpa using h19

/-- Any odd divisor of F_k divides n when v_2(n) = 2^k * t with t odd. -/
lemma fermat_dvd_n {n k t m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ht : Odd t) (ha : padicValNat 2 n = 2 ^ k * t)
    (hm_odd : m.Coprime 2) (hmF : m ∣ Nat.fermatNumber k) : m ∣ n := by
  have htpos : 0 < t := by
    obtain ⟨u, hu⟩ := ht
    omega
  have hapos : 0 < padicValNat 2 n := by
    rw [ha]
    exact Nat.mul_pos (by positivity) htpos
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have hmul : Nat.fermatNumber k ∣ 2 ^ padicValNat 2 n + 1 := by
    have h1 := ht.nat_add_dvd_pow_add_pow ((2 : ℕ) ^ 2 ^ k) 1
    rw [one_pow, ← pow_mul, ← ha] at h1
    exact h1
  exact component_divisor hn Nat.prime_two h2 hm_odd
    (by rw [Nat.factorization_def _ Nat.prime_two]; exact hmF.trans hmul)

/-- Every odd prime p != 5 dividing n with p % 3 = 2 must equal the unique repeated prime z. -/
lemma two_mod_three_eq_z {n z p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (huniq : ∀ q, q.Prime → q ≠ 2 → q ≠ z → ¬ q ^ 2 ∣ n)
    (h5 : 5 ∣ n) (h3sq : ¬ 3 ^ 2 ∣ n) (h5sq : ¬ 5 ^ 2 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hp3 : p % 3 = 2) (hpn : p ∣ n) :
    p = z := by
  by_contra hpz
  have h1 : n.factorization p % 2 ≠ 1 :=
    no_second_source hn hp hpn hp5 (by decide) h5 h5sq (by decide : (3 ^ 2 : ℕ).Coprime 2)
      (by decide) h3sq (d := 1) (by simp; omega)
  have hsq : p ^ 2 ∣ n := power_divides hn hp hpn (lift_power_of_two (by decide) (one_dvd _) h1)
  exact huniq p hp hp2 hpz hsq

/-- Two coprime odd 2-mod-3 divisors of F_k (neither divisible by 5) force two distinct
repeated odd primes, contradicting S = {z}. -/
lemma coprime_two_mod_three_obstruction {n k t z a b : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (huniq : ∀ q, q.Prime → q ≠ 2 → q ≠ z → ¬ q ^ 2 ∣ n)
    (h5 : 5 ∣ n) (h3sq : ¬ 3 ^ 2 ∣ n) (h5sq : ¬ 5 ^ 2 ∣ n)
    (ht : Odd t) (ha : padicValNat 2 n = 2 ^ k * t)
    (ha_odd : a.Coprime 2) (hb_odd : b.Coprime 2)
    (ha3 : a % 3 = 2) (hb3 : b % 3 = 2)
    (ha5 : ¬ 5 ∣ a) (hb5 : ¬ 5 ∣ b)
    (hcop : a.Coprime b)
    (haF : a ∣ Nat.fermatNumber k) (hbF : b ∣ Nat.fermatNumber k) : False := by
  obtain ⟨p, hpp, hpa, hp3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 a ha3
  obtain ⟨q, hqp, hqb, hq3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 b hb3
  have han : a ∣ n := fermat_dvd_n hn ht ha ha_odd haF
  have hbn : b ∣ n := fermat_dvd_n hn ht ha hb_odd hbF
  have hp2 : p ≠ 2 := by
    intro h
    subst h
    have : 2 ∣ Nat.gcd a 2 := Nat.dvd_gcd hpa (dvd_refl 2)
    rw [ha_odd.gcd_eq_one] at this
    exact (by decide : ¬ 2 ∣ 1) this
  have hq2 : q ≠ 2 := by
    intro h
    subst h
    have : 2 ∣ Nat.gcd b 2 := Nat.dvd_gcd hqb (dvd_refl 2)
    rw [hb_odd.gcd_eq_one] at this
    exact (by decide : ¬ 2 ∣ 1) this
  have hp5 : p ≠ 5 := fun h => ha5 (h ▸ hpa)
  have hq5 : q ≠ 5 := fun h => hb5 (h ▸ hqb)
  have hpz : p = z := two_mod_three_eq_z hn huniq h5 h3sq h5sq hpp hp2 hp5 hp3 (hpa.trans han)
  have hqz : q = z := two_mod_three_eq_z hn huniq h5 h3sq h5sq hqp hq2 hq5 hq3 (hqb.trans hbn)
  have hpq : p = q := hpz.trans hqz.symm
  subst hpq
  have hdvd : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hqb
  rw [hcop.gcd_eq_one] at hdvd
  exact hpp.ne_one (Nat.dvd_one.mp hdvd)

/-- A prime p | F_k with p % 3 = 1 whose successor p + 1 is divisible by a forbidden odd prime q
cannot be simple and cannot equal z (since z % 3 = 2). -/
lemma one_mod_three_forbidden_obstruction {n k t z p q : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (huniq : ∀ r, r.Prime → r ≠ 2 → r ≠ z → ¬ r ^ 2 ∣ n)
    (hz3 : z % 3 = 2)
    (ht : Odd t) (ha : padicValNat 2 n = 2 ^ k * t)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp_odd : p.Coprime 2) (hp3 : p % 3 = 1)
    (hpF : p ∣ Nat.fermatNumber k)
    (hq_odd : q.Coprime 2) (hqp : q ∣ p + 1) (hqn : ¬ q ∣ n) : False := by
  have hpn : p ∣ n := fermat_dvd_n hn ht ha hp_odd hpF
  have hpz : p ≠ z := by omega
  have hpsq : ¬ p ^ 2 ∣ n := huniq p hp hp2 hpz
  exact hqn (next_prime hn hp hpn hpsq hq_odd hqp)

/-- A prime p | F_k with p % 3 = 1, p != 19, and 5 | p + 1 forces p^2 | n (since 5 is already
supplied by 19 + 1), contradicting S = {z} with z % 3 = 2. -/
lemma one_mod_three_five_obstruction {n k t z p : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (huniq : ∀ r, r.Prime → r ≠ 2 → r ≠ z → ¬ r ^ 2 ∣ n)
    (hz3 : z % 3 = 2) (h19 : 19 ∣ n) (h19sq : ¬ 19 ^ 2 ∣ n) (h5sq : ¬ 5 ^ 2 ∣ n)
    (ht : Odd t) (ha : padicValNat 2 n = 2 ^ k * t)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp19 : p ≠ 19) (hp_odd : p.Coprime 2) (hp3 : p % 3 = 1)
    (hpF : p ∣ Nat.fermatNumber k) (h5p : 5 ∣ p + 1) : False := by
  have hpn : p ∣ n := fermat_dvd_n hn ht ha hp_odd hpF
  have hpz : p ≠ z := by omega
  have h1 : n.factorization p % 2 ≠ 1 :=
    no_second_five hn hp hpn hp19 h19 h19sq h5sq (d := 1) (by simpa using h5p)
  have hsq : p ^ 2 ∣ n := power_divides hn hp hpn (lift_power_of_two (by decide) (one_dvd _) h1)
  exact huniq p hp hp2 hpz hsq

/-- Exact six-prime residual Euler-product identity on the 607 branch. -/
lemma residual_euler_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n) (h607 : 607 ∣ n)
    (hsq : ∀ p ∈ ([3, 5, 7, 19, 31, 607] : List ℕ), ¬ p ^ 2 ∣ n) :
    (∏ p ∈ n.primeFactors \ {3, 5, 7, 19, 31, 607},
      (1 + 1 / ((p : ℚ) ^ n.factorization p))) = 131719 / 131072 := by
  obtain ⟨hpos, hprod_nat⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hprod_nat
  have hself_nat : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hpos.ne'
  have hfull : ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℚ) ^ n.factorization p)) = 2 := by
    have hterm : ∀ p ∈ n.primeFactors,
        (1 + 1 / ((p : ℚ) ^ n.factorization p)) =
          ((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
      intro p hp
      have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
      have hpow_ne : ((p : ℚ) ^ n.factorization p) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
    have hnum : (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ)) = (2 * n : ℚ) := by
      rw [← Nat.cast_prod, hprod_nat]
      push_cast
      rfl
    have hden : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = (n : ℚ) := by
      rw [← Nat.cast_prod, hself_nat]
    rw [hnum, hden]
    have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp
  let F : Finset ℕ := {3, 5, 7, 19, 31, 607}
  have hFsub : F ⊆ n.primeFactors := by
    intro p hp
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h3, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h7, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h19, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h31, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h607, hpos.ne'⟩
  have hfac1 (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) (hpsq : ¬ p ^ 2 ∣ n) :
      n.factorization p = 1 := by
    have hge := hp.factorization_pos_of_dvd hpos.ne' hpn
    have hlt := mt (hp.pow_dvd_iff_le_factorization hpos.ne').mpr hpsq
    omega
  have hf3 : n.factorization 3 = 1 := hfac1 3 (by norm_num) h3 (hsq 3 (by decide))
  have hf5 : n.factorization 5 = 1 := hfac1 5 (by norm_num) h5 (hsq 5 (by decide))
  have hf7 : n.factorization 7 = 1 := hfac1 7 (by norm_num) h7 (hsq 7 (by decide))
  have hf19 : n.factorization 19 = 1 := hfac1 19 (by norm_num) h19 (hsq 19 (by decide))
  have hf31 : n.factorization 31 = 1 := hfac1 31 (by norm_num) h31 (hsq 31 (by decide))
  have hf607 : n.factorization 607 = 1 := hfac1 607 (by norm_num) h607 (hsq 607 (by decide))
  have hFprod : ∏ p ∈ F, (1 + 1 / ((p : ℚ) ^ n.factorization p)) = 262144 / 131719 := by
    simp only [F, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.prod_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true,
      hf3, hf5, hf7, hf19, hf31, hf607]
    norm_num
  have hsplit := Finset.prod_sdiff (f := fun p : ℕ => (1 + 1 / ((p : ℚ) ^ n.factorization p))) hFsub
  rw [hfull, hFprod] at hsplit
  dsimp only [F] at hsplit
  linarith

lemma fac_one {n p : ℕ} (hn0 : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) (hpsq : ¬ p ^ 2 ∣ n) :
    n.factorization p = 1 := by
  have hge := hp.factorization_pos_of_dvd hn0 hpn
  have hlt := mt (hp.pow_dvd_iff_le_factorization hn0).mpr hpsq
  omega

set_option maxHeartbeats 4000000 in
/-- The Euler-product search excludes every configuration accepted by a checked certificate. -/
theorem search_n (Z : ℕ) (uni : Bool) (cert : Cert)
    (hchk : chk Z uni 30 cert 1 1 151 [7, 31, 607] = true) (hZ5 : 5 ≤ Z)
    (n z : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (huniq : ∀ p, p.Prime → p ≠ 2 → p ≠ z → ¬ p ^ 2 ∣ n)
    (hzp : z.Prime) (hz2100 : 2100 ≤ z) (hmode : (uni = true ∧ Z ≤ z) ∨ z = Z)
    (hzn : z ∣ n) (hzsq : z ^ 2 ∣ n)
    (h256 : 256 ∣ padicValNat 2 n) (hapos : padicValNat 2 n ≠ 0)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n) (h607 : 607 ∣ n)
    (hgap : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (hres : (∏ p ∈ n.primeFactors \ {3, 5, 7, 19, 31, 607},
      (1 + 1 / ((p : ℚ) ^ n.factorization p))) = 131719 / 131072) : False := by
  have hn0 : n ≠ 0 := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have hz2 : z ≠ 2 := by omega
  have hZz : Z ≤ z := by
    rcases hmode with h | h
    · exact h.2
    · omega
  have h3sq : ¬ 3 ^ 2 ∣ n := huniq 3 (by norm_num) (by decide) (by omega)
  have h5sq : ¬ 5 ^ 2 ∣ n := huniq 5 (by norm_num) (by decide) (by omega)
  have h19sq : ¬ 19 ^ 2 ∣ n := huniq 19 (by norm_num) (by decide) (by omega)
  have h607sq : ¬ 607 ^ 2 ∣ n := huniq 607 (by norm_num) (by decide) (by omega)
  have hodd : ∀ r, r.Prime → r ≠ 2 → Nat.Coprime r 2 :=
    fun r hr hr2 => (Nat.coprime_primes hr Nat.prime_two).mpr hr2
  have hQmem : ∀ q ∈ ((n.primeFactors \ {3, 5, 7, 19, 31, 607}).erase 2).erase z,
      q.Prime ∧ q ∣ n ∧ q ≠ 2 ∧ q ≠ z ∧ q ∉ ({3, 5, 7, 19, 31, 607} : Finset ℕ) := by
    intro q hq
    simp only [Finset.mem_erase, Finset.mem_sdiff, Nat.mem_primeFactors] at hq
    exact ⟨hq.2.2.1.1, hq.2.2.1.2.1, hq.2.1, hq.1, hq.2.2.2⟩
  have hQin : ∀ r, r.Prime → r ∣ n → r ≠ 2 → r ≠ z →
      r ∉ ({3, 5, 7, 19, 31, 607} : Finset ℕ) →
      r ∈ ((n.primeFactors \ {3, 5, 7, 19, 31, 607}).erase 2).erase z := by
    intro r hr hrn hr2 hrz hr6
    simp only [Finset.mem_erase, Finset.mem_sdiff, Nat.mem_primeFactors]
    exact ⟨hrz, hr2, ⟨hr, hrn, hn0⟩, hr6⟩
  set Q := ((n.primeFactors \ {3, 5, 7, 19, 31, 607}).erase 2).erase z with hQdef
  have hQsq : ∀ q ∈ Q, ¬ q ^ 2 ∣ n := fun q hq =>
    huniq q (hQmem q hq).1 (hQmem q hq).2.2.1 (hQmem q hq).2.2.2.1
  have hQf : ∀ q ∈ Q, n.factorization q = 1 := fun q hq =>
    fac_one hn0 (hQmem q hq).1 (hQmem q hq).2.1 (hQsq q hq)
  have hQ3 : ∀ q ∈ Q, q % 3 = 1 := by
    intro q hq
    obtain ⟨hqp, hqn, hq2, hqz, hq6⟩ := hQmem q hq
    have hq3 : q ≠ 3 := fun h => hq6 (by rw [h]; decide)
    have hq5 : q ≠ 5 := fun h => hq6 (by rw [h]; decide)
    have hmod : q % 3 ≠ 0 := by
      intro h
      have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h
      exact hq3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqp).mp h3q).symm
    by_contra h1
    have h2 : q % 3 = 2 := by omega
    exact hqz (two_mod_three_eq_z hn huniq h5 h3sq h5sq hqp hq2 hq5 h2 hqn)
  have hdiv : ∀ q ∈ Q, ∀ r, r.Prime → r ∣ q + 1 → r ≠ 2 → r ≠ z →
      r ∈ Q ∨ r ∈ ({3, 5, 7, 19, 31, 607} : Finset ℕ) := by
    intro q hq r hr hrd hr2 hrz
    have hrn : r ∣ n :=
      next_prime hn (hQmem q hq).1 (hQmem q hq).2.1 (hQsq q hq) (hodd r hr hr2) hrd
    by_cases hr6 : r ∈ ({3, 5, 7, 19, 31, 607} : Finset ℕ)
    · exact Or.inr hr6
    · exact Or.inl (hQin r hr hrn hr2 hrz hr6)
  have hsqf : ∀ q ∈ Q, ∀ r, r.Prime → r ≠ 2 → r ≠ z → ¬ r ^ 2 ∣ q + 1 := by
    intro q hq r hr hr2 hrz hrd
    have hc : Nat.Coprime (r ^ 2) 2 := Nat.Coprime.pow_left 2 (hodd r hr hr2)
    exact huniq r hr hr2 hrz (next_prime hn (hQmem q hq).1 (hQmem q hq).2.1 (hQsq q hq) hc hrd)
  have hPU : ∀ q ∈ Q, ∀ q' ∈ Q, ∀ r, r.Prime → r ≠ 2 → r ≠ z → r ∣ q + 1 → r ∣ q' + 1 →
      q = q' := by
    intro q hq q' hq' r hr hr2 hrz h1 h2
    by_contra hne
    have := no_second_source hn (hQmem q hq).1 (hQmem q hq).2.1 hne (hQmem q' hq').1
      (hQmem q' hq').2.1 (hQsq q' hq') (Nat.Coprime.pow_left 2 (hodd r hr hr2))
      (by rw [add_comm]; exact h2) (huniq r hr hr2 hrz) (d := 1) (by rw [pow_one]; exact h1)
    rw [hQf q hq] at this
    exact this (by norm_num)
  have hno5 : ∀ p ∈ Q, ¬ 5 ∣ p + 1 := by
    intro p hp h
    have hp19 : p ≠ 19 := fun e => (hQmem p hp).2.2.2.2 (by rw [e]; decide)
    have := no_second_five hn (hQmem p hp).1 (hQmem p hp).2.1 hp19 h19 h19sq h5sq (d := 1)
      (by rw [pow_one]; exact h)
    rw [hQf p hp] at this
    exact this (by norm_num)
  have hno19 : ∀ p ∈ Q, ¬ 19 ∣ p + 1 := by
    intro p hp h
    have hp607 : p ≠ 607 := fun e => (hQmem p hp).2.2.2.2 (by rw [e]; decide)
    have := no_second_source hn (hQmem p hp).1 (hQmem p hp).2.1 hp607 (by norm_num) h607 h607sq
      (s := 19) (by decide) (by norm_num) h19sq (d := 1) (by rw [pow_one]; exact h)
    rw [hQf p hp] at this
    exact this (by norm_num)
  have hQ151 : ∀ q ∈ Q, 151 < q := by
    intro q hq
    by_contra hle
    obtain ⟨hqp, hqn, hq2, hqz, hq6⟩ := hQmem q hq
    rcases hgap q hqp hqn (by omega) with h | h | h | h | h | h
    · exact hq2 h
    all_goals exact hq6 (by rw [h]; decide)
  -- the Euler product over Q
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors \ {3, 5, 7, 19, 31, 607} := by
    simp only [Finset.mem_sdiff, Nat.mem_primeFactors]
    exact ⟨⟨Nat.prime_two, dvd_of_one_le_padicValNat (Nat.one_le_iff_ne_zero.mpr hapos), hn0⟩, by decide⟩
  have hzmem : z ∈ (n.primeFactors \ {3, 5, 7, 19, 31, 607}).erase 2 := by
    simp only [Finset.mem_erase, Finset.mem_sdiff, Nat.mem_primeFactors, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨hz2, ⟨hzp, hzn, hn0⟩, by omega⟩
  rw [← Finset.mul_prod_erase _ _ h2mem, ← Finset.mul_prod_erase _ _ hzmem] at hres
  have hQprod : ∏ p ∈ Q, (1 + 1 / ((p : ℚ) ^ n.factorization p)) = ∏ q ∈ Q, (1 + 1 / (q : ℚ)) :=
    Finset.prod_congr rfl (fun q hq => by rw [hQf q hq, pow_one])
  rw [hQprod, hfac2] at hres
  have hw2 : 2 ≤ n.factorization z := (hzp.pow_dvd_iff_le_factorization hn0).mp hzsq
  have hv256 : 256 ≤ padicValNat 2 n := Nat.le_of_dvd (Nat.pos_of_ne_zero hapos) h256
  have hApos : 0 < ∏ q ∈ Q, (1 + 1 / (q : ℚ)) := Finset.prod_pos (fun q _ => by positivity)
  have ha1 : (0 : ℚ) < 1 / (2 : ℚ) ^ padicValNat 2 n := by positivity
  have hzpos : (0 : ℚ) < z := by exact_mod_cast hzp.pos
  have hb1 : (0 : ℚ) < 1 / (z : ℚ) ^ n.factorization z := by positivity
  have hup : ∏ q ∈ Q, (1 + 1 / (q : ℚ)) < 131719 / 131072 := by
    rw [← hres]
    nlinarith [mul_pos ha1 hApos, mul_pos hb1 hApos, mul_pos (mul_pos ha1 hb1) hApos]
  have hZpos : (0 : ℚ) < Z := by exact_mod_cast (by omega : 0 < Z)
  have ha' : 1 / (2 : ℚ) ^ padicValNat 2 n ≤ 1 / (2 : ℚ) ^ 256 := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) hv256
  have hb' : 1 / (z : ℚ) ^ n.factorization z ≤ 1 / (Z : ℚ) ^ 2 := by
    apply one_div_le_one_div_of_le (by positivity)
    have hzZ : (Z : ℚ) ≤ z := by exact_mod_cast hZz
    calc (Z : ℚ) ^ 2 ≤ (z : ℚ) ^ 2 := by gcongr
      _ ≤ (z : ℚ) ^ n.factorization z :=
        pow_le_pow_right₀ (by exact_mod_cast hzp.one_lt.le) hw2
  have hL : (lowN Z : ℚ) / (lowD Z) * ((1 + 1 / (2 : ℚ) ^ 256) * (1 + 1 / (Z : ℚ) ^ 2)) =
      131719 / 131072 := by
    unfold lowN lowD
    push_cast
    field_simp
    ring
  have hlow : (lowN Z : ℚ) / (lowD Z) ≤ ∏ q ∈ Q, (1 + 1 / (q : ℚ)) := by
    have hLpos : 0 ≤ (lowN Z : ℚ) / (lowD Z) := by positivity
    have hab : (1 + 1 / (2 : ℚ) ^ padicValNat 2 n) * (1 + 1 / (z : ℚ) ^ n.factorization z) ≤
        (1 + 1 / (2 : ℚ) ^ 256) * (1 + 1 / (Z : ℚ) ^ 2) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have key : (lowN Z : ℚ) / (lowD Z) *
        ((1 + 1 / (2 : ℚ) ^ padicValNat 2 n) * (1 + 1 / (z : ℚ) ^ n.factorization z)) ≤
        (∏ q ∈ Q, (1 + 1 / (q : ℚ))) *
        ((1 + 1 / (2 : ℚ) ^ padicValNat 2 n) * (1 + 1 / (z : ℚ) ^ n.factorization z)) := by
      calc _ ≤ (lowN Z : ℚ) / (lowD Z) * ((1 + 1 / (2 : ℚ) ^ 256) * (1 + 1 / (Z : ℚ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hab hLpos
        _ = 131719 / 131072 := hL
        _ = _ := by rw [← hres]; ring
    exact le_of_mul_le_mul_right key (by positivity)
  apply chk_sound Z uni z Q {3, 5, 7, 19, 31, 607} hzp hz2 hZ5 hmode
    (fun q hq => (hQmem q hq).1) hQ3 hdiv hsqf hPU hlow hup 30 cert 1 1 151 [7, 31, 607] hchk
    one_pos
  · have hemp : Q.filter (fun q => q ≤ 151) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro q hq
      have := hQ151 q hq
      omega
    rw [hemp, Finset.prod_empty]
    norm_num
  · exact le_rfl
  · intro s hs hs2 hsz hcase p hp hlp hsp
    rcases hcase with ⟨hsQ, hsle⟩ | hs6
    · have := hQ151 s hsQ
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs6
      rcases hs6 with h | h | h | h | h | h <;> subst h
      · have := hQ3 p hp
        omega
      · exact absurd hsp (hno5 p hp)
      · simp
      · exact absurd hsp (hno19 p hp)
      · simp
      · simp

theorem c14_0 : scanG (g14 F14) 1966080 10000 (65537 + 19660800000 * 0) = true := by
  decide +kernel

theorem c14_1 : scanG (g14 F14) 1966080 10000 (65537 + 19660800000 * 1) = true := by
  decide +kernel

theorem c14_2 : scanG (g14 F14) 1966080 10000 (65537 + 19660800000 * 2) = true := by
  decide +kernel

theorem c14_3 : scanG (g14 F14) 1966080 10000 (65537 + 19660800000 * 3) = true := by
  decide +kernel

theorem c14_4 : scanG (g14 F14) 1966080 10000 (65537 + 19660800000 * 4) = true := by
  decide +kernel

theorem c14_5 : scanG (g14 F14) 1966080 10000 (65537 + 19660800000 * 5) = true := by
  decide +kernel

theorem c14_6 : scanG (g14 F14) 1966080 10000 (65537 + 19660800000 * 6) = true := by
  decide +kernel

theorem c14_7 : scanG (g14 F14) 1966080 10000 (65537 + 19660800000 * 7) = true := by
  decide +kernel

theorem c14_8 : scanG (g14 F14) 1966080 10000 (65537 + 19660800000 * 8) = true := by
  decide +kernel

theorem c14_9 : scanG (g14 F14) 1966080 10000 (65537 + 19660800000 * 9) = true := by
  decide +kernel

theorem c14_10 : scanG (g14 F14) 1966080 10000 (65537 + 19660800000 * 10) = true := by
  decide +kernel

theorem c14_11 : scanG (g14 F14) 1966080 10000 (65537 + 19660800000 * 11) = true := by
  decide +kernel

theorem c14_12 : scanG (g14 F14) 1966080 10000 (65537 + 19660800000 * 12) = true := by
  decide +kernel

theorem c14_13 : scanG (g14 F14) 1966080 10000 (65537 + 19660800000 * 13) = true := by
  decide +kernel

theorem c14_14 : scanG (g14 F14) 1966080 10000 (65537 + 19660800000 * 14) = true := by
  decide +kernel

theorem c14_15 : scanG (g14 F14) 1966080 10000 (65537 + 19660800000 * 15) = true := by
  decide +kernel

theorem c14_16 : scanG (g14 F14) 1966080 10000 (65537 + 19660800000 * 16) = true := by
  decide +kernel

theorem c14_17 : scanG (g14 F14) 1966080 10000 (65537 + 19660800000 * 17) = true := by
  decide +kernel

theorem c14_18 : scanG (g14 F14) 1966080 10000 (65537 + 19660800000 * 18) = true := by
  decide +kernel

theorem c14_19 : scanG (g14 F14) 1966080 10000 (65537 + 19660800000 * 19) = true := by
  decide +kernel

theorem c14_20 : scanG (g14 F14) 1966080 10000 (65537 + 19660800000 * 20) = true := by
  decide +kernel

theorem c20_0 : scanG chk20 12582912 4000 (4194305 + 50331648000 * 0) = true := by
  decide +kernel

theorem c20_1 : scanG chk20 12582912 4000 (4194305 + 50331648000 * 1) = true := by
  decide +kernel

theorem c20_2 : scanG chk20 12582912 4000 (4194305 + 50331648000 * 2) = true := by
  decide +kernel

theorem c20_3 : scanG chk20 12582912 4000 (4194305 + 50331648000 * 3) = true := by
  decide +kernel

theorem c20_4 : scanG chk20 12582912 4000 (4194305 + 50331648000 * 4) = true := by
  decide +kernel

theorem c20_5 : scanG chk20 12582912 4000 (4194305 + 50331648000 * 5) = true := by
  decide +kernel

theorem c20_6 : scanG chk20 12582912 4000 (4194305 + 50331648000 * 6) = true := by
  decide +kernel

theorem c20_7 : scanG chk20 12582912 4000 (4194305 + 50331648000 * 7) = true := by
  decide +kernel

def certU : Cert :=
  .node 2020 [.comp 7, .node 2047 [.comp 23, .comp 5], .comp 13, .node 2047 [.comp 23, .comp 7, .node 2837 [.comp 23, .comp 5, .comp 7]], .node 18308 [.comp 7, .comp 23, .node 32767 [.comp 7, .node 38903 [.comp 7, .comp 181, .comp 17, .node 51897 [.comp 7, .comp 5, .comp 181, .comp 17], .node 37634 []], .comp 17, .node 36650 [.comp 7, .comp 17], .comp 59, .comp 5], .comp 5, .prune, .comp 5, .prune, .comp 5, .comp 13, .prune, .node 43888 [.node 132428 [.comp 7, .node 177182 [], .node 740066 [.comp 7, .node 1965495 [.node 2902685 [.comp 7, .node 3773080 [.comp 7, .comp 5, .comp 233, .node 4194303 [.comp 7, .comp 5, .comp 5, .node 4194303 [], .comp 233], .comp 5, .node 3823763 [.comp 7, .comp 13, .comp 5, .comp 233], .comp 5, .comp 13], .comp 13, .comp 233, .node 3175192 [.comp 7, .comp 233], .comp 5, .node 2663382 [.comp 7, .comp 233], .comp 5, .comp 13], .comp 11, .comp 13, .comp 19, .comp 5, .comp 13, .comp 5, .node 1769282 [], .comp 11, .comp 5, .comp 11, .comp 13], .node 1048575 [.node 1048575 []], .comp 181, .comp 7, .comp 19, .comp 5, .node 1653001 [.prune, .node 2573336 [.comp 7, .node 3410258 [.comp 7, .comp 5, .comp 233, .comp 5, .comp 5, .comp 13], .comp 211, .comp 233, .comp 5, .comp 5, .comp 13], .comp 5, .comp 211, .comp 7, .comp 19, .comp 13, .comp 11, .comp 5, .comp 11, .comp 13], .comp 5, .comp 17, .comp 5, .comp 13, .prune, .comp 5, .comp 11, .comp 11], .comp 7, .comp 5, .node 134363 [.node 204108 []], .comp 17, .comp 5, .node 483221 [.comp 7, .node 784875 [.node 1048575 [.node 1048575 [], .comp 13, .comp 5, .node 1048575 [.node 1048575 [], .comp 13]], .comp 11, .node 1217651 [.node 1903196 [.node 2097151 [.comp 7, .comp 5, .comp 89, .node 2097151 [.comp 7, .comp 5], .comp 5, .node 1836309 []], .comp 89, .comp 13, .node 2097151 [.comp 7, .node 2097151 [.comp 7], .node 2242408 [.comp 7, .comp 5, .node 2273969 [.comp 7, .comp 5], .comp 89, .node 2290057 [.comp 7, .comp 5, .node 2344040 [.comp 7, .comp 5]], .comp 5, .node 2097151 [.comp 7, .comp 5, .node 2097151 [.comp 7, .comp 5]]], .comp 89, .comp 13, .node 2097151 [.comp 7, .node 2097151 [.comp 7]], .comp 5, .node 1836437 []], .comp 5, .node 1769282 []], .comp 5, .comp 11, .comp 13, .node 2097151 [.node 3484638 [.comp 7, .node 4194303 [.comp 7, .comp 5, .comp 13, .comp 89, .node 4194303 [], .node 4849457 [.comp 7, .comp 5, .comp 5, .comp 13, .node 5005850 [.comp 5]], .comp 5, .node 4194303 [.comp 7, .comp 13, .comp 5, .comp 13, .node 4194303 []]], .comp 13, .comp 89, .comp 13, .node 4065946 [.comp 7, .comp 5, .comp 13], .comp 5, .node 3458288 [.comp 7, .comp 13]], .comp 7, .node 2904067 [.node 5961450 [.comp 7, .node 9247308 [.comp 7, .comp 47, .comp 5, .comp 7, .comp 41, .comp 89, .comp 5, .node 11328722 [.comp 47, .comp 7, .comp 7, .comp 5, .comp 5, .comp 17, .node 10300598 [.comp 47, .comp 7, .comp 7]], .node 14900693 [.comp 7, .comp 47, .comp 5, .comp 5, .comp 7, .comp 41, .comp 5, .node 17489638 [.comp 47, .comp 7, .node 17760894 [.comp 1447], .comp 7, .comp 1447, .comp 5, .comp 17], .comp 17], .comp 5, .comp 5, .comp 17, .node 13652367 [.comp 7, .comp 47, .comp 13, .comp 5, .comp 7, .comp 41, .comp 5, .node 16777215 [.comp 47, .comp 7, .node 16950509 [.comp 1447], .comp 7, .comp 1447, .comp 5]], .node 8388607 [.comp 47, .comp 7]], .comp 5, .comp 17, .comp 41, .comp 89, .comp 5, .comp 13, .node 6510027 [.comp 5, .comp 5], .node 7891675 [.comp 7, .comp 5, .comp 5, .comp 41, .comp 5, .node 8388607 [.comp 47, .comp 7, .comp 5, .comp 5, .comp 17], .comp 17], .comp 5, .node 6907357 [.comp 7, .comp 13, .comp 5, .comp 41, .comp 5, .node 8239856 [.comp 5, .comp 5]]], .comp 7, .comp 17, .comp 89, .comp 13, .node 3253673 [.comp 7], .comp 5, .node 2593985 [.comp 7]], .comp 13, .comp 5, .comp 89, .comp 11, .comp 13, .comp 5, .node 2097151 [.comp 7, .comp 13], .comp 13, .comp 5, .node 1836570 []], .node 1268844 [.comp 89, .comp 13], .comp 5, .comp 13], .comp 5, .node 1048575 [.node 1344432 [.node 1424837 [], .comp 13, .comp 5], .node 1120390 [.node 1709862 [.node 1956657 [.comp 5, .node 1769282 []], .comp 17, .comp 13, .comp 5], .comp 17, .comp 13, .comp 5], .comp 11, .comp 13, .comp 5, .comp 5, .comp 13], .comp 5, .comp 13], .comp 5, .node 574110 [.node 790521 [], .comp 5, .node 790558 [.node 1048575 [.node 1048575 []], .node 951739 [.node 1217753 [.node 1268937 [.comp 89], .comp 17]], .comp 5, .comp 5, .comp 13], .comp 5, .comp 13], .comp 7, .node 524287 [.node 627923 [.comp 5], .node 524287 [.node 672251 [.comp 5]], .comp 5, .comp 13], .comp 5, .node 640370 [.node 1476952 [.node 2097151 [.comp 7, .node 2467435 [.comp 7, .comp 5, .comp 5], .comp 13, .comp 211, .comp 5, .node 2467493 [.comp 7, .node 2557909 [.comp 7, .comp 11], .node 3069400 [.comp 7, .comp 5, .node 3383218 [.comp 7, .comp 5, .comp 11], .comp 11, .comp 5], .comp 13, .comp 5], .comp 5], .comp 11, .comp 13, .comp 5, .comp 211, .node 5664041 [.node 43572044 [.comp 7, .comp 47, .comp 31, .prune, .comp 5, .node 55606738 [.comp 31, .comp 5, .comp 7, .comp 5], .comp 89, .comp 5, .comp 7, .comp 13, .node 146898596 [.comp 47, .comp 31, .comp 7, .comp 7, .node 231274268 [.comp 31, .comp 7, .comp 17, .comp 5, .comp 5, .comp 5, .comp 11, .node 268435455 [.comp 7, .comp 5, .comp 5, .comp 7, .node 268435455 [.comp 5, .comp 7, .comp 7], .comp 7], .comp 23, .comp 59, .comp 3041, .comp 5], .comp 229, .comp 5, .node 406300027 [.comp 31, .comp 7, .comp 5, .comp 19, .node 2147483647 [.comp 31, .comp 7, .comp 233, .node 2255553193 [], .comp 17, .comp 5, .node 2255556312 [.node 2734187310 [.comp 5], .comp 5, .comp 17, .comp 5, .comp 5, .comp 13, .node 2263298575 [.node 2867788557 [.comp 7], .comp 7, .comp 5, .comp 17, .comp 5]], .comp 5, .comp 19, .comp 5, .comp 17, .comp 5, .comp 37, .comp 5, .comp 5, .node 4294967295 [.comp 233, .node 5821049545 [.comp 9241, .comp 5, .node 5963444170 [], .comp 33601, .comp 5, .comp 19379, .comp 13], .comp 5, .comp 4021, .comp 5, .node 6187493670 [.node 8589934591 [.comp 7, .comp 9241, .comp 17, .comp 5, .comp 5, .node 9134083651 [.comp 7, .comp 17, .comp 5, .comp 5, .comp 5, .comp 7], .comp 33601, .comp 5, .comp 5, .comp 7, .comp 19379, .comp 13], .comp 5, .comp 4021, .comp 17, .comp 5, .node 6465832189 [], .comp 33601, .comp 5, .comp 13, .node 8589934591 [.node 14912389287 [.comp 7, .comp 9241, .comp 7, .comp 5, .comp 17, .comp 5, .comp 5, .comp 33601], .comp 7, .comp 7, .comp 5, .comp 17, .comp 4021, .comp 5, .comp 17, .comp 5, .comp 33601], .comp 19379, .comp 13], .comp 5, .comp 5, .comp 17, .comp 37, .comp 5, .comp 7, .comp 19, .comp 33601, .comp 5, .comp 5, .comp 13, .comp 31, .node 5079079756 [.node 7982973332 [.comp 9241, .comp 7, .comp 5, .comp 33601], .comp 7, .comp 4021, .comp 5, .comp 17, .comp 33601], .comp 5, .comp 13], .comp 5, .comp 11, .comp 7, .comp 19, .comp 5, .prune, .comp 5, .comp 13, .comp 23, .comp 31, .node 2147483647 [.node 2263294807 [.comp 7], .comp 17, .comp 5], .comp 59, .comp 3041, .comp 7, .comp 5, .node 4294967295 [.comp 233, .node 6077683017 [.comp 9241, .comp 5, .node 6322583096 [], .node 6695102746 [.comp 9241, .comp 5, .node 7267280362 []]], .comp 5, .comp 47, .comp 5, .node 6627924279 [.node 9404850500 [.comp 7, .comp 9241, .comp 17, .comp 5, .comp 5, .node 11115896604 [.comp 7, .comp 5, .comp 17, .comp 5, .comp 5], .node 11588228983 [.comp 7, .comp 5, .comp 9241, .comp 17, .comp 5, .comp 5, .node 14300504041 [.comp 7, .comp 5, .comp 5, .comp 17, .comp 5, .comp 5]]], .comp 5, .comp 47, .comp 17, .comp 5, .node 7168693904 [], .node 7782400851 [.comp 5, .node 8589934591 [.comp 7, .comp 5, .comp 17, .comp 5, .comp 5]]], .comp 5, .comp 5, .comp 17, .comp 37, .comp 5, .prune, .comp 5, .node 4294967295 [.comp 5]], .comp 5], .comp 229, .comp 7, .comp 5, .comp 37, .comp 5, .node 457835560 [.comp 37, .comp 7, .comp 31], .comp 11, .comp 7, .comp 5, .node 536870911 [.comp 7, .comp 233, .comp 5, .comp 19, .comp 5, .comp 229, .comp 7, .comp 37, .node 575249288 [.comp 233, .comp 5, .comp 5, .comp 7, .comp 37, .comp 7], .comp 7], .comp 23, .comp 31, .comp 59, .comp 3041, .comp 5, .node 381303773 [.comp 37, .node 451544528 [.comp 37]]], .comp 5, .comp 5, .comp 7, .comp 5, .node 434842274 [.comp 31, .comp 7, .comp 5, .comp 2239, .node 2782341800 [.comp 31, .comp 7, .comp 233, .node 3548625378 [.comp 5], .comp 17, .comp 5, .node 3548633097 [.node 4294967295 [.comp 9241, .comp 59, .comp 33601, .comp 5, .comp 107, .comp 13], .comp 5, .node 4132285138 [.node 4826294525 [.comp 9241, .comp 5, .comp 59, .comp 33601, .comp 5, .comp 107, .comp 19379, .comp 13], .comp 5, .comp 5, .comp 107, .comp 13], .comp 5, .comp 5, .comp 5, .comp 13, .node 4032715828 [.node 4839258994 [.comp 9241, .comp 7, .comp 59, .comp 33601], .comp 7, .comp 5, .node 4294967295 [.node 6003269134 [.comp 9241, .comp 5, .comp 7, .comp 59, .comp 33601], .comp 5, .comp 7, .comp 5, .comp 59, .comp 33601]]], .comp 2239, .comp 5, .node 2983918058 [.node 4132272579 [.comp 5, .comp 107, .comp 13], .comp 5], .comp 5, .comp 7, .comp 5, .comp 5, .comp 37, .comp 5, .comp 11, .comp 7, .comp 19, .comp 5, .prune, .comp 5, .comp 13, .comp 13, .comp 113, .comp 23, .comp 31, .node 2931649971 [.node 4032703867 [.comp 7], .comp 7, .node 3266061708 [.node 4294967295 [.comp 9241, .comp 5, .comp 7, .comp 5, .comp 59, .comp 33601], .comp 7]], .comp 5, .node 13618095866 [.comp 233, .node 31163077280 [.comp 7, .comp 9241, .comp 5, .comp 5, .comp 7, .comp 5, .comp 17, .comp 5, .comp 59, .comp 5, .node 48607309550 [.comp 7, .comp 31, .comp 5, .comp 281, .comp 5, .comp 5, .comp 7, .comp 17, .comp 5, .comp 7, .comp 5], .comp 5], .comp 7, .comp 5, .comp 47, .comp 5, .comp 5, .node 350363241654 [.prune, .comp 7, .comp 31, .comp 223, .comp 5, .comp 17, .comp 5, .comp 7, .comp 47, .comp 5, .comp 7, .comp 5, .prune, .comp 5, .comp 7, .comp 5, .comp 5, .comp 59, .comp 5, .comp 20897, .comp 5, .comp 5, .prune, .comp 5, .comp 7, .comp 5, .comp 7], .comp 5, .comp 5, .node 27032523665 [.node 704191385180 [.comp 7, .comp 31, .comp 223, .comp 7, .comp 9241, .comp 5, .comp 17, .comp 5, .comp 5, .comp 11, .comp 5, .comp 13, .comp 5, .comp 7, .comp 5, .node 777364535957 [.comp 7, .comp 11], .comp 5, .comp 17, .comp 5, .comp 79, .comp 59, .comp 5, .comp 20897, .comp 5, .prune, .comp 5, .comp 7, .comp 5, .comp 7, .comp 11], .comp 7, .comp 5, .comp 11, .comp 5, .comp 5, .comp 17, .comp 59, .comp 5, .node 43153645981 [.comp 7, .comp 31, .comp 5, .comp 281, .comp 11, .comp 5, .comp 7, .comp 17, .comp 5], .comp 5], .comp 5, .comp 7, .comp 5, .comp 59, .comp 37, .comp 5, .node 17179869183 [.comp 7, .comp 5, .comp 5, .comp 17, .comp 5, .comp 5]], .comp 5], .comp 229, .prune, .comp 5, .comp 7, .comp 7, .comp 5, .comp 37, .comp 1531, .comp 11, .comp 7, .comp 5, .node 536870911 [.comp 7, .comp 233, .comp 5, .comp 2239, .comp 5, .comp 229, .comp 7, .comp 7, .comp 37, .comp 7], .comp 13, .comp 23, .comp 31, .comp 5, .node 420123146 [.comp 7, .comp 37]], .comp 5, .comp 1531, .comp 11, .comp 17, .comp 5, .node 154840136 [.comp 7, .comp 229], .comp 23, .comp 59, .comp 37, .comp 5], .comp 71, .comp 211, .comp 5, .node 56110799 [.comp 31, .comp 5, .node 67108863 [.comp 31, .comp 5, .comp 5, .comp 7, .node 67108863 [], .comp 11, .comp 5, .comp 5, .comp 5], .comp 7, .comp 71, .comp 1531, .comp 5], .prune, .comp 7, .comp 1531, .comp 5, .comp 17, .comp 5, .comp 5, .comp 37], .comp 7, .comp 5, .comp 89, .comp 5, .comp 11, .comp 13, .node 6207888 [.comp 5], .comp 5, .comp 211, .comp 5, .prune, .node 9522437 [.comp 7, .comp 47, .node 16777215 [.comp 7, .comp 47, .comp 5, .comp 7, .comp 5, .node 22024288 [.comp 47, .comp 7, .comp 7, .comp 5, .comp 7, .node 24172293 [.comp 7, .comp 7], .comp 17], .comp 71, .comp 5, .node 16777215 [.comp 7, .comp 71], .comp 17], .comp 5, .comp 89, .comp 5, .comp 13, .node 12319355 [.comp 47, .comp 7, .comp 5, .comp 5, .comp 17], .comp 5, .comp 5, .comp 17], .comp 7, .comp 13, .comp 5, .comp 5], .comp 5, .node 2558064 [.node 4841261 [.comp 7, .node 7868768 [.comp 7, .comp 5, .comp 13, .node 8388607 [.comp 47, .comp 7, .comp 7, .comp 137, .comp 17], .comp 5, .comp 11, .comp 5, .comp 17], .comp 5, .comp 13, .comp 13, .node 4995374 [.comp 5], .comp 211, .comp 5, .comp 5, .comp 11, .comp 5], .comp 7, .node 4194303 [.node 14823582 [.comp 7, .comp 47, .node 151206341 [.comp 7, .comp 47, .comp 31, .comp 7, .comp 5, .comp 7, .comp 5, .comp 13, .comp 41, .comp 1447, .comp 29, .prune, .comp 71, .node 186160586 [.comp 7, .comp 31, .comp 13, .comp 5, .node 211174465 [.comp 7, .comp 31, .comp 13, .comp 5], .comp 7], .comp 5, .node 474890935 [.comp 31, .comp 7, .comp 5, .comp 2239, .comp 5, .comp 13, .comp 1447, .comp 29, .comp 17, .comp 71, .node 851488052 [.comp 7, .comp 233, .comp 31, .node 964538136 [.comp 233, .comp 5, .node 1073741823 [.comp 29, .comp 43, .comp 13], .comp 13, .node 887545263 []], .comp 2239, .comp 5, .comp 13, .comp 5, .comp 17, .comp 5, .node 913195418 [], .node 1621076713 [.comp 7, .comp 233, .comp 5, .comp 17, .comp 31, .node 2147483647 [.comp 233, .node 2166132216 [], .comp 29, .comp 17, .node 2147483647 [.node 2184258437 [], .node 2147483647 [.node 2193651381 []]], .comp 5, .node 2147483647 [.node 2169902119 []], .comp 43, .node 2449008403 [.node 3023721261 [], .comp 5, .comp 29, .comp 17, .node 2539149148 [.node 3325568614 [], .node 2660457248 [.node 3854159891 [.comp 5]]], .node 2519769409 [.node 3292403774 []], .comp 43]], .comp 2239, .comp 5, .comp 13, .comp 5, .comp 17, .comp 43, .comp 5, .node 2057867520 [.comp 5, .comp 17, .comp 43]], .comp 5, .comp 17, .comp 5, .comp 7, .node 762955651 []], .comp 11, .comp 2693, .comp 5, .comp 5, .node 587052059 [.comp 7, .comp 233, .comp 5, .comp 2239, .comp 5, .comp 13, .comp 5, .comp 17, .comp 11, .comp 5], .comp 5, .comp 17, .comp 5, .comp 5, .comp 11, .comp 97, .comp 7], .comp 5, .comp 11, .comp 5, .comp 2693, .comp 5, .comp 17, .comp 5, .node 160628416 [.comp 7, .comp 13, .comp 5], .comp 5, .comp 59, .prune, .comp 97, .comp 7], .comp 5, .comp 17, .comp 41, .comp 13, .node 17383499 [.comp 47, .comp 7, .comp 5, .node 17510060 [], .comp 1447, .node 17629749 [.node 17856604 [], .comp 1447], .comp 5, .comp 17, .node 17395183 [.node 17412739 [], .node 17556864 [.node 17635429 []], .comp 1447, .node 17707537 [.node 17838720 [], .node 18041016 [.node 18421510 []], .comp 1447]]], .comp 211, .comp 5, .comp 5, .comp 11, .comp 5, .comp 5, .comp 17, .node 13825406 []], .comp 7, .comp 17, .comp 41, .comp 13, .node 4194303 [], .comp 211, .comp 5, .comp 5, .comp 11, .comp 5], .comp 13, .comp 11, .comp 13, .comp 211, .comp 5, .comp 11, .comp 13, .comp 5], .node 1645035 [.comp 13], .comp 13], .node 921864 [.comp 5], .comp 5, .node 1048575 [.node 1650959 [.node 1927836 [.comp 89, .comp 5], .comp 89, .comp 211, .node 1927942 [.node 2097151 [.comp 7, .comp 5, .node 2097151 [.comp 7, .comp 5], .comp 89, .comp 5], .comp 89, .comp 5]], .comp 5, .comp 5, .comp 211, .node 1928052 [.node 3129313 [.comp 7, .node 4194303 [.comp 7, .comp 5, .comp 13, .comp 89, .comp 5, .comp 5], .comp 13, .comp 89, .comp 211, .comp 5], .node 2503638 [.node 5666248 [.comp 7, .node 9527637 [.comp 7, .comp 47, .comp 5, .comp 7, .comp 41, .comp 89, .comp 5, .comp 5, .comp 5, .comp 17], .comp 5, .comp 17, .comp 41, .comp 89, .comp 5, .comp 211, .comp 5, .comp 5], .comp 7, .comp 17, .comp 89, .comp 211, .comp 5], .comp 5, .comp 89, .comp 211, .comp 13, .comp 5], .node 1048575 [], .comp 13], .comp 5, .node 921913 [.node 1152391 [.node 1181640 [], .comp 211, .comp 5], .node 1048575 [.node 1477102 [.node 1645190 [], .comp 17, .comp 211, .comp 5], .comp 17, .comp 211, .comp 5], .comp 5, .comp 13], .comp 13], .comp 17, .comp 5, .comp 13], .comp 5], .comp 7, .node 131071 [.prune, .comp 7, .node 145697 [], .comp 5, .node 147481 [.node 235996 [], .comp 5, .comp 5, .comp 5], .comp 17, .comp 5, .node 476736 [.comp 7, .node 912111 [.node 1140138 [.node 1165584 [], .comp 13, .comp 5, .node 1176256 [.node 1226019 [], .comp 13]], .comp 11, .node 1885670 [.node 3040578 [.comp 7, .node 4194303 [.comp 7, .comp 5, .comp 89, .node 4194303 [], .comp 5, .comp 5, .comp 11], .comp 89, .comp 13, .node 4194303 [.comp 7, .comp 5, .node 5472861 [.comp 7, .comp 5, .comp 5, .comp 89, .comp 5, .node 5924360 [.comp 5], .comp 5], .comp 5, .comp 89, .comp 13, .node 4194303 [.comp 5], .comp 5], .comp 5], .comp 5, .comp 89, .comp 11, .comp 13, .comp 5, .node 2097151 [.comp 7, .comp 5, .comp 89, .comp 13, .comp 5], .comp 13, .comp 5], .comp 5, .comp 5, .comp 13], .comp 5, .node 602132 [.node 975627 [], .comp 5, .comp 5, .comp 13], .node 2097151 [.prune, .node 4194303 [.comp 7, .node 7142645 [.comp 7, .comp 5, .comp 5, .comp 11, .comp 5], .comp 5, .comp 5, .comp 5, .comp 11, .comp 5], .comp 7, .comp 5, .comp 7, .comp 5, .prune, .comp 5, .comp 5, .comp 13, .comp 5], .comp 5, .comp 17, .comp 5, .comp 13], .comp 5], .comp 5, .comp 5, .comp 17, .comp 5, .node 65535 [.comp 7, .comp 5, .comp 5, .comp 17]], .comp 59, .comp 5], .comp 5, .node 2438 [.comp 7, .comp 23, .comp 5, .node 4095 [.comp 23, .comp 5, .node 4095 []]], .comp 5]

def certE : Cert :=
  .node 2020 [.comp 7, .node 2047 [.comp 23, .comp 5], .comp 13, .node 2047 [.comp 23, .comp 7, .node 2837 [.comp 23, .comp 5, .comp 7]], .node 18309 [.comp 7, .comp 23, .node 32767 [.comp 7, .node 38908 [.comp 7, .comp 181, .comp 17, .node 51905 [.comp 7, .comp 5, .comp 181, .comp 17], .node 37634 []], .comp 17, .node 36655 [.comp 7, .comp 17], .comp 59, .comp 5], .comp 5, .prune, .comp 5, .prune, .comp 5, .comp 13, .prune, .node 43896 [.node 132480 [.comp 7, .node 177275 [], .node 741701 [.comp 7, .node 1974744 [.node 2919516 [.comp 7, .node 3801566 [.comp 7, .comp 5, .comp 233, .node 4194303 [.comp 7, .comp 5, .comp 5, .node 4194303 [], .comp 233], .comp 5, .node 3858929 [.comp 7, .comp 13, .comp 5, .comp 233], .comp 5, .comp 13], .comp 13, .comp 233, .node 3199402 [.comp 7, .comp 233], .comp 5, .node 2684683 [.comp 7, .comp 233], .comp 5, .comp 13], .comp 11, .comp 13, .comp 19, .comp 5, .comp 13, .comp 5, .node 1769282 [], .comp 11, .comp 5, .comp 11, .comp 13], .node 1048575 [.node 1048575 []], .comp 181, .comp 7, .comp 19, .comp 5, .node 1661181 [.prune, .node 2589215 [.comp 7, .node 3438201 [.comp 7, .comp 5, .comp 233, .comp 5, .comp 5, .comp 13], .comp 211, .comp 233, .comp 5, .comp 5, .comp 13], .comp 5, .comp 211, .comp 7, .comp 19, .comp 13, .comp 11, .comp 5, .comp 11, .comp 13], .comp 5, .comp 17, .comp 5, .comp 13, .prune, .comp 5, .comp 11, .comp 11], .comp 7, .comp 5, .node 134435 [.node 204274 []], .comp 17, .comp 5, .node 483917 [.comp 7, .node 786346 [.node 1048575 [.node 1048575 [], .comp 13, .comp 5, .node 1048575 [.node 1048575 [], .comp 13]], .comp 11, .node 1221195 [.node 1910417 [.node 2097151 [.comp 7, .comp 5, .comp 89, .node 2097151 [.comp 7, .comp 5], .comp 5, .node 1849801 []], .comp 89, .comp 13, .node 2097151 [.comp 7, .node 2097151 [.comp 7], .node 2252439 [.comp 7, .comp 5, .node 2286360 [.comp 7, .comp 5], .comp 89, .node 2302624 [.comp 7, .comp 5, .node 2360524 [.comp 7, .comp 5]], .comp 5, .node 2097151 [.comp 7, .comp 5, .node 2097151 [.comp 7, .comp 5]]], .comp 89, .comp 13, .node 2097151 [.comp 7, .node 2097151 [.comp 7]], .comp 5, .node 1849931 []], .comp 5, .node 1769282 []], .comp 5, .comp 11, .comp 13, .node 2097151 [.node 3508921 [.comp 7, .node 4194303 [.comp 7, .comp 5, .comp 13, .comp 89, .node 4194303 [], .node 4896616 [.comp 7, .comp 5, .comp 5, .comp 13, .node 5066290 [.comp 5]], .comp 5, .node 4205543 [.comp 7, .comp 13, .comp 5, .comp 13, .node 4208371 []]], .comp 13, .comp 89, .comp 13, .node 4099045 [.comp 7, .comp 5, .comp 13], .comp 5, .node 3494286 [.comp 7, .comp 13]], .comp 7, .node 2924306 [.node 6032876 [.comp 7, .node 9420313 [.comp 7, .comp 47, .comp 5, .comp 7, .comp 41, .comp 89, .comp 5, .node 11589471 [.comp 47, .comp 7, .comp 7, .comp 5, .comp 5, .comp 17, .node 10626681 [.comp 47, .comp 7, .comp 7]], .node 15355090 [.comp 7, .comp 47, .comp 5, .comp 5, .comp 7, .comp 41, .comp 5, .node 18118986 [.comp 47, .comp 7, .node 18545896 [.comp 1447], .comp 7, .comp 1447, .comp 5, .comp 17], .comp 17], .comp 5, .comp 5, .comp 17, .node 14111501 [.comp 7, .comp 47, .comp 13, .comp 5, .comp 7, .comp 41, .comp 5, .node 16965522 [.comp 47, .comp 7, .node 17851948 [.comp 1447], .comp 7, .comp 1447, .comp 5]], .node 8388607 [.comp 47, .comp 7]], .comp 5, .comp 17, .comp 41, .comp 89, .comp 5, .comp 13, .node 6612619 [.comp 5, .comp 5], .node 8017329 [.comp 7, .comp 5, .comp 5, .comp 41, .comp 5, .node 8388607 [.comp 47, .comp 7, .comp 5, .comp 5, .comp 17], .comp 17], .comp 5, .node 7022966 [.comp 7, .comp 13, .comp 5, .comp 41, .comp 5, .node 8388607 [.comp 47, .comp 7, .comp 5, .comp 5]]], .comp 7, .comp 17, .comp 89, .comp 13, .node 3285519 [.comp 7], .comp 5, .node 2620990 [.comp 7]], .comp 13, .comp 5, .comp 89, .comp 11, .comp 13, .comp 5, .node 2097151 [.comp 7, .comp 13], .comp 13, .comp 5, .node 1850066 []], .node 1273659 [.comp 89, .comp 13], .comp 5, .comp 13], .comp 5, .node 1048575 [.node 1348031 [.node 1429691 [], .comp 13, .comp 5], .node 1123390 [.node 1715688 [.node 1965824 [.comp 5, .node 1769282 []], .comp 17, .comp 13, .comp 5], .comp 17, .comp 13, .comp 5], .comp 11, .comp 13, .comp 5, .comp 5, .comp 13], .comp 5, .comp 13], .comp 5, .node 575094 [.node 792387 [], .comp 5, .node 792424 [.node 1048575 [.node 1048575 []], .node 955351 [.node 1221297 [.node 1273752 [.comp 89], .comp 17]], .comp 5, .comp 5, .comp 13], .comp 5, .comp 13], .comp 7, .node 524287 [.node 629099 [.comp 5], .node 524287 [.node 674051 [.comp 5]], .comp 5, .comp 13], .comp 5, .node 641594 [.node 1482169 [.node 2097151 [.comp 7, .node 2479586 [.comp 7, .comp 5, .comp 5], .comp 13, .comp 211, .comp 5, .node 2479644 [.comp 7, .node 2573598 [.comp 7, .comp 11], .node 3088226 [.comp 7, .comp 5, .node 3410718 [.comp 7, .comp 5, .comp 11], .comp 11, .comp 5], .comp 13, .comp 5], .comp 5], .comp 11, .comp 13, .comp 5, .comp 211, .node 5741543 [.node 47699666 [.comp 7, .comp 47, .comp 31, .prune, .comp 5, .node 62509986 [.comp 31, .comp 5, .comp 7, .comp 5, .comp 5, .comp 59, .comp 5], .comp 89, .comp 5, .comp 7, .comp 13, .node 207407396 [.comp 47, .comp 31, .comp 7, .comp 7, .node 335544321 [.comp 31, .comp 7, .comp 17, .comp 5, .comp 5, .comp 7, .comp 5, .comp 37, .comp 5, .node 335544321 [.comp 5, .comp 7, .comp 37, .comp 7, .comp 31], .comp 11, .comp 7, .node 335544321 [.comp 7, .comp 5, .comp 5, .comp 7, .comp 37, .node 335544321 [.comp 5, .comp 7, .comp 37, .comp 7], .comp 7], .comp 13, .comp 23, .comp 31, .comp 59, .comp 3041, .comp 5, .node 296835083 [.comp 5, .comp 7, .node 311557685 [.comp 5, .comp 7]]], .comp 229, .comp 5, .node 536870911 [.comp 31, .comp 7, .comp 233, .comp 5, .comp 19, .comp 5, .node 2555288043 [.comp 31, .comp 7, .comp 233, .node 3001762163 [.comp 5, .comp 5], .comp 1483, .comp 17, .comp 5, .node 3001766305 [.node 3637295687 [.comp 5, .comp 5, .comp 197], .comp 5, .comp 5, .comp 17, .comp 5, .comp 5, .comp 5, .comp 13, .node 3161462798 [.node 4003423213 [.comp 5, .comp 7], .comp 5, .comp 7, .comp 5, .comp 17, .comp 5]], .comp 5, .comp 19, .comp 5, .comp 17, .comp 5, .comp 37, .comp 5, .comp 5, .node 5554156070 [.comp 233, .node 7453217431 [.comp 5, .comp 9241, .comp 5, .node 7911940910 [.comp 5, .comp 7], .comp 33601, .comp 5, .comp 19379, .comp 13], .comp 1483, .comp 5, .comp 5, .comp 4021, .comp 5, .node 8207671549 [.node 10486057288 [.comp 7, .comp 5, .comp 9241, .comp 17, .comp 5, .comp 5, .node 11840837008 [.comp 7, .comp 85121, .comp 5, .comp 17, .comp 5, .comp 5, .comp 5, .comp 7], .comp 33601, .comp 5, .comp 227, .comp 5, .comp 7, .comp 19379, .comp 13], .comp 5, .comp 5, .comp 4021, .comp 17, .comp 5, .node 8589934591 [.comp 7, .comp 17, .comp 5, .comp 5, .comp 5, .comp 7], .comp 33601, .comp 5, .comp 13, .comp 5, .comp 7, .node 10934415020 [.node 17183696030 [.comp 7, .comp 5, .comp 85121, .comp 9241, .comp 5, .comp 7, .comp 5, .comp 17, .comp 5, .comp 5, .comp 33601, .comp 7], .comp 7, .comp 5, .comp 85121, .comp 7, .comp 5, .comp 5, .comp 17, .comp 4021, .comp 5, .comp 17, .comp 5, .comp 33601], .comp 19379, .comp 13], .comp 5, .comp 5, .comp 17, .comp 37, .comp 5, .node 5627188137 [], .comp 7, .comp 19, .comp 33601, .comp 5, .comp 5, .comp 13, .comp 31, .node 7074778930 [.node 9163646705 [.comp 7, .comp 5, .comp 9241, .comp 7, .comp 5, .comp 5, .comp 5, .comp 5, .comp 33601], .comp 5, .comp 7, .comp 4021, .comp 5, .comp 17, .comp 33601], .comp 19379, .comp 5, .comp 13], .comp 5, .comp 11, .comp 7, .comp 19, .comp 5, .comp 5, .prune, .comp 5, .comp 13, .comp 23, .comp 31, .node 2612106111 [.node 3161457547 [.comp 5, .comp 7], .comp 7, .comp 17, .comp 5], .comp 59, .comp 3041, .comp 7, .comp 5, .node 5714057749 [.comp 233, .node 8062742421 [.comp 5, .comp 9241, .comp 5, .comp 5, .node 8589934591 [.comp 7, .comp 5, .comp 5], .node 8589934591 [.comp 7, .comp 5, .comp 9241, .comp 5, .comp 5, .comp 5, .node 8838056220 [.comp 7, .comp 5, .comp 5, .comp 5]]], .comp 1483, .comp 5, .comp 5, .comp 47, .comp 5, .node 8589934591 [.node 12442287521 [.comp 7, .comp 5, .comp 85121, .comp 9241, .comp 17, .comp 5, .comp 5, .node 14685165571 [.comp 7, .comp 85121, .comp 5, .comp 17, .comp 5, .comp 5], .node 15303193841 [.comp 7, .comp 85121, .comp 5, .comp 9241, .comp 17, .comp 5, .comp 5, .node 17179869183 [.comp 7, .comp 85121, .comp 5, .comp 5, .comp 5, .comp 17, .comp 5, .comp 5]]], .comp 7, .comp 5, .comp 5, .comp 17, .comp 47, .comp 5, .comp 17, .comp 5, .comp 5, .node 8831361641 [.comp 7, .comp 17, .comp 5, .comp 5], .node 9264193615 [.comp 7, .comp 5, .comp 17, .comp 5, .comp 5, .node 10648069081 [.comp 7, .comp 5, .comp 5, .comp 17, .comp 5, .comp 5]]], .comp 5, .comp 5, .comp 17, .comp 37, .comp 5, .node 5832907188 [], .prune, .comp 5, .node 6093566201 [.comp 5, .node 6343223290 []]], .comp 5], .comp 229, .comp 7, .comp 7, .comp 5, .comp 37, .comp 5, .node 543780185 [.comp 233, .comp 5, .comp 5, .comp 7, .comp 37, .comp 7, .comp 5, .comp 31], .comp 11, .comp 7, .comp 5, .node 647328230 [.comp 7, .comp 233, .comp 5, .comp 19, .comp 5, .comp 229, .comp 7, .comp 37, .node 766631554 [.comp 233, .comp 1483, .comp 5, .comp 5, .comp 7, .comp 37, .comp 7], .comp 7], .comp 5, .comp 23, .comp 31, .comp 59, .comp 3041, .comp 5, .node 536870911 [.comp 233, .comp 5, .comp 5, .comp 7, .comp 37, .node 556736069 [.comp 233, .comp 5, .comp 5, .comp 5, .comp 7, .comp 37]]], .comp 5, .comp 5, .comp 7, .comp 5, .node 536870911 [.comp 31, .comp 7, .comp 233, .comp 5, .comp 2239, .comp 5, .node 3701207532 [.comp 31, .comp 7, .comp 233, .node 4294967295 [.comp 5, .comp 9241, .comp 5, .comp 59, .comp 33601, .comp 5, .comp 107, .comp 13], .comp 1483, .comp 5, .comp 17, .comp 5, .node 4294967295 [.node 5307255339 [.comp 5, .comp 9241, .comp 59, .node 5335504930 [], .comp 33601, .comp 5, .comp 107, .comp 19379, .comp 13], .comp 5, .comp 5, .node 4738722748 [.node 6183918047 [.comp 5, .comp 9241, .comp 5, .comp 59, .node 6354321661 [], .comp 33601, .comp 5, .comp 107, .comp 19379, .comp 13], .comp 5, .comp 5, .comp 5, .comp 59, .comp 33601, .comp 5, .comp 107, .comp 19379, .comp 13], .comp 5, .comp 59, .comp 5, .comp 33601, .comp 5, .comp 13, .comp 107, .node 4737124126 [.node 6426429820 [.comp 5, .comp 9241, .comp 7, .comp 59, .comp 33601], .comp 5, .comp 7, .comp 5, .node 5657544030 [.node 7964515279 [.comp 5, .comp 9241, .comp 5, .comp 7, .comp 59, .comp 33601], .comp 5, .comp 5, .comp 7, .comp 5, .comp 59, .comp 33601], .comp 59, .comp 33601], .comp 13], .comp 2239, .comp 5, .node 4164382880 [.node 4684930740 [.comp 5, .comp 9241, .comp 5, .comp 5, .comp 59, .comp 33601, .comp 5, .comp 107, .comp 19379, .comp 13], .comp 5, .comp 5, .comp 5, .comp 107, .comp 13], .comp 5, .comp 7, .comp 5, .comp 5, .comp 37, .comp 5, .comp 11, .comp 7, .comp 19, .comp 5, .prune, .comp 5, .comp 13, .comp 13, .comp 113, .comp 23, .comp 31, .node 4092312944 [.node 4676929078 [.comp 5, .comp 9241, .comp 7, .comp 5, .comp 59, .comp 33601], .comp 5, .comp 7, .node 4294967295 [.node 5441731473 [.comp 5, .comp 9241, .comp 5, .comp 7, .comp 5, .comp 59, .comp 33601], .comp 5, .comp 5, .comp 7, .comp 5, .comp 59, .comp 33601]], .comp 5, .node 17179869183 [.comp 233, .node 35298381827 [.comp 7, .comp 31, .comp 5, .comp 85121, .comp 9241, .comp 5, .comp 5, .comp 7, .comp 5, .comp 17, .comp 5, .comp 7, .comp 59, .comp 5, .node 62286796230 [.comp 7, .comp 31, .comp 85121, .comp 5, .comp 5, .comp 281, .comp 5, .comp 5, .comp 7, .comp 17, .comp 5, .comp 7, .comp 5], .comp 5], .comp 7, .comp 1483, .comp 5, .comp 85121, .comp 5, .comp 47, .comp 5, .comp 5, .node 363243595429 [.prune, .comp 7, .comp 31, .comp 223, .comp 5, .comp 85121, .comp 5, .comp 7, .comp 5, .comp 17, .comp 5, .comp 7, .comp 47, .comp 5, .comp 7, .comp 5, .prune, .comp 5, .comp 7, .comp 5, .comp 5, .comp 59, .comp 5, .comp 20897, .comp 5, .comp 5, .prune, .comp 5, .comp 7, .comp 5, .comp 7], .comp 5, .comp 17, .comp 5, .node 34359738367 [.node 591701877566 [.comp 7, .comp 31, .comp 223, .comp 7, .comp 5, .comp 85121, .comp 5, .comp 7, .comp 9241, .comp 5, .comp 17, .comp 5, .comp 5, .comp 11, .comp 5, .comp 13, .comp 5, .comp 7, .comp 5, .node 612321661498 [.comp 7], .comp 5, .comp 17, .comp 5, .comp 79, .comp 59, .comp 5, .comp 20897, .comp 5, .prune, .comp 5, .comp 7, .comp 5, .comp 7], .comp 7, .comp 31, .comp 5, .comp 85121, .comp 5, .comp 11, .comp 5, .comp 7, .comp 5, .comp 17, .comp 59, .comp 5, .node 57915867910 [.comp 7, .comp 31, .comp 85121, .comp 5, .comp 5, .comp 281, .comp 11, .comp 5, .comp 7, .comp 17, .comp 5], .comp 5], .comp 5, .comp 7, .comp 5, .comp 59, .comp 5, .comp 37, .comp 5, .node 21073867118 [.comp 7, .comp 85121, .comp 5, .comp 5, .comp 17, .comp 5, .comp 5]], .comp 5], .comp 229, .comp 7, .prune, .comp 5, .comp 7, .comp 7, .comp 5, .comp 37, .comp 1531, .comp 11, .comp 7, .comp 5, .node 702420756 [.comp 7, .comp 233, .comp 1483, .comp 5, .comp 2239, .comp 5, .comp 229, .comp 7, .comp 7, .comp 37, .comp 7], .comp 5, .comp 13, .comp 23, .comp 31, .comp 5, .node 536870911 [.comp 233, .comp 5, .comp 5, .comp 7, .comp 7, .comp 37]], .comp 5, .comp 1531, .comp 11, .comp 17, .comp 5, .node 243387896 [.comp 7, .comp 5, .comp 229], .comp 23, .comp 59, .comp 37, .comp 5], .comp 71, .comp 211, .comp 5, .node 63147686 [.comp 31, .comp 5, .node 74893146 [.comp 31, .comp 5, .comp 5, .comp 7, .node 76671988 [.comp 23], .comp 11, .comp 5, .comp 23, .comp 5, .comp 5], .comp 7, .comp 71, .comp 1531, .comp 5, .comp 5, .comp 5], .prune, .comp 7, .comp 1531, .comp 5, .comp 17, .comp 5, .comp 5, .comp 37], .comp 7, .comp 5, .comp 89, .comp 5, .comp 11, .comp 13, .node 6324855 [.comp 5], .comp 5, .comp 211, .comp 5, .prune, .node 9743555 [.comp 7, .comp 47, .node 16777215 [.comp 7, .comp 47, .comp 5, .comp 7, .comp 5, .node 23244336 [.comp 47, .comp 7, .comp 7, .comp 5, .comp 7, .node 26047977 [.comp 7, .comp 7], .comp 17], .comp 71, .comp 5, .node 16777215 [.comp 7, .comp 71], .comp 17], .comp 5, .comp 89, .comp 5, .comp 13, .node 12691982 [.comp 47, .comp 7, .comp 5, .comp 5, .comp 17], .comp 5, .comp 5, .comp 17], .comp 7, .comp 13, .comp 5, .comp 5], .comp 5, .node 2573754 [.node 4888260 [.comp 7, .node 7993688 [.comp 7, .comp 5, .comp 13, .node 8388607 [.comp 47, .comp 7, .comp 7, .comp 137, .comp 17], .comp 5, .comp 11, .comp 5, .comp 17], .comp 5, .comp 13, .comp 13, .node 5055560 [.comp 5], .comp 211, .comp 5, .comp 5, .comp 11, .comp 5], .comp 7, .node 4194303 [.node 15273218 [.comp 7, .comp 47, .node 216099822 [.comp 7, .comp 47, .comp 31, .comp 7, .comp 5, .comp 7, .comp 5, .comp 13, .comp 41, .comp 1447, .comp 29, .prune, .comp 71, .node 268435455 [.comp 7, .comp 31, .comp 13, .comp 17, .node 268435455 [.comp 17], .comp 5, .node 303597127 [.comp 7, .comp 5, .comp 31, .comp 13, .comp 17, .node 314137990 [.comp 17], .comp 5], .comp 5, .comp 3041, .comp 7], .comp 5, .node 551643293 [.comp 31, .comp 7, .comp 233, .comp 5, .comp 2239, .comp 5, .comp 5, .comp 13, .comp 5, .comp 1447, .comp 29, .comp 17, .comp 71, .node 1073741823 [.comp 7, .comp 233, .comp 1483, .comp 31, .node 1134513542 [.comp 233, .comp 1483, .comp 29, .comp 5, .comp 43, .node 1276756780 [.comp 1483, .comp 5, .comp 29, .comp 43, .comp 13], .comp 13, .node 1138281541 [.comp 1483, .comp 19, .comp 29, .comp 43]], .comp 2239, .comp 5, .comp 13, .comp 5, .comp 17, .comp 43, .comp 5, .node 1091770855 [.comp 1483, .comp 43, .comp 13], .node 2147483647 [.comp 7, .comp 233, .node 2158519731 [], .comp 1483, .comp 5, .comp 17, .comp 31, .node 2468697517 [.comp 233, .node 2882972298 [.comp 5, .comp 5], .comp 1483, .comp 29, .comp 17, .node 2536445447 [.node 3051297109 [.comp 5, .comp 5], .node 2615399040 [.node 3281479205 [.comp 5, .comp 5], .comp 5]], .comp 5, .node 2522601972 [.node 3031285491 [.comp 5, .comp 5]], .comp 43, .node 3258694182 [.node 4021495294 [.comp 5, .comp 5], .comp 1483, .comp 5, .comp 5, .comp 29, .comp 17, .node 3545805637 [.node 4294967295 [.comp 5, .comp 9241, .comp 5, .comp 5, .comp 5, .comp 37], .comp 5, .node 3977458784 [.node 4541472787 [.comp 5, .comp 9241, .comp 5, .comp 5, .comp 5, .comp 5, .comp 37], .comp 5, .comp 5]], .node 3518810739 [.node 4294967295 [.comp 5, .comp 9241, .comp 5, .comp 5, .comp 5, .comp 37], .comp 5], .comp 43]], .comp 7, .comp 2239, .comp 5, .node 2147483647 [.node 2170249217 [], .comp 7, .node 2147483647 [.node 2174091538 []]], .comp 13, .comp 5, .node 2147483647 [.node 2160106469 []], .comp 17, .comp 43, .comp 5, .node 2362459957 [.node 2739126145 [.comp 5], .comp 1483, .comp 5, .comp 17, .comp 7, .node 2409229544 [.node 2869050131 [.comp 5], .comp 7, .node 2459187170 [.node 3039253065 [.comp 5]]], .node 2396736470 [.node 2851350687 [.comp 5]], .comp 43]], .comp 5, .comp 17, .comp 5, .comp 13, .comp 7, .node 1073741823 [.comp 1483, .comp 43]], .comp 11, .comp 2693, .comp 5, .comp 5, .node 782353351 [.comp 7, .comp 233, .comp 1483, .comp 5, .comp 2239, .comp 5, .comp 13, .comp 5, .comp 17, .comp 11, .comp 5, .node 808841770 [.comp 1483]], .comp 5, .comp 17, .comp 5, .comp 5, .comp 11, .comp 97, .comp 7], .comp 5, .comp 11, .comp 5, .comp 2693, .comp 5, .comp 5, .comp 17, .comp 5, .node 255445458 [.comp 7, .comp 5, .comp 13, .comp 5], .comp 5, .comp 59, .prune, .comp 97, .comp 7], .comp 5, .comp 17, .comp 41, .comp 13, .node 18005097 [.comp 47, .comp 7, .comp 5, .node 18272569 [], .comp 1447, .node 18402948 [.node 18859844 [], .comp 1447], .comp 5, .comp 17, .node 18147506 [.node 18365393 [], .node 18525792 [.node 18963796 []], .comp 1447, .node 18693634 [.node 19199070 [], .node 19433599 [.node 20692623 []], .comp 1447]]], .comp 211, .comp 5, .comp 5, .comp 11, .comp 5, .comp 5, .comp 17, .node 14419273 []], .comp 7, .comp 17, .comp 41, .comp 13, .node 4194303 [], .comp 211, .comp 5, .comp 5, .comp 11, .comp 5], .comp 13, .comp 11, .comp 13, .comp 211, .comp 5, .comp 11, .comp 13, .comp 5], .node 1653136 [.comp 13], .comp 13], .node 924403 [.comp 5], .comp 5, .node 1048575 [.node 1657480 [.node 1938971 [.comp 89, .comp 5], .comp 89, .comp 211, .node 1939079 [.node 2097151 [.comp 7, .comp 5, .node 2097151 [.comp 7, .comp 5], .comp 89, .comp 5], .comp 89, .comp 5]], .comp 5, .comp 5, .comp 211, .node 1939190 [.node 3152826 [.comp 7, .node 4194303 [.comp 7, .comp 5, .comp 13, .comp 89, .comp 5, .comp 5], .comp 13, .comp 89, .comp 211, .comp 5], .node 2522452 [.node 5743811 [.comp 7, .node 9748999 [.comp 7, .comp 47, .comp 5, .comp 7, .comp 41, .comp 89, .comp 5, .comp 5, .comp 5, .comp 17], .comp 5, .comp 17, .comp 41, .comp 89, .comp 5, .comp 211, .comp 5, .comp 5], .comp 7, .comp 17, .comp 89, .comp 211, .comp 5], .comp 5, .comp 89, .comp 211, .comp 13, .comp 5], .node 1048575 [], .comp 13], .comp 5, .node 924452 [.node 1155565 [.node 1185814 [], .comp 211, .comp 5], .node 1048575 [.node 1482320 [.node 1653293 [], .comp 17, .comp 211, .comp 5], .comp 17, .comp 211, .comp 5], .comp 5, .comp 13], .comp 13], .comp 17, .comp 5, .comp 13], .comp 5], .comp 7, .node 131071 [.prune, .comp 7, .node 145781 [], .comp 5, .node 147568 [.node 236217 [], .comp 5, .comp 5, .comp 5], .comp 17, .comp 5, .node 477641 [.comp 7, .node 914596 [.node 1143245 [.node 1169646 [], .comp 13, .comp 5, .node 1180392 [.node 1232019 [], .comp 13]], .comp 11, .node 1896323 [.node 3062772 [.comp 7, .node 4194303 [.comp 7, .comp 5, .comp 89, .node 4194303 [], .comp 5, .comp 5, .comp 11], .comp 89, .comp 13, .node 4194303 [.comp 7, .comp 5, .node 5545186 [.comp 7, .comp 5, .comp 5, .comp 89, .comp 5, .node 6030795 [.comp 5], .comp 5], .comp 5, .comp 89, .comp 13, .node 4194303 [.comp 5], .comp 5], .comp 5], .comp 5, .comp 89, .comp 11, .comp 13, .comp 5, .node 2097151 [.comp 7, .comp 5, .comp 89, .comp 13, .comp 5], .comp 13, .comp 5], .comp 5, .comp 5, .comp 13], .comp 5, .node 603575 [.node 979423 [], .comp 5, .comp 5, .comp 13], .node 2097151 [.prune, .node 4194303 [.comp 7, .node 7297929 [.comp 7, .comp 5, .comp 5, .comp 11, .comp 5], .comp 5, .comp 5, .comp 5, .comp 11, .comp 5], .comp 7, .comp 5, .comp 7, .comp 5, .prune, .comp 5, .comp 5, .comp 13, .comp 5], .comp 5, .comp 17, .comp 5, .comp 13], .comp 5], .comp 5, .comp 5, .comp 17, .comp 5, .node 65535 [.comp 7, .comp 5, .comp 5, .comp 17]], .comp 59, .comp 5], .comp 5, .node 2438 [.comp 7, .comp 23, .comp 5, .node 4095 [.comp 23, .comp 5, .node 4095 []]], .comp 5]

theorem okU : chk 400000000000 true 30 certU 1 1 151 [7, 31, 607] = true := by decide +kernel

theorem okE : chk 167772161 false 30 certE 1 1 151 [7, 31, 607] = true := by decide +kernel

theorem c14 : ∀ m < 21, scanG (g14 F14) 1966080 10000 (65537 + 19660800000 * m) = true := by
  intro m hm
  interval_cases m
  exacts [c14_0, c14_1, c14_2, c14_3, c14_4, c14_5, c14_6, c14_7, c14_8, c14_9, c14_10, c14_11, c14_12, c14_13, c14_14, c14_15, c14_16, c14_17, c14_18, c14_19, c14_20]

theorem c20 : ∀ m < 8, scanG chk20 12582912 4000 (4194305 + 50331648000 * m) = true := by
  intro m hm
  interval_cases m
  exacts [c20_0, c20_1, c20_2, c20_3, c20_4, c20_5, c20_6, c20_7]

lemma scan14_all : ∀ i < 2034505, F14 % (65537 + 196608 * i) ≠ 0 := by
  intro i hi
  have h1 := scan14_sound 10000 _ (c14 (i / 100000) (by omega)) (i % 100000) (by omega)
  have he : 65537 + 19660800000 * (i / 100000) + 196608 * (i % 100000) = 65537 + 196608 * i := by
    omega
  rw [he] at h1
  exact h1

lemma scan20_all : ∀ i < 31789, chk20 (4194305 + 12582912 * i) = true := by
  intro i hi
  have h1 := scanG_sound chk20 12582912 4000 _ (c20 (i / 4000) (by omega)) (i % 4000)
    (Nat.mod_lt _ (by norm_num))
  have he : 4194305 + 50331648000 * (i / 4000) + 12582912 * (i % 4000) = 4194305 + 12582912 * i := by
    omega
  rw [he] at h1
  exact h1

/-- Layer k = 14: no admissible repeated prime below the uniform threshold divides F_14. -/
lemma no_k14 (z : ℕ) (h2100 : 2100 ≤ z) (hlt : z < 400000000000) (hz3 : z % 3 = 2)
    (hF : z ∣ Nat.fermatNumber 14) (hmod : 2 ^ 16 ∣ z - 1) : False := by
  obtain ⟨j, hj⟩ := hmod
  rw [show (2 : ℕ) ^ 16 = 65536 by norm_num] at hj
  have hz : z = 65537 + 196608 * (j / 3) := by omega
  have hi : j / 3 < 2034505 := by omega
  have hF' : F14 % z = 0 := by
    rw [← F14_eq]
    exact Nat.mod_eq_zero_of_dvd hF
  rw [hz] at hF'
  exact scan14_all (j / 3) hi hF'

set_option maxHeartbeats 4000000 in
/-- Layers k >= 20 below the uniform threshold: only z = 167772161 (a factor of F_23) survives. -/
lemma k20_eq (z k : ℕ) (h2100 : 2100 ≤ z) (hlt : z < 400000000000) (hz3 : z % 3 = 2)
    (hk : 20 ≤ k) (hF : z ∣ Nat.fermatNumber k) (hmod : 2 ^ (k + 2) ∣ z - 1) :
    z = 167772161 := by
  have hk36 : k ≤ 36 := by
    by_contra hc
    have h1 : 2 ^ 39 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (k + 2) ≤ z - 1 := Nat.le_of_dvd (by omega) hmod
    have h3 : (2 : ℕ) ^ 39 = 549755813888 := by norm_num
    omega
  have h22 : 2 ^ 22 ∣ z - 1 := (Nat.pow_dvd_pow 2 (by omega : 22 ≤ k + 2)).trans hmod
  have hzi : ∃ i, i < 31789 ∧ z = 4194305 + 12582912 * i := by
    clear hF hmod
    obtain ⟨j, hj⟩ := h22
    rw [show (2 : ℕ) ^ 22 = 4194304 by norm_num] at hj
    exact ⟨j / 3, by omega, by omega⟩
  obtain ⟨i, hi, hz⟩ := hzi
  have hc := scan20_all i hi
  rw [← hz] at hc
  simp only [chk20, Bool.or_eq_true, beq_iff_eq] at hc
  rcases hc with h | h
  · exact h
  · exfalso
    have h1 := allK_sound z 17 _ h (k - 20) (by omega)
    rw [← sqm_add, show k - 20 + 20 = k by omega, sqm_mod, fermat_mod (by omega) hF] at h1
    exact h1 rfl

theorem final : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2.H2 := by
  refine ⟨0, fun n hn _ S hS hadm hlim _ h3 h5 h7 h19 hres _ _ h31 hgap h607 hcard h256 hferm => ?_⟩
  exfalso
  obtain ⟨k, t, z, hk8, ht, ha, hzS, hz3, hzF, hzmod⟩ := hferm
  have hN : ∀ w ∈ S, w.Prime ∧ 128 ≤ w ∧ S.card + 3 ≤ w :=
    fun w hw => ⟨((hS w).mp hw).1, hadm w hw⟩
  have hge2100 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100 hN hlim
  have hz_spec := (hS z).mp hzS
  have hzp : z.Prime := hz_spec.1
  have hz2 : z ≠ 2 := hz_spec.2.1
  have hzsq : z ^ 2 ∣ n := hz_spec.2.2
  have hzn : z ∣ n := (dvd_pow_self z (by decide : 2 ≠ 0)).trans hzsq
  have hz2100 : 2100 ≤ z := hge2100 z hzS
  have huniq : ∀ p, p.Prime → p ≠ 2 → p ≠ z → ¬ p ^ 2 ∣ n := by
    intro p hp hp2 hpz hpsq
    have hpS : p ∈ S := (hS p).mpr ⟨hp, hp2, hpsq⟩
    exact hpz (Finset.card_le_one_iff.mp hcard.le hpS hzS)
  have hsq6 : ∀ p ∈ ([3, 5, 7, 19, 31, 607] : List ℕ), ¬ p ^ 2 ∣ n := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      exact huniq _ (by norm_num) (by decide) ((lt_of_lt_of_le (by decide) hz2100).ne)
  have h3sq : ¬ 3 ^ 2 ∣ n := hsq6 3 (by decide)
  have h5sq : ¬ 5 ^ 2 ∣ n := hsq6 5 (by decide)
  have h19sq : ¬ 19 ^ 2 ∣ n := hsq6 19 (by decide)
  have hres_prod := residual_euler_product hn h3 h5 h7 h19 h31 h607 hsq6
  have hapos : padicValNat 2 n ≠ 0 := by
    rw [ha]
    refine mul_ne_zero (pow_ne_zero k (by decide)) ?_
    obtain ⟨u, hu⟩ := ht
    rw [hu]
    exact Nat.succ_ne_zero _
  by_cases hzbig : 400000000000 ≤ z
  · exact search_n 400000000000 true certU okU (by norm_num) n z hn huniq hzp (by omega)
      (Or.inl ⟨rfl, hzbig⟩) hzn hzsq h256 hapos h3 h5 h7 h19 h31 h607 hgap hres_prod
  have hzlt : z < 400000000000 := Nat.lt_of_not_ge hzbig
  have hsmall : ∀ q ∈ ([17, 67, 113] : List ℕ), ¬ q ∣ n := by
    intro q hq hqn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals
      have h := hgap _ (by norm_num) hqn (by decide)
      norm_num at h
  by_cases hk20 : 20 ≤ k
  · have hz167 := k20_eq z k hz2100 hzlt hz3 hk20 hzF hzmod
    exact search_n 167772161 false certE okE (by norm_num) n z hn huniq hzp hz2100
      (Or.inr hz167) hzn hzsq h256 hapos h3 h5 h7 h19 h31 h607 hgap hres_prod
  have hk_le19 : k ≤ 19 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hk20)
  interval_cases k
  · -- k = 8: 1238926361552897 | F_8 and is prime with % 3 = 2, forcing z = 1238926361552897 >= 4e11
    have h8n : 1238926361552897 ∣ n :=
      fermat_dvd_n hn ht ha (by decide) dvd_F8_1238926361552897
    have hz_eq : 1238926361552897 = z :=
      two_mod_three_eq_z hn huniq h5 h3sq h5sq prime_1238926361552897
        (by decide) (by decide) (by decide) h8n
    rw [← hz_eq] at hzlt
    exact (by decide : ¬ 1238926361552897 < 400000000000) hzlt
  · -- k = 9
    exact coprime_two_mod_three_obstruction hn huniq h5 h3sq h5sq ht ha
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) dvd_F9_2424833 dvd_F9_f2
  · -- k = 10
    exact one_mod_three_five_obstruction hn huniq hz3 h19 h19sq h5sq ht ha
      prime_6487031809 (by decide) (by decide) (by decide) (by decide)
      dvd_F10_6487031809 (by decide)
  · -- k = 11
    exact coprime_two_mod_three_obstruction hn huniq h5 h3sq h5sq ht ha
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) dvd_F11_974849 dvd_F11_f4
  · -- k = 12
    exact coprime_two_mod_three_obstruction hn huniq h5 h3sq h5sq ht ha
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) dvd_F12_114689 dvd_F12_26017793
  · -- k = 13
    exact coprime_two_mod_three_obstruction hn huniq h5 h3sq h5sq ht ha
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) dvd_F13_f1 dvd_F13_f2
  · -- k = 14
    exact no_k14 z hz2100 hzlt hz3 hzF hzmod
  · -- k = 15
    exact one_mod_three_forbidden_obstruction hn huniq hz3 ht ha
      prime_1214251009 (by decide) (by decide) (by decide)
      dvd_F15_1214251009 (by decide) (by decide) (hsmall 17 (by decide))
  · -- k = 16
    exact one_mod_three_forbidden_obstruction hn huniq hz3 ht ha
      prime_825753601 (by decide) (by decide) (by decide)
      dvd_F16_825753601 (by decide) (by decide) (hsmall 113 (by decide))
  · -- k = 17
    exact one_mod_three_forbidden_obstruction hn huniq hz3 ht ha
      prime_31065037602817 (by decide) (by decide) (by decide)
      dvd_F17_31065037602817 (by decide) (by decide) (hsmall 67 (by decide))
  · -- k = 18
    exact coprime_two_mod_three_obstruction hn huniq h5 h3sq h5sq ht ha
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) dvd_F18_13631489 dvd_F18_f2
  · -- k = 19
    exact coprime_two_mod_three_obstruction hn huniq h5 h3sq h5sq ht ha
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) dvd_F19_70525124609 dvd_F19_f3

end OMA.A5Erdos1052R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2.H2 :=
  OMA.A5Erdos1052R2H2.final
