import OMAStatements.S_oeis_a320260

-- Elementary proof of OEIS A320260 (Zhi-Wei Sun's conjecture):
-- For prime p ≡ 3 (mod 4), T(p) ≡ floor((p + 1) / 8) (mod 2).

namespace OMA.A320260Proof

open OMA.S_oeis_a320260 Finset

-- Basic helpers for primes p ≡ 3 (mod 4)

private lemma neg_one_pow_eq_iff_mod_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a b : ℕ) :
    ((-1 : ZMod p) ^ a = (-1 : ZMod p) ^ b) ↔ a % 2 = b % 2 := by
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by
        calc (1 : ZMod p) + 1 = 1 + (-1) := by rw [h]
        _ = 0 := by ring
      simpa [one_add_one_eq_two] using this
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
    exact hp2 (le_antisymm hle hge)
  have hpow : ∀ n : ℕ, (-1 : ZMod p) ^ n = if n % 2 = 0 then 1 else -1 := by
    intro n
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, pow_mul]
      simp [show (2 * k) % 2 = 0 by omega]
    · rw [pow_add, pow_mul]
      simp [show (2 * k + 1) % 2 = 1 by omega]
  rw [hpow a, hpow b]
  split_ifs with ha hb hb
  · simp [ha, hb]
  · simp only [hne.symm, false_iff]
    omega
  · simp only [hne, false_iff]
    omega
  · simp only [true_iff]
    omega

-- Step 1: Vandermonde product helper for injective maps on Finset ℕ

private def invCount (S : Finset ℕ) (g : ℕ → ℕ) : ℕ :=
  ((S ×ˢ S).filter fun x => x.1 < x.2 ∧ g x.2 < g x.1).card

private def vander {R : Type*} [CommRing R] (S : Finset ℕ) (val : ℕ → R) : R :=
  ∏ x ∈ (S ×ˢ S).filter (fun x => x.1 < x.2), (val x.2 - val x.1)

private lemma vander_image_eq {R : Type*} [CommRing R] (S : Finset ℕ) (g : ℕ → ℕ)
    (hg : Set.InjOn g S) (val : ℕ → R) :
    vander S (fun x => val (g x)) = (-1 : R) ^ invCount S g * vander (S.image g) val := by
  unfold vander invCount
  set P := (S ×ˢ S).filter (fun x => x.1 < x.2)
  set Q := ((S.image g) ×ˢ (S.image g)).filter (fun y => y.1 < y.2)
  let phi : ℕ × ℕ → ℕ × ℕ := fun x => if g x.1 < g x.2 then (g x.1, g x.2) else (g x.2, g x.1)
  have hbij : Set.BijOn phi P Q := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [P, Q, mem_coe, mem_filter, mem_product, mem_image] at hx ⊢
      rcases hx with ⟨⟨hx1, hx2⟩, hlt⟩
      have hne : g x.1 ≠ g x.2 := fun heq => (ne_of_lt hlt) (hg hx1 hx2 heq)
      by_cases h : g x.1 < g x.2
      · dsimp only [phi]; rw [if_pos h]
        exact ⟨⟨⟨x.1, hx1, rfl⟩, ⟨x.2, hx2, rfl⟩⟩, h⟩
      · have hgt : g x.2 < g x.1 := lt_of_le_of_ne (le_of_not_gt h) hne.symm
        dsimp only [phi]; rw [if_neg h]
        exact ⟨⟨⟨x.2, hx2, rfl⟩, ⟨x.1, hx1, rfl⟩⟩, hgt⟩
    · intro x hx y hy hxy
      simp only [P, mem_coe, mem_filter, mem_product] at hx hy
      rcases hx with ⟨⟨hx1, hx2⟩, hxlt⟩
      rcases hy with ⟨⟨hy1, hy2⟩, hylt⟩
      dsimp only [phi] at hxy
      split_ifs at hxy with h1 h2 h2
      · obtain ⟨e1, e2⟩ := Prod.mk.inj hxy
        exact Prod.ext (hg hx1 hy1 e1) (hg hx2 hy2 e2)
      · obtain ⟨e1, e2⟩ := Prod.mk.inj hxy
        have := hg hx1 hy2 e1
        have := hg hx2 hy1 e2
        omega
      · obtain ⟨e1, e2⟩ := Prod.mk.inj hxy
        have := hg hx2 hy1 e1
        have := hg hx1 hy2 e2
        omega
      · obtain ⟨e1, e2⟩ := Prod.mk.inj hxy
        exact Prod.ext (hg hx1 hy1 e2) (hg hx2 hy2 e1)
    · intro y hy
      simp only [Q, mem_coe, mem_filter, mem_product, mem_image] at hy
      rcases hy with ⟨⟨⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩, hlt⟩
      have hlt' : g a < g b := by rw [hae, hbe]; exact hlt
      have hab : a ≠ b := fun h => by subst h; exact lt_irrefl _ hlt'
      rcases lt_or_gt_of_ne hab with h1 | h2
      · refine ⟨(a, b), ?_, ?_⟩
        · simp [P, ha, hb, h1]
        · simp only [phi, hae, hbe, hlt, ↓reduceIte]
      · refine ⟨(b, a), ?_, ?_⟩
        · simp [P, ha, hb, h2]
        · simp only [phi, hae, hbe, not_lt_of_gt hlt, ↓reduceIte]
  have hprod : ∏ y ∈ Q, (val y.2 - val y.1) = ∏ x ∈ P, (val (phi x).2 - val (phi x).1) :=
    (Finset.prod_nbij phi (fun x hx => hbij.mapsTo hx) hbij.injOn hbij.surjOn
      (fun _ _ => rfl)).symm
  rw [hprod]
  have hterm : ∀ x ∈ P, val (g x.2) - val (g x.1) =
      (if g x.2 < g x.1 then (-1 : R) else 1) * (val (phi x).2 - val (phi x).1) := by
    intro x hx
    simp only [P, mem_filter, mem_product] at hx
    have hne : g x.1 ≠ g x.2 := fun heq => (ne_of_lt hx.2) (hg hx.1.1 hx.1.2 heq)
    by_cases h : g x.1 < g x.2
    · have hnot : ¬ g x.2 < g x.1 := not_lt_of_gt h
      simp [phi, h, hnot]
    · have hgt : g x.2 < g x.1 := lt_of_le_of_ne (le_of_not_gt h) hne.symm
      simp [phi, h, hgt]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 2
  ext x
  simp [P, and_assoc]

private lemma invCount_comp_self_even (S : Finset ℕ) (g : ℕ → ℕ)
    (hg_inj : Set.InjOn g S) (hg_img : S.image g = S) :
    invCount S (g ∘ g) % 2 = 0 := by
  have hcomp_inj : Set.InjOn (g ∘ g) S := by
    intro a ha b hb hab
    have hga : g a ∈ S := by rw [← hg_img]; exact mem_image_of_mem g ha
    have hgb : g b ∈ S := by rw [← hg_img]; exact mem_image_of_mem g hb
    exact hg_inj ha hb (hg_inj hga hgb hab)
  have hcomp_img : S.image (g ∘ g) = S := by
    rw [Finset.image_comp, hg_img, hg_img]
  have h1 : vander S (fun x => ((g (g x) : ℕ) : ℚ)) =
      (-1 : ℚ) ^ invCount S (g ∘ g) * vander S (fun x => (x : ℚ)) := by
    have := vander_image_eq S (g ∘ g) hcomp_inj (fun x => (x : ℚ))
    simpa [Function.comp, hcomp_img] using this
  have h2 : vander S (fun x => ((g (g x) : ℕ) : ℚ)) =
      ((-1 : ℚ) ^ invCount S g * (-1 : ℚ) ^ invCount S g) * vander S (fun x => (x : ℚ)) := by
    have ha := vander_image_eq S g hg_inj (fun x => ((g x : ℕ) : ℚ))
    have hb := vander_image_eq S g hg_inj (fun x => (x : ℚ))
    rw [hg_img] at ha hb
    rw [ha, hb]
    ring
  have hne : vander S (fun x => (x : ℚ)) ≠ 0 := by
    unfold vander
    rw [Finset.prod_ne_zero_iff]
    intro x hx
    simp only [mem_filter, mem_product] at hx
    have hlt : (x.1 : ℚ) < (x.2 : ℚ) := Nat.cast_lt.mpr hx.2
    linarith
  have hsq : (-1 : ℚ) ^ invCount S (g ∘ g) = 1 := by
    have heq : (-1 : ℚ) ^ invCount S (g ∘ g) * vander S (fun x => (x : ℚ)) =
        1 * vander S (fun x => (x : ℚ)) := by
      rw [← h1, h2]
      have : (-1 : ℚ) ^ invCount S g * (-1 : ℚ) ^ invCount S g = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      rw [this]
    exact mul_right_cancel₀ hne heq
  rcases Nat.even_or_odd (invCount S (g ∘ g)) with ⟨k, hk⟩ | ⟨k, hk⟩
  · omega
  · exfalso
    rw [hk] at hsq
    have : (-1 : ℚ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul]; norm_num
    linarith

-- Step 2: Properties of f(j) = (j * (j + 1)) % p on Icc 0 m

private def fMod (p j : ℕ) : ℕ := (j * (j + 1)) % p

private lemma fMod_injOn {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    Set.InjOn (fMod p) (Finset.Icc 0 ((p - 1) / 2)) := by
  intro j hj k hk hjk
  simp only [mem_coe, mem_Icc] at hj hk
  have hle_case : ∀ a b : ℕ, a ≤ (p - 1) / 2 → b ≤ (p - 1) / 2 → a ≤ b →
      fMod p a = fMod p b → a = b := by
    intro a b ha hb hle hab
    by_contra hne
    have hlt : a < b := lt_of_le_of_ne hle hne
    have hdvd : p ∣ b * (b + 1) - a * (a + 1) := by
      have h1 : a * (a + 1) ≤ b * (b + 1) := Nat.mul_le_mul hle (Nat.add_le_add_right hle 1)
      exact (Nat.modEq_iff_dvd' h1).mp hab
    have hfact : b * (b + 1) - a * (a + 1) = (b - a) * (b + a + 1) := by
      zify [hle, show a * (a + 1) ≤ b * (b + 1) from Nat.mul_le_mul hle (by omega)]
      ring
    rw [hfact] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have := Nat.le_of_dvd (by omega) h1; omega
    · have := Nat.le_of_dvd (by omega) h2; omega
  rcases le_total j k with hle | hle
  · exact hle_case j k hj.2 hk.2 hle hjk
  · exact (hle_case k j hk.2 hj.2 hle hjk.symm).symm

private lemma T_eq_invCount {p : ℕ} (hp4 : p % 4 = 3) :
    T p = invCount (Finset.Icc 0 ((p - 1) / 2)) (fMod p) := by
  unfold T invCount fMod
  congr 1
  ext ⟨j, k⟩
  simp only [mem_filter, mem_product, mem_Ioo, mem_Icc]
  constructor
  · rintro ⟨⟨⟨hj0, hjp⟩, ⟨hk0, hkp⟩⟩, hjk, h2k, hlt⟩
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hjk, hlt⟩
  · rintro ⟨⟨⟨hj0, hjm⟩, ⟨hk0, hkm⟩⟩, hjk, hlt⟩
    have hj_pos : 0 < j := by
      by_contra h
      have hjz : j = 0 := by omega
      subst hjz
      simp at hlt
    exact ⟨⟨⟨hj_pos, by omega⟩, ⟨by omega, by omega⟩⟩, hjk, by omega, hlt⟩

-- Step 3: Evaluate P1 = vander (Icc 0 m) (fun j => (fMod p j : ZMod p)) = (-1)^((p+1)/4)

private lemma wilsons_pair {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (r : ℕ) (hr : r ≤ p - 1) :
    (r.factorial : ZMod p) * ((p - 1 - r).factorial : ZMod p) = (-1 : ZMod p) ^ (r + 1) := by
  have hp : p.Prime := Fact.out
  have hprod : ((p - 1).factorial : ZMod p) =
      (r.factorial : ZMod p) * ∏ i ∈ Finset.Icc 1 (p - 1 - r), ((r + i : ℕ) : ZMod p) := by
    have hnat : (p - 1).factorial = r.factorial * ∏ i ∈ Finset.Icc 1 (p - 1 - r), (r + i) := by
      have h : ∀ t : ℕ, (r + t).factorial = r.factorial * ∏ i ∈ Finset.Icc 1 t, (r + i) := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          rw [show r + (t + 1) = (r + t) + 1 by omega, Nat.factorial_succ, ih]
          rw [Finset.prod_Icc_succ_top (by omega)]
          ring
      simpa [Nat.add_sub_cancel' hr] using h (p - 1 - r)
    simpa [Nat.cast_mul, Nat.cast_prod] using congrArg (fun n : ℕ => (n : ZMod p)) hnat
  have hflip : ∏ i ∈ Finset.Icc 1 (p - 1 - r), ((r + i : ℕ) : ZMod p) =
      (-1 : ZMod p) ^ (p - 1 - r) * ((p - 1 - r).factorial : ZMod p) := by
    have hfac : ((p - 1 - r).factorial : ZMod p) =
        ∏ j ∈ Finset.Icc 1 (p - 1 - r), (j : ZMod p) := by
      have hnat : (p - 1 - r).factorial = ∏ j ∈ Finset.Icc 1 (p - 1 - r), j := by
        have : ∀ t : ℕ, t.factorial = ∏ j ∈ Finset.Icc 1 t, j := by
          intro t
          induction t with
          | zero => simp
          | succ t ih => rw [Nat.factorial_succ, Finset.prod_Icc_succ_top (by omega), ih, mul_comm]
        exact this (p - 1 - r)
      simpa [Nat.cast_prod] using congrArg (fun n : ℕ => (n : ZMod p)) hnat
    rw [hfac]
    have hpow1 : (-1 : ZMod p) ^ (p - 1 - r) =
        ∏ _x ∈ Finset.Icc 1 (p - 1 - r), (-1 : ZMod p) := by
      simp
    rw [hpow1, ← Finset.prod_mul_distrib]
    refine Finset.prod_nbij (fun i => p - r - i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_coe, mem_Icc] at hi ⊢
      omega
    · intro i1 hi1 i2 hi2 h
      simp only [mem_coe, mem_Icc] at hi1 hi2
      dsimp at h
      omega
    · intro j hj
      simp only [mem_coe, mem_Icc] at hj
      refine ⟨p - r - j, ?_, by dsimp; omega⟩
      simp only [mem_coe, mem_Icc]
      omega
    · intro i hi
      simp only [mem_coe, mem_Icc] at hi
      have hsum : (r + i) + (p - r - i) = p := by omega
      have h0 : ((r + i : ℕ) : ZMod p) + ((p - r - i : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, hsum, ZMod.natCast_self]
      linear_combination h0
  rw [ZMod.wilsons_lemma p] at hprod
  rw [hflip] at hprod
  have hpow : (-1 : ZMod p) ^ (p - 1 - r) * (-1 : ZMod p) ^ (r + 1) = (-1 : ZMod p) ^ p := by
    rw [← pow_add]
    congr 1
    have hp1 : 1 ≤ p := hp.one_le
    omega
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hneg : (-1 : ZMod p) ^ p = -1 := hp_odd.neg_one_pow
  have hmul : (-1 : ZMod p) ^ (p - 1 - r) *
      ((r.factorial : ZMod p) * ((p - 1 - r).factorial : ZMod p)) = -1 := by
    calc (-1 : ZMod p) ^ (p - 1 - r) *
          ((r.factorial : ZMod p) * ((p - 1 - r).factorial : ZMod p))
        = (r.factorial : ZMod p) *
          ((-1 : ZMod p) ^ (p - 1 - r) * ((p - 1 - r).factorial : ZMod p)) := by ring
      _ = -1 := hprod.symm
  calc (r.factorial : ZMod p) * ((p - 1 - r).factorial : ZMod p)
      = ((-1 : ZMod p) ^ (p - 1 - r) * (-1 : ZMod p) ^ (p - 1 - r)) *
        ((r.factorial : ZMod p) * ((p - 1 - r).factorial : ZMod p)) := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
    _ = (-1 : ZMod p) ^ (p - 1 - r) *
        ((-1 : ZMod p) ^ (p - 1 - r) *
        ((r.factorial : ZMod p) * ((p - 1 - r).factorial : ZMod p))) := by ring
    _ = (-1 : ZMod p) ^ (p - 1 - r) * (-1) := by rw [hmul]
    _ = (-1 : ZMod p) ^ (p - 1 - r) * (-1 : ZMod p) ^ p := by rw [hneg]
    _ = (-1 : ZMod p) ^ (p - 1 - r) * ((-1 : ZMod p) ^ (p - 1 - r) * (-1 : ZMod p) ^ (r + 1)) := by
          rw [hpow]
    _ = ((-1 : ZMod p) ^ (p - 1 - r) * (-1 : ZMod p) ^ (p - 1 - r)) * (-1 : ZMod p) ^ (r + 1) := by ring
    _ = (-1 : ZMod p) ^ (r + 1) := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num

private lemma vander_fMod_eq {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    vander (Finset.Icc 0 ((p - 1) / 2)) (fun j => (fMod p j : ZMod p)) =
      (-1 : ZMod p) ^ ((p + 1) / 4) := by
  have hp2 : p ≠ 2 := by omega
  set m := (p - 1) / 2
  have hm : 2 * m = p - 1 := by omega
  have h1 : vander (Finset.Icc 0 m) (fun j => (fMod p j : ZMod p)) =
      ∏ k ∈ Finset.Icc 1 m, ((2 * k).factorial : ZMod p) := by
    unfold vander
    have hsplit : ((Finset.Icc 0 m ×ˢ Finset.Icc 0 m).filter (fun x => x.1 < x.2)) =
        (Finset.Icc 1 m).biUnion (fun k => (Finset.range k).image (fun j => (j, k))) := by
      ext ⟨j, k⟩
      simp only [mem_filter, mem_product, mem_Icc, mem_biUnion, mem_image, mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨_, _⟩, ⟨_, hkm⟩⟩, hjk⟩
        exact ⟨k, ⟨by omega, hkm⟩, j, hjk, rfl, rfl⟩
      · rintro ⟨k', ⟨hk1, hkm⟩, j', hj', rfl, rfl⟩
        exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, hkm⟩⟩, hj'⟩
    rw [hsplit, Finset.prod_biUnion]
    · refine Finset.prod_congr rfl fun k hk => ?_
      rw [Finset.prod_image (fun a _ b _ hab => (Prod.mk.inj hab).1)]
      have hterm : ∀ j ∈ Finset.range k,
          ((fMod p k : ZMod p) - (fMod p j : ZMod p)) =
          ((k - j : ℕ) : ZMod p) * ((k + j + 1 : ℕ) : ZMod p) := by
        intro j hj
        have hjk : j < k := mem_range.mp hj
        simp only [fMod, ZMod.natCast_mod]
        push_cast [Nat.cast_sub (le_of_lt hjk)]
        ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
      have ha : ∏ j ∈ Finset.range k, ((k - j : ℕ) : ZMod p) = (k.factorial : ZMod p) := by
        have hnat : ∏ j ∈ Finset.range k, (k - j) = k.factorial := by
          clear * -
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ]
            have : ∀ j ∈ Finset.range k, k + 1 - (j + 1) = k - j := fun j _ => by omega
            rw [Finset.prod_congr rfl this, ih, mul_comm]
        simpa [Nat.cast_prod] using congrArg (fun n : ℕ => (n : ZMod p)) hnat
      have hb : (∏ j ∈ Finset.range k, ((k + j + 1 : ℕ) : ZMod p)) * (k.factorial : ZMod p) =
          ((2 * k).factorial : ZMod p) := by
        have hnat : (∏ j ∈ Finset.range k, (k + j + 1)) * k.factorial = (2 * k).factorial := by
          have h : ∀ t : ℕ, (∏ j ∈ Finset.range t, (k + j + 1)) * k.factorial = (k + t).factorial := by
            intro t
            induction t with
            | zero => simp
            | succ t ih =>
              rw [Finset.prod_range_succ, mul_assoc, mul_comm (k + t + 1), ← mul_assoc, ih]
              rw [show k + (t + 1) = (k + t) + 1 by omega, Nat.factorial_succ, mul_comm]
          simpa [two_mul] using h k
        simpa [Nat.cast_mul, Nat.cast_prod] using congrArg (fun n : ℕ => (n : ZMod p)) hnat
      rw [ha, mul_comm, hb]
    · intro k1 _ k2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_image, mem_range] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).2.symm
  rw [h1]
  have hm1 : 1 ≤ m := by omega
  rw [show Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) by
    ext x; simp only [mem_Icc, mem_insert]; omega]
  rw [Finset.prod_insert (by simp only [mem_Icc]; omega)]
  have htop : ((2 * m).factorial : ZMod p) = -1 := by
    rw [hm, ZMod.wilsons_lemma p]
  rw [htop]
  have hmid : ∏ k ∈ Finset.Icc 1 (m - 1), ((2 * k).factorial : ZMod p) =
      (-1 : ZMod p) ^ ((m - 1) / 2) := by
    set h := (m - 1) / 2
    have hm_even : m - 1 = 2 * h := by omega
    have hsplit : Finset.Icc 1 (m - 1) = Finset.Icc 1 h ∪ Finset.Icc (h + 1) (2 * h) := by
      ext x; simp only [mem_Icc, mem_union]; omega
    rw [hsplit, Finset.prod_union (by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Icc] at hx1 hx2; omega)]
    have hrev : ∏ k ∈ Finset.Icc (h + 1) (2 * h), ((2 * k).factorial : ZMod p) =
        ∏ k ∈ Finset.Icc 1 h, ((p - 1 - 2 * k).factorial : ZMod p) := by
      refine Finset.prod_nbij (fun k => m - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [mem_coe, mem_Icc] at hk ⊢; omega
      · intro k1 hk1 k2 hk2 heq; simp only [mem_coe, mem_Icc] at hk1 hk2; dsimp at heq; omega
      · intro j hj; simp only [mem_coe, mem_Icc] at hj
        exact ⟨m - j, by simp only [mem_coe, mem_Icc]; omega, by dsimp; omega⟩
      · intro k hk; simp only [mem_coe, mem_Icc] at hk
        congr 2; omega
    rw [hrev, ← Finset.prod_mul_distrib]
    have hpair : ∀ k ∈ Finset.Icc 1 h,
        ((2 * k).factorial : ZMod p) * ((p - 1 - 2 * k).factorial : ZMod p) = -1 := by
      intro k hk
      simp only [mem_Icc] at hk
      rw [wilsons_pair hp2 (2 * k) (by omega)]
      rw [pow_add, pow_mul]
      norm_num
    rw [Finset.prod_congr rfl hpair, Finset.prod_const, Nat.card_Icc]
    simp
  rw [hmid]
  rw [show (-1 : ZMod p) * (-1 : ZMod p) ^ ((m - 1) / 2) = (-1 : ZMod p) ^ ((m - 1) / 2 + 1) by ring]
  congr 1
  omega

-- Step 4: Sets A0, Qset, Qall, map psi0, and connecting p_A to VQ

private def A0 (p : ℕ) : Finset ℕ := (Finset.Icc 0 ((p - 1) / 2)).image (fMod p)

private def Qset (p : ℕ) : Finset ℕ := (Finset.Icc 1 ((p - 1) / 2)).image (fun j => (j * j) % p)

private def Qall (p : ℕ) : Finset ℕ := insert 0 (Qset p)

private def psi0 (p a : ℕ) : ℕ := (4 * a + 1) % p

private def mu4 (p a : ℕ) : ℕ := (4 * a) % p

private lemma mem_Qset_iff {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) (x : ℕ) :
    x ∈ Qset p ↔ 0 < x ∧ x < p ∧ IsSquare (x : ZMod p) := by
  have hp : p.Prime := Fact.out
  set m := (p - 1) / 2
  constructor
  · intro hx
    simp only [Qset, mem_image, mem_Icc] at hx
    rcases hx with ⟨j, ⟨hj1, hjm⟩, rfl⟩
    refine ⟨?_, Nat.mod_lt _ hp.pos, ⟨(j : ZMod p), ?_⟩⟩
    · by_contra h0
      have hmod : (j * j) % p = 0 := by omega
      have hdvd : p ∣ j * j := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.dvd_mul.mp hdvd with h | h <;> { have := Nat.le_of_dvd (by omega) h; omega }
    · simp [ZMod.natCast_mod]
  · rintro ⟨hx0, hxp, ⟨r, hr⟩⟩
    have hrne : r ≠ 0 := by
      intro h
      rw [h, mul_zero] at hr
      have : p ∣ x := (ZMod.natCast_eq_zero_iff x p).mp hr
      have := Nat.le_of_dvd hx0 this
      omega
    have hval0 : 0 < r.val := by
      by_contra h
      have hv : r.val = 0 := by omega
      have : ((r.val : ℕ) : ZMod p) = r := ZMod.natCast_zmod_val r
      rw [hv, Nat.cast_zero] at this
      exact hrne this.symm
    have hvalp : r.val < p := r.val_lt
    let j := if r.val ≤ m then r.val else p - r.val
    have hj_mem : j ∈ Finset.Icc 1 m := by
      simp only [mem_Icc, j]
      split_ifs <;> omega
    have hj_sq : (j * j) % p = x := by
      have hz : ((j * j : ℕ) : ZMod p) = (x : ZMod p) := by
        rw [hr]
        simp only [j]
        split_ifs with h
        · simp
        · have : ((p - r.val : ℕ) : ZMod p) = -r := by
            rw [Nat.cast_sub (le_of_lt hvalp), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
          push_cast
          rw [this]
          ring
      have hmod : (((j * j) % p : ℕ) : ZMod p) = (x : ZMod p) := by simpa [ZMod.natCast_mod] using hz
      have hval := congrArg ZMod.val hmod
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod, Nat.mod_eq_of_lt hxp] at hval
      exact hval
    exact mem_image.mpr ⟨j, hj_mem, hj_sq⟩

private lemma zero_not_mem_Qset {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) : 0 ∉ Qset p := by
  rw [mem_Qset_iff hp4]
  omega

private lemma Qset_sq_injOn {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    Set.InjOn (fun j => (j * j) % p) (Finset.Icc 1 ((p - 1) / 2)) := by
  intro a ha b hb hab
  simp only [mem_coe, mem_Icc] at ha hb
  have hz : ((a : ZMod p) ^ 2) = ((b : ZMod p) ^ 2) := by
    have : (((a * a) % p : ℕ) : ZMod p) = (((b * b) % p : ℕ) : ZMod p) :=
      congrArg (fun n : ℕ => (n : ZMod p)) hab
    simpa [ZMod.natCast_mod, sq] using this
  have hfac : ((a : ZMod p) - b) * ((a : ZMod p) + b) = 0 := by linear_combination hz
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have hval := congrArg ZMod.val (sub_eq_zero.mp h1)
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hval
    exact hval
  · have : p ∣ a + b := (ZMod.natCast_eq_zero_iff (a + b) p).mp (by simpa using h2)
    have := Nat.le_of_dvd (by omega) this
    omega

private lemma Qset_card {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    (Qset p).card = (p - 1) / 2 := by
  unfold Qset
  rw [Finset.card_image_of_injOn (Qset_sq_injOn hp4)]
  simp

private lemma prod_Qset {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    ∏ q ∈ Qset p, (q : ZMod p) = 1 := by
  have hp2 : p ≠ 2 := by omega
  set m := (p - 1) / 2
  unfold Qset
  rw [Finset.prod_image (Qset_sq_injOn hp4)]
  have h1 : ∏ j ∈ Finset.Icc 1 m, (((j * j) % p : ℕ) : ZMod p) =
      (m.factorial : ZMod p) * (m.factorial : ZMod p) := by
    have hfac : (m.factorial : ZMod p) = ∏ j ∈ Finset.Icc 1 m, (j : ZMod p) := by
      have : m.factorial = ∏ j ∈ Finset.Icc 1 m, j := by
        clear * -
        induction m with
        | zero => simp
        | succ k ih => rw [Nat.factorial_succ, Finset.prod_Icc_succ_top (by omega), ih, mul_comm]
      simpa [Nat.cast_prod] using congrArg (fun n : ℕ => (n : ZMod p)) this
    rw [hfac, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [ZMod.natCast_mod]
  rw [h1]
  have hwp := wilsons_pair hp2 m (by omega)
  have hsub : p - 1 - m = m := by omega
  rw [hsub] at hwp
  rw [hwp]
  have heven : Even (m + 1) := ⟨(p + 1) / 4, by omega⟩
  exact heven.neg_one_pow

private lemma vander_Qall_eq_vander_Qset {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    vander (Qall p) (fun x => (x : ZMod p)) = vander (Qset p) (fun x => (x : ZMod p)) := by
  unfold vander Qall
  have h0 : 0 ∉ Qset p := zero_not_mem_Qset hp4
  have hpos : ∀ q ∈ Qset p, 0 < q := fun q hq => ((mem_Qset_iff hp4 q).mp hq).1
  have hsplit : ((insert 0 (Qset p) ×ˢ insert 0 (Qset p)).filter (fun x => x.1 < x.2)) =
      (Qset p).image (fun q => (0, q)) ∪ ((Qset p ×ˢ Qset p).filter (fun x => x.1 < x.2)) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_insert, mem_union, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha | ha, hb | hb⟩, hab⟩
      · omega
      · left; exact ⟨b, hb, ha.symm, rfl⟩
      · have := hpos a ha; omega
      · right; exact ⟨⟨ha, hb⟩, hab⟩
    · rintro (⟨q, hq, rfl, rfl⟩ | ⟨⟨ha, hb⟩, hab⟩)
      · exact ⟨⟨Or.inl rfl, Or.inr hq⟩, hpos q hq⟩
      · exact ⟨⟨Or.inr ha, Or.inr hb⟩, hab⟩
  rw [hsplit, Finset.prod_union]
  · rw [Finset.prod_image (fun a _ b _ h => (Prod.mk.inj h).2)]
    simp only [Nat.cast_zero, sub_zero, prod_Qset hp4, one_mul]
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [mem_image, mem_filter, mem_product] at hx1 hx2
    rcases hx1 with ⟨q, _, rfl⟩
    exact h0 hx2.1.1

private lemma four_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    (4 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h)
  have hle : p ≤ 4 := Nat.le_of_dvd (by decide) hd
  have h3 : p = 3 := by omega
  subst h3
  exact absurd hd (by decide)

private lemma psi0_injOn_A0 {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    Set.InjOn (psi0 p) (A0 p) := by
  have hp : p.Prime := Fact.out
  intro a ha b hb hab
  have ha_lt : a < p := by
    simp only [A0, mem_coe, mem_image] at ha
    rcases ha with ⟨j, _, rfl⟩
    exact Nat.mod_lt _ hp.pos
  have hb_lt : b < p := by
    simp only [A0, mem_coe, mem_image] at hb
    rcases hb with ⟨j, _, rfl⟩
    exact Nat.mod_lt _ hp.pos
  have hz : (4 : ZMod p) * (a : ZMod p) + 1 = (4 : ZMod p) * (b : ZMod p) + 1 := by
    have : (((4 * a + 1) % p : ℕ) : ZMod p) = (((4 * b + 1) % p : ℕ) : ZMod p) :=
      congrArg (fun n : ℕ => (n : ZMod p)) hab
    simpa [ZMod.natCast_mod] using this
  have hab_z : (a : ZMod p) = (b : ZMod p) :=
    mul_left_cancel₀ (four_ne_zero_zmod hp4) (add_right_cancel hz)
  have hval := congrArg ZMod.val hab_z
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hval
  exact hval

private lemma image_psi0_A0 {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    (A0 p).image (psi0 p) = Qall p := by
  have hp : p.Prime := Fact.out
  set m := (p - 1) / 2
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro y hy
    simp only [A0, mem_image, mem_Icc] at hy
    rcases hy with ⟨a, ⟨j, ⟨hj0, hjm⟩, rfl⟩, rfl⟩
    have hy_mod : psi0 p (fMod p j) = ((2 * j + 1) ^ 2) % p := by
      unfold psi0 fMod
      have h1 : (4 * ((j * (j + 1)) % p) + 1) % p = (4 * (j * (j + 1)) + 1) % p := by
        simp [Nat.add_mod, Nat.mul_mod]
      rw [h1]
      congr 1
      ring
    rw [hy_mod]
    by_cases hjm_eq : j = m
    · subst hjm_eq
      have : 2 * m + 1 = p := by omega
      rw [this, sq, Nat.mul_mod_right]
      simp [Qall]
    · simp only [Qall, mem_insert]
      right
      rw [mem_Qset_iff hp4]
      refine ⟨?_, Nat.mod_lt _ hp.pos, ⟨((2 * j + 1 : ℕ) : ZMod p), by simp [ZMod.natCast_mod, sq]⟩⟩
      by_contra h0
      have hdvd : p ∣ (2 * j + 1) ^ 2 := Nat.dvd_of_mod_eq_zero (by omega)
      have hdvd1 : p ∣ 2 * j + 1 := hp.dvd_of_dvd_pow hdvd
      have := Nat.le_of_dvd (by omega) hdvd1
      omega
  · rw [Finset.card_image_of_injOn (psi0_injOn_A0 hp4)]
    unfold A0 Qall
    rw [Finset.card_image_of_injOn (fMod_injOn hp hp4),
      Finset.card_insert_of_notMem (zero_not_mem_Qset hp4), Qset_card hp4]
    simp

private lemma vander_A0_eq {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    vander (A0 p) (fun a => (a : ZMod p)) =
      (-1 : ZMod p) ^ invCount (A0 p) (psi0 p) * vander (Qset p) (fun q => (q : ZMod p)) := by
  have hp : p.Prime := Fact.out
  set m := (p - 1) / 2
  have hvi := vander_image_eq (A0 p) (psi0 p) (psi0_injOn_A0 hp4) (fun x => (x : ZMod p))
  rw [image_psi0_A0 hp4, vander_Qall_eq_vander_Qset hp4] at hvi
  have hlhs : vander (A0 p) (fun a => (psi0 p a : ZMod p)) =
      (4 : ZMod p) ^ (((A0 p ×ˢ A0 p).filter (fun x => x.1 < x.2)).card) *
        vander (A0 p) (fun a => (a : ZMod p)) := by
    unfold vander
    rw [← Finset.prod_const (4 : ZMod p), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    simp only [psi0, ZMod.natCast_mod]
    push_cast
    ring
  have hcard : 2 * ((A0 p ×ˢ A0 p).filter (fun x => x.1 < x.2)).card = (m + 1) * m := by
    have hA : (A0 p).card = m + 1 := by
      unfold A0
      rw [Finset.card_image_of_injOn (fMod_injOn hp hp4)]
      simp [m]
    have hpair : ∀ S : Finset ℕ, 2 * ((S ×ˢ S).filter (fun x => x.1 < x.2)).card =
        S.card * (S.card - 1) := by
      intro S
      have h1 : ((S ×ˢ S).filter (fun x => x.1 < x.2)).card =
          ((S ×ˢ S).filter (fun x => x.2 < x.1)).card := by
        refine Finset.card_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_
        · intro x hx; simp only [mem_filter, mem_product] at hx ⊢; exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩
        · intro x _ y _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
        · intro y hy; simp only [mem_filter, mem_product] at hy
          exact ⟨(y.2, y.1), by simp [hy.1.1, hy.1.2, hy.2], rfl⟩
      have hunion : ((S ×ˢ S).filter (fun x => x.1 < x.2)) ∪
          ((S ×ˢ S).filter (fun x => x.2 < x.1)) =
          (S ×ˢ S).filter (fun x => x.1 ≠ x.2) := by
        ext ⟨a, b⟩
        simp only [mem_union, mem_filter, mem_product]
        constructor
        · rintro (⟨h, hlt⟩ | ⟨h, hlt⟩) <;> exact ⟨h, by omega⟩
        · rintro ⟨h, hne⟩; rcases lt_or_gt_of_ne hne with h1 | h2
          · left; exact ⟨h, h1⟩
          · right; exact ⟨h, h2⟩
      have hdisj : Disjoint ((S ×ˢ S).filter (fun x => x.1 < x.2))
          ((S ×ˢ S).filter (fun x => x.2 < x.1)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [mem_filter] at hx1 hx2; omega
      have hdiag : ((S ×ˢ S).filter (fun x => x.1 = x.2)).card = S.card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx; simp only [mem_filter, mem_product] at hx; exact hx.1.1
        · intro x hx y hy h; simp only [mem_filter] at hx hy; exact Prod.ext h (hx.2.symm.trans (h.trans hy.2))
        · intro a ha; exact ⟨(a, a), by simp [ha], rfl⟩
      have hpart : ((S ×ˢ S).filter (fun x => x.1 ≠ x.2)).card +
          ((S ×ˢ S).filter (fun x => x.1 = x.2)).card = S.card * S.card := by
        have hdisj2 : Disjoint ((S ×ˢ S).filter (fun x => x.1 ≠ x.2))
            ((S ×ˢ S).filter (fun x => x.1 = x.2)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_filter] at hx1 hx2; exact hx1.2 hx2.2
        rw [← Finset.card_union_of_disjoint hdisj2]
        have hu2 : ((S ×ˢ S).filter (fun x => x.1 ≠ x.2)) ∪
            ((S ×ˢ S).filter (fun x => x.1 = x.2)) = S ×ˢ S := by
          ext x; simp only [mem_union, mem_filter]; tauto
        rw [hu2, Finset.card_product]
      have h2 := Finset.card_union_of_disjoint hdisj
      rw [hunion, ← h1] at h2
      have : S.card * S.card = S.card * (S.card - 1) + S.card := by
        cases hc : S.card with
        | zero => simp
        | succ k => simp [Nat.mul_succ]
      omega
    have := hpair (A0 p)
    rw [hA] at this
    simpa using this
  have h4pow : (4 : ZMod p) ^ (((A0 p ×ˢ A0 p).filter (fun x => x.1 < x.2)).card) = 1 := by
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
      have := Nat.le_of_dvd (by decide) hd
      omega
    have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
    set u := (p + 1) / 4
    have hu : m + 1 = 2 * u := by omega
    have hm2 : 2 * m = p - 1 := by omega
    have hexp : 2 * ((A0 p ×ˢ A0 p).filter (fun x => x.1 < x.2)).card = (p - 1) * u := by
      rw [hcard, hu]
      calc 2 * u * m = (2 * m) * u := by ring
        _ = (p - 1) * u := by rw [hm2]
    calc (4 : ZMod p) ^ (((A0 p ×ˢ A0 p).filter (fun x => x.1 < x.2)).card)
        = ((2 : ZMod p) ^ 2) ^ (((A0 p ×ˢ A0 p).filter (fun x => x.1 < x.2)).card) := by norm_num
      _ = (2 : ZMod p) ^ (2 * ((A0 p ×ˢ A0 p).filter (fun x => x.1 < x.2)).card) := by rw [← pow_mul]
      _ = (2 : ZMod p) ^ ((p - 1) * u) := by rw [hexp]
      _ = ((2 : ZMod p) ^ (p - 1)) ^ u := by rw [pow_mul]
      _ = 1 := by rw [hflt, one_pow]
  rw [hlhs, h4pow, one_mul] at hvi
  exact hvi

-- Step 5: Parity of invCount (A0 p) (psi0 p) and counts of Qset in quarters

private lemma invCount_psi0_eq {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    invCount (A0 p) (psi0 p) =
      ((Qall p ×ˢ Qall p).filter fun y => (y.1 + 3) % 4 < (y.2 + 3) % 4 ∧ y.2 < y.1).card := by
  have hp : p.Prime := Fact.out
  unfold invCount
  have hlt_A0 : ∀ a ∈ A0 p, a < p := by
    intro a ha
    simp only [A0, mem_image] at ha
    rcases ha with ⟨j, _, rfl⟩
    exact Nat.mod_lt _ hp.pos
  have hbucket : ∀ a : ℕ, a < p → (psi0 p a + 3) % 4 = (4 * a + 1) / p := by
    intro a ha
    unfold psi0
    have hdiv := Nat.div_add_mod (4 * a + 1) p
    set q := (4 * a + 1) / p
    have hq : q < 4 := by
      rw [Nat.div_lt_iff_lt_mul hp.pos]; omega
    interval_cases q <;> omega
  refine Finset.card_bij (fun x _ => (psi0 p x.1, psi0 p x.2)) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_product] at hx ⊢
    rcases hx with ⟨⟨hx1, hx2⟩, hlt, hgt⟩
    refine ⟨⟨?_, ?_⟩, ?_, hgt⟩
    · rw [← image_psi0_A0 hp4]; exact mem_image_of_mem _ hx1
    · rw [← image_psi0_A0 hp4]; exact mem_image_of_mem _ hx2
    · rw [hbucket x.1 (hlt_A0 x.1 hx1), hbucket x.2 (hlt_A0 x.2 hx2)]
      have h1 := Nat.div_add_mod (4 * x.1 + 1) p
      have h2 := Nat.div_add_mod (4 * x.2 + 1) p
      have hlt4 : 4 * x.1 + 1 < 4 * x.2 + 1 := by omega
      unfold psi0 at hgt
      by_contra hge
      have hle : (4 * x.2 + 1) / p ≤ (4 * x.1 + 1) / p := Nat.le_of_not_lt hge
      have hmul : p * ((4 * x.2 + 1) / p) ≤ p * ((4 * x.1 + 1) / p) := Nat.mul_le_mul_left p hle
      omega
  · intro x hx y hy hxy
    simp only [mem_filter, mem_product] at hx hy
    have h1 := (Prod.mk.inj hxy).1
    have h2 := (Prod.mk.inj hxy).2
    exact Prod.ext (psi0_injOn_A0 hp4 hx.1.1 hy.1.1 h1) (psi0_injOn_A0 hp4 hx.1.2 hy.1.2 h2)
  · intro y hy
    simp only [mem_filter, mem_product] at hy
    rcases hy with ⟨⟨hy1, hy2⟩, hb, hgt⟩
    rw [← image_psi0_A0 hp4, mem_image] at hy1 hy2
    rcases hy1 with ⟨a, ha, hae⟩
    rcases hy2 with ⟨b, hb_mem, hbe⟩
    refine ⟨(a, b), ?_, Prod.ext hae hbe⟩
    simp only [mem_filter, mem_product]
    rw [← hae, ← hbe] at hb hgt
    refine ⟨⟨ha, hb_mem⟩, ?_, hgt⟩
    rw [hbucket a (hlt_A0 a ha), hbucket b (hlt_A0 b hb_mem)] at hb
    have h1 := Nat.div_add_mod (4 * a + 1) p
    have h2 := Nat.div_add_mod (4 * b + 1) p
    have hm1 : (4 * a + 1) % p < p := Nat.mod_lt _ hp.pos
    have hmul : p * ((4 * a + 1) / p + 1) ≤ p * ((4 * b + 1) / p) := Nat.mul_le_mul_left p hb
    rw [mul_add, mul_one] at hmul
    omega

private lemma mu4_injOn_Qall {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    Set.InjOn (mu4 p) (Qall p) := by
  have hp : p.Prime := Fact.out
  have hlt : ∀ a ∈ Qall p, a < p := by
    intro a ha
    simp only [Qall, mem_insert] at ha
    rcases ha with rfl | ha
    · exact hp.pos
    · exact ((mem_Qset_iff hp4 a).mp ha).2.1
  intro a ha b hb hab
  have hz : (4 : ZMod p) * (a : ZMod p) = (4 : ZMod p) * (b : ZMod p) := by
    have : (((4 * a) % p : ℕ) : ZMod p) = (((4 * b) % p : ℕ) : ZMod p) :=
      congrArg (fun n : ℕ => (n : ZMod p)) hab
    simpa [ZMod.natCast_mod] using this
  have hab_z := mul_left_cancel₀ (four_ne_zero_zmod hp4) hz
  have hval := congrArg ZMod.val hab_z
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt a ha),
    Nat.mod_eq_of_lt (hlt b hb)] at hval
  exact hval

private lemma image_mu4_Qall {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    (Qall p).image (mu4 p) = Qall p := by
  have hp : p.Prime := Fact.out
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro y hy
    simp only [mem_image] at hy
    rcases hy with ⟨a, ha, rfl⟩
    simp only [Qall, mem_insert] at ha ⊢
    rcases ha with rfl | ha
    · left; simp [mu4]
    · right
      rw [mem_Qset_iff hp4] at ha ⊢
      rcases ha with ⟨ha0, hap, ⟨r, hr⟩⟩
      refine ⟨?_, Nat.mod_lt _ hp.pos, ⟨2 * r, ?_⟩⟩
      · refine Nat.pos_of_ne_zero (fun h0 => ?_)
        have hdvd : p ∣ 4 * a := Nat.dvd_of_mod_eq_zero h0
        rcases hp.dvd_mul.mp hdvd with h | h
        · have hle := Nat.le_of_dvd (by decide) h
          have h3 : p = 3 := by omega
          subst h3; exact absurd h (by decide)
        · have := Nat.le_of_dvd ha0 h; omega
      · simp only [mu4, ZMod.natCast_mod, Nat.cast_mul, hr]
        push_cast; ring
  · rw [Finset.card_image_of_injOn (mu4_injOn_Qall hp4)]

private lemma invCount_mu4_eq {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    invCount (Qall p) (mu4 p) =
      ((Qall p ×ˢ Qall p).filter fun y => y.1 % 4 < y.2 % 4 ∧ y.2 < y.1).card := by
  have hp : p.Prime := Fact.out
  have hlt_Q : ∀ a ∈ Qall p, a < p := by
    intro a ha
    simp only [Qall, mem_insert] at ha
    rcases ha with rfl | ha
    · exact hp.pos
    · exact ((mem_Qset_iff hp4 a).mp ha).2.1
  have hbucket : ∀ a : ℕ, a < p → (mu4 p a) % 4 = (4 * a) / p := by
    intro a ha
    unfold mu4
    have hdiv := Nat.div_add_mod (4 * a) p
    set q := (4 * a) / p
    have hq : q < 4 := by
      rw [Nat.div_lt_iff_lt_mul hp.pos]; omega
    interval_cases q <;> omega
  unfold invCount
  refine Finset.card_bij (fun x _ => (mu4 p x.1, mu4 p x.2)) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_product] at hx ⊢
    rcases hx with ⟨⟨hx1, hx2⟩, hlt, hgt⟩
    refine ⟨⟨?_, ?_⟩, ?_, hgt⟩
    · rw [← image_mu4_Qall hp4]; exact mem_image_of_mem _ hx1
    · rw [← image_mu4_Qall hp4]; exact mem_image_of_mem _ hx2
    · rw [hbucket x.1 (hlt_Q x.1 hx1), hbucket x.2 (hlt_Q x.2 hx2)]
      have h1 := Nat.div_add_mod (4 * x.1) p
      have h2 := Nat.div_add_mod (4 * x.2) p
      unfold mu4 at hgt
      by_contra hge
      have hle : (4 * x.2) / p ≤ (4 * x.1) / p := Nat.le_of_not_lt hge
      have hmul : p * ((4 * x.2) / p) ≤ p * ((4 * x.1) / p) := Nat.mul_le_mul_left p hle
      omega
  · intro x hx y hy hxy
    simp only [mem_filter, mem_product] at hx hy
    exact Prod.ext (mu4_injOn_Qall hp4 hx.1.1 hy.1.1 (Prod.mk.inj hxy).1)
      (mu4_injOn_Qall hp4 hx.1.2 hy.1.2 (Prod.mk.inj hxy).2)
  · intro y hy
    simp only [mem_filter, mem_product] at hy
    rcases hy with ⟨⟨hy1, hy2⟩, hb, hgt⟩
    rw [← image_mu4_Qall hp4, mem_image] at hy1 hy2
    rcases hy1 with ⟨a, ha, hae⟩
    rcases hy2 with ⟨b, hb_mem, hbe⟩
    refine ⟨(a, b), ?_, Prod.ext hae hbe⟩
    simp only [mem_filter, mem_product]
    rw [← hae, ← hbe] at hb hgt
    refine ⟨⟨ha, hb_mem⟩, ?_, hgt⟩
    rw [hbucket a (hlt_Q a ha), hbucket b (hlt_Q b hb_mem)] at hb
    have h1 := Nat.div_add_mod (4 * a) p
    have h2 := Nat.div_add_mod (4 * b) p
    have hm1 : (4 * a) % p < p := Nat.mod_lt _ hp.pos
    have hmul : p * ((4 * a) / p + 1) ≤ p * ((4 * b) / p) := Nat.mul_le_mul_left p hb
    rw [mul_add, mul_one] at hmul
    omega

private lemma exists_sq_two_or_neg_two {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    (p % 8 = 7 → IsSquare (2 : ZMod p)) ∧ (p % 8 = 3 → IsSquare (-2 : ZMod p)) := by
  have hp2 : p ≠ 2 := by omega
  have hsq2 : IsSquare (2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 7 := by
    have := ZMod.exists_sq_eq_two_iff hp2
    simpa [IsSquare, sq] using this
  have hsqn1 : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  constructor
  · intro h7; exact hsq2.mpr (Or.inr h7)
  · intro h3
    have hnot2 : ¬ IsSquare (2 : ZMod p) := by
      rw [hsq2]; omega
    have hleg2 : legendreSym p 2 = -1 := by
      exact (legendreSym.eq_neg_one_iff p).mpr (by simpa using hnot2)
    have hlegn1 : legendreSym p (-1) = -1 := by
      exact (legendreSym.eq_neg_one_iff p).mpr (by simpa using hsqn1)
    have hleg : legendreSym p (-2) = 1 := by
      have : (-2 : ℤ) = (-1) * 2 := by ring
      rw [this, legendreSym.mul, hlegn1, hleg2]; norm_num
    have hsq := (legendreSym.eq_one_iff p (by
      intro h
      have h2 : (-2 : ZMod p) = 0 := by simpa using h
      have : (2 : ZMod p) = 0 := by linear_combination -h2
      have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using this)); omega)).mp hleg
    simpa using hsq

private lemma invCount_mu4_even {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    invCount (Qall p) (mu4 p) % 2 = 0 := by
  have hp : p.Prime := Fact.out
  let c : ℕ := if p % 8 = 7 then 2 else p - 2
  have hc_sq : IsSquare (c : ZMod p) := by
    dsimp only [c]
    split_ifs with h7
    · exact (exists_sq_two_or_neg_two hp4).1 h7
    · have h3 : p % 8 = 3 := by omega
      have hcast : ((p - 2 : ℕ) : ZMod p) = (-2 : ZMod p) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]; norm_num
      rw [hcast]
      exact (exists_sq_two_or_neg_two hp4).2 h3
  have hc_ne : (c : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff c p).mp (by simpa using h)
    dsimp only [c] at hd
    split_ifs at hd with h7
    · have := Nat.le_of_dvd (by decide) hd; omega
    · have := Nat.le_of_dvd (by omega) hd; omega
  let g : ℕ → ℕ := fun a => (c * a) % p
  have hg_inj : Set.InjOn g (Qall p) := by
    have hlt : ∀ a ∈ Qall p, a < p := by
      intro a ha; simp only [Qall, mem_insert] at ha
      rcases ha with rfl | ha
      · exact hp.pos
      · exact ((mem_Qset_iff hp4 a).mp ha).2.1
    intro a ha b hb hab
    have hz : (c : ZMod p) * (a : ZMod p) = (c : ZMod p) * (b : ZMod p) := by
      have : (((c * a) % p : ℕ) : ZMod p) = (((c * b) % p : ℕ) : ZMod p) :=
        congrArg (fun n : ℕ => (n : ZMod p)) hab
      simpa [ZMod.natCast_mod] using this
    have hab_z := mul_left_cancel₀ hc_ne hz
    have hval := congrArg ZMod.val hab_z
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt a ha),
      Nat.mod_eq_of_lt (hlt b hb)] at hval
    exact hval
  have hg_img : (Qall p).image g = Qall p := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      simp only [mem_image] at hy
      rcases hy with ⟨a, ha, rfl⟩
      simp only [Qall, mem_insert] at ha ⊢
      rcases ha with rfl | ha
      · left; simp [g]
      · right
        rw [mem_Qset_iff hp4] at ha ⊢
        rcases ha with ⟨ha0, hap, ha_sq⟩
        refine ⟨?_, Nat.mod_lt _ hp.pos, ?_⟩
        · refine Nat.pos_of_ne_zero (fun h0 => ?_)
          dsimp only [g] at h0
          have hz : (c : ZMod p) * (a : ZMod p) = 0 := by
            have : (((c * a) % p : ℕ) : ZMod p) = 0 := by simp [h0]
            simpa [ZMod.natCast_mod] using this
          rcases mul_eq_zero.mp hz with h1 | h2
          · exact hc_ne h1
          · have := Nat.le_of_dvd ha0 ((ZMod.natCast_eq_zero_iff a p).mp h2); omega
        · rcases hc_sq with ⟨r, hr⟩
          rcases ha_sq with ⟨s, hs⟩
          refine ⟨r * s, ?_⟩
          simp only [g, ZMod.natCast_mod, Nat.cast_mul, hr, hs]
          ring
    · rw [Finset.card_image_of_injOn hg_inj]
  have hgg : ∀ a ∈ Qall p, (g ∘ g) a = mu4 p a := by
    intro a _
    simp only [Function.comp, g, mu4]
    have h1 : (c * ((c * a) % p)) % p = (c * c * a) % p := by
      simp [Nat.mul_mod, mul_assoc]
    rw [h1]
    have hcc : ((c * c : ℕ) : ZMod p) = (4 : ZMod p) := by
      dsimp only [c]
      split_ifs with h7
      · norm_num
      · rw [Nat.cast_mul, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
        ring
    have hz : (((c * c * a) % p : ℕ) : ZMod p) = (((4 * a) % p : ℕ) : ZMod p) := by
      simp only [ZMod.natCast_mod, Nat.cast_mul]
      rw [show (c : ZMod p) * (c : ZMod p) = (4 : ZMod p) by simpa using hcc]
      norm_num
    have hval := congrArg ZMod.val hz
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod, Nat.mod_mod] at hval
    exact hval
  have heq : invCount (Qall p) (mu4 p) = invCount (Qall p) (g ∘ g) := by
    unfold invCount
    congr 1
    ext x
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨h1, h2⟩, hlt, hgt⟩
      exact ⟨⟨h1, h2⟩, hlt, by rw [hgg x.1 h1, hgg x.2 h2]; exact hgt⟩
    · rintro ⟨⟨h1, h2⟩, hlt, hgt⟩
      exact ⟨⟨h1, h2⟩, hlt, by rw [← hgg x.1 h1, ← hgg x.2 h2]; exact hgt⟩
  rw [heq]
  exact invCount_comp_self_even (Qall p) g hg_inj hg_img

private lemma invCount_psi0_mod_two {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    invCount (A0 p) (psi0 p) % 2 = ((Qall p).filter (fun x => x % 4 = 0)).card % 2 := by
  rw [invCount_psi0_eq hp4]
  have hmu := invCount_mu4_even hp4
  rw [invCount_mu4_eq hp4] at hmu
  set S := Qall p
  set B0 := S.filter (fun x => x % 4 = 0)
  set B1 := S.filter (fun x => x % 4 ≠ 0)
  set Same := (B1 ×ˢ B1).filter (fun y => y.1 % 4 < y.2 % 4 ∧ y.2 < y.1)
  set CrossPsi := (B1 ×ˢ B0).filter (fun y => y.2 < y.1)
  set CrossMu := (B0 ×ˢ B1).filter (fun y => y.2 < y.1)
  have hpsi_split : ((S ×ˢ S).filter fun y => (y.1 + 3) % 4 < (y.2 + 3) % 4 ∧ y.2 < y.1) =
      Same ∪ CrossPsi := by
    ext ⟨a, b⟩
    simp only [Same, CrossPsi, B0, B1, mem_union, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨ha, hb⟩, h1, h2⟩
      by_cases hb0 : b % 4 = 0
      · right; exact ⟨⟨⟨ha, by omega⟩, ⟨hb, hb0⟩⟩, h2⟩
      · left; exact ⟨⟨⟨ha, by omega⟩, ⟨hb, hb0⟩⟩, by omega, h2⟩
    · rintro (⟨⟨⟨ha, ha1⟩, ⟨hb, hb1⟩⟩, h1, h2⟩ | ⟨⟨⟨ha, ha1⟩, ⟨hb, hb0⟩⟩, h2⟩)
      · exact ⟨⟨ha, hb⟩, by omega, h2⟩
      · exact ⟨⟨ha, hb⟩, by omega, h2⟩
  have hmu_split : ((S ×ˢ S).filter fun y => y.1 % 4 < y.2 % 4 ∧ y.2 < y.1) =
      Same ∪ CrossMu := by
    ext ⟨a, b⟩
    simp only [Same, CrossMu, B0, B1, mem_union, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨ha, hb⟩, h1, h2⟩
      by_cases ha0 : a % 4 = 0
      · right; exact ⟨⟨⟨ha, ha0⟩, ⟨hb, by omega⟩⟩, h2⟩
      · left; exact ⟨⟨⟨ha, ha0⟩, ⟨hb, by omega⟩⟩, h1, h2⟩
    · rintro (⟨⟨⟨ha, ha1⟩, ⟨hb, hb1⟩⟩, h1, h2⟩ | ⟨⟨⟨ha, ha0⟩, ⟨hb, hb1⟩⟩, h2⟩)
      · exact ⟨⟨ha, hb⟩, h1, h2⟩
      · exact ⟨⟨ha, hb⟩, by omega, h2⟩
  have hdisj1 : Disjoint Same CrossPsi := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Same, CrossPsi, B0, B1, mem_filter, mem_product] at h1 h2
    exact h1.1.2.2 h2.1.2.2
  have hdisj2 : Disjoint Same CrossMu := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Same, CrossMu, B0, B1, mem_filter, mem_product] at h1 h2
    exact h1.1.1.2 h2.1.1.2
  have hcross_sum : CrossPsi.card + CrossMu.card = B0.card * B1.card := by
    have hswap : CrossPsi.card = ((B0 ×ˢ B1).filter (fun y => y.1 < y.2)).card := by
      refine Finset.card_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_
      · intro x hx; simp only [CrossPsi, mem_filter, mem_product] at hx ⊢
        exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩
      · intro x _ y _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro y hy; simp only [mem_filter, mem_product] at hy
        exact ⟨(y.2, y.1), by simp [CrossPsi, hy.1.1, hy.1.2, hy.2], rfl⟩
    rw [hswap]
    have hdisj3 : Disjoint ((B0 ×ˢ B1).filter (fun y => y.1 < y.2)) CrossMu := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [CrossMu, mem_filter] at h1 h2; omega
    rw [← Finset.card_union_of_disjoint hdisj3]
    have hu : ((B0 ×ˢ B1).filter (fun y => y.1 < y.2)) ∪ CrossMu = B0 ×ˢ B1 := by
      ext ⟨a, b⟩
      simp only [CrossMu, B0, B1, mem_union, mem_filter, mem_product]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hne : a ≠ b := fun heq => by subst heq; exact h.2.2 h.1.2
        rcases lt_or_gt_of_ne hne with h1 | h2
        · left; exact ⟨h, h1⟩
        · right; exact ⟨h, h2⟩
    rw [hu, Finset.card_product]
  have htot : B0.card + B1.card = (p + 1) / 2 := by
    have hdisj4 : Disjoint B0 B1 := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [B0, B1, mem_filter] at h1 h2; exact h2.2 h1.2
    rw [← Finset.card_union_of_disjoint hdisj4]
    have hu : B0 ∪ B1 = S := by ext x; simp only [B0, B1, mem_union, mem_filter]; tauto
    rw [hu]
    unfold S Qall
    rw [Finset.card_insert_of_notMem (zero_not_mem_Qset hp4), Qset_card hp4]
    omega
  rw [hpsi_split, Finset.card_union_of_disjoint hdisj1]
  rw [hmu_split, Finset.card_union_of_disjoint hdisj2] at hmu
  -- (p + 1) / 2 is even, so B0.card * B1.card ≡ B0.card (mod 2)
  have hprod_mod : (B0.card * B1.card) % 2 = B0.card % 2 := by
    have hev : ((p + 1) / 2) % 2 = 0 := by omega
    have hsame : B0.card % 2 = B1.card % 2 := by omega
    rw [Nat.mul_mod, ← hsame]
    cases Nat.mod_two_eq_zero_or_one B0.card with
    | inl h => simp [h]
    | inr h => simp [h]
  omega

-- Step 6: Quarter counts of Qset and Mordell's sign for ((p - 1) / 2)!

private def Qquarter (p r : ℕ) : Finset ℕ := (Qset p).filter (fun q => (4 * q) / p = r)

private lemma mem_Qset_compl {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) (x : ℕ)
    (hx0 : 0 < x) (hxp : x < p) :
    x ∈ Qset p ↔ (p - x) ∉ Qset p := by
  have hsqn1 : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have hcast : ((p - x : ℕ) : ZMod p) = -(x : ZMod p) := by
    rw [Nat.cast_sub (le_of_lt hxp), ZMod.natCast_self, zero_sub]
  have hxne : (x : ZMod p) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd hx0 ((ZMod.natCast_eq_zero_iff x p).mp h)
    omega
  rw [mem_Qset_iff hp4, mem_Qset_iff hp4, hcast]
  constructor
  · rintro ⟨_, _, ⟨r, hr⟩⟩ ⟨_, _, ⟨s, hs⟩⟩
    have hrne : r ≠ 0 := fun h => by rw [h, mul_zero] at hr; exact hxne hr
    exact hsqn1 ⟨s * r⁻¹, by
      calc (-1 : ZMod p) = -(r * r) * (r⁻¹ * r⁻¹) := by field_simp [hrne]
        _ = (s * s) * (r⁻¹ * r⁻¹) := by rw [← hr, hs]
        _ = (s * r⁻¹) * (s * r⁻¹) := by ring⟩
  · intro hnot
    refine ⟨hx0, hxp, ?_⟩
    by_contra hnsq
    have hnsq_neg : ¬ IsSquare (-(x : ZMod p)) := fun h => hnot ⟨by omega, by omega, h⟩
    have hlegx : legendreSym p (x : ℤ) = -1 :=
      (legendreSym.eq_neg_one_iff p).mpr (by simpa using hnsq)
    have hlegn1 : legendreSym p (-1) = -1 :=
      (legendreSym.eq_neg_one_iff p).mpr (by simpa using hsqn1)
    have hlegnx : legendreSym p (-(x : ℤ)) = 1 := by
      rw [show (-(x : ℤ)) = (-1) * (x : ℤ) by ring, legendreSym.mul, hlegn1, hlegx]; norm_num
    have hsq := (legendreSym.eq_one_iff p (by simpa using neg_ne_zero.mpr hxne)).mp hlegnx
    exact hnsq_neg (by simpa using hsq)

private lemma Qquarter_zero_add_one {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    (Qquarter p 0).card + 1 = ((Qall p).filter (fun x => x % 4 = 0)).card := by
  have hp : p.Prime := Fact.out
  have h1 : ((Qall p).filter (fun x => x % 4 = 0)) =
      insert 0 ((Qset p).filter (fun x => x % 4 = 0)) := by
    unfold Qall
    rw [Finset.filter_insert]
    simp
  rw [h1, Finset.card_insert_of_notMem (by
    simp only [mem_filter]; intro h; exact zero_not_mem_Qset hp4 h.1)]
  congr 1
  unfold Qquarter
  refine Finset.card_bij (fun q _ => 4 * q) ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter] at hq ⊢
    rcases hq with ⟨hq_mem, hq0⟩
    have hlt : 4 * q < p := by
      have hd := Nat.div_add_mod (4 * q) p
      rw [hq0] at hd
      have hmod : (4 * q) % p < p := Nat.mod_lt _ hp.pos
      omega
    rw [mem_Qset_iff hp4] at hq_mem ⊢
    rcases hq_mem with ⟨hqpos, _, ⟨r, hr⟩⟩
    exact ⟨⟨by omega, hlt, ⟨2 * r, by push_cast; rw [hr]; ring⟩⟩, by omega⟩
  · intro a _ b _ h; omega
  · intro y hy
    simp only [mem_filter] at hy
    rcases hy with ⟨hy_mem, hy4⟩
    rw [mem_Qset_iff hp4] at hy_mem
    rcases hy_mem with ⟨hy0, hyp, ⟨r, hr⟩⟩
    refine ⟨y / 4, ?_, by omega⟩
    simp only [mem_filter]
    have hq_mem : y / 4 ∈ Qset p := by
      rw [mem_Qset_iff hp4]
      refine ⟨by omega, by omega, ⟨r * (2 : ZMod p)⁻¹, ?_⟩⟩
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)); omega
      have hy_eq : (4 : ZMod p) * ((y / 4 : ℕ) : ZMod p) = (y : ZMod p) := by
        have hnat : 4 * (y / 4) = y := by omega
        simpa [Nat.cast_mul] using congrArg (fun n : ℕ => (n : ZMod p)) hnat
      calc ((y / 4 : ℕ) : ZMod p)
          = ((4 : ZMod p) * ((y / 4 : ℕ) : ZMod p)) * ((2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹) := by
            field_simp [h2ne]; ring
        _ = (r * r) * ((2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹) := by rw [hy_eq, hr]
        _ = (r * (2 : ZMod p)⁻¹) * (r * (2 : ZMod p)⁻¹) := by ring
    refine ⟨hq_mem, ?_⟩
    rw [show 4 * (y / 4) = y by omega]
    exact Nat.div_eq_of_lt hyp

private lemma Qquarter_pair_sums {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    (Qquarter p 0).card + (Qquarter p 3).card = (p - 3) / 4 ∧
    (Qquarter p 1).card + (Qquarter p 2).card = (p + 1) / 4 := by
  have hp : p.Prime := Fact.out
  have hcompl : ∀ r : ℕ, r < 4 →
      (Qquarter p r).card + (Qquarter p (3 - r)).card =
        ((Finset.Icc 1 (p - 1)).filter (fun x => (4 * x) / p = r)).card := by
    intro r hr
    have hsub : Qquarter p r =
        (Finset.Icc 1 (p - 1)).filter (fun x => (4 * x) / p = r ∧ x ∈ Qset p) := by
      ext x
      simp only [Qquarter, mem_filter, mem_Icc]
      constructor
      · rintro ⟨hx, h4⟩
        have hx' := (mem_Qset_iff hp4 x).mp hx
        exact ⟨⟨by omega, by omega⟩, h4, hx⟩
      · rintro ⟨_, h4, hx⟩; exact ⟨hx, h4⟩
    have hbij : (Qquarter p (3 - r)).card =
        ((Finset.Icc 1 (p - 1)).filter (fun x => (4 * x) / p = r ∧ x ∉ Qset p)).card := by
      refine Finset.card_bij (fun x _ => p - x) ?_ ?_ ?_
      · intro x hx
        simp only [Qquarter, mem_filter, mem_Icc] at hx ⊢
        rcases hx with ⟨hxQ, h4⟩
        have hx' := (mem_Qset_iff hp4 x).mp hxQ
        refine ⟨⟨by omega, by omega⟩, ?_, fun h => ((mem_Qset_compl hp4 x hx'.1 hx'.2.1).mp hxQ) h⟩
        have h1 : 4 * x = p * (3 - r) + (4 * x) % p := by
          have := Nat.div_add_mod (4 * x) p; rw [h4] at this; exact this.symm
        have hmod_pos : 0 < (4 * x) % p := by
          refine Nat.pos_of_ne_zero (fun h0 => ?_)
          have hd : p ∣ 4 * x := Nat.dvd_of_mod_eq_zero h0
          rcases hp.dvd_mul.mp hd with h | h
          · have hle := Nat.le_of_dvd (by decide) h
            have h3 : p = 3 := by omega
            subst h3; exact absurd h (by decide)
          · have := Nat.le_of_dvd hx'.1 h; omega
        have hmod_lt : (4 * x) % p < p := Nat.mod_lt _ hp.pos
        have h2 : 4 * (p - x) = p * r + (p - (4 * x) % p) := by
          zify [le_of_lt hx'.2.1, le_of_lt hmod_lt, show r ≤ 3 by omega] at h1 ⊢
          linarith
        rw [h2, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
      · intro a ha b hb hab
        simp only [Qquarter, mem_filter] at ha hb
        have ha' := (mem_Qset_iff hp4 a).mp ha.1
        have hb' := (mem_Qset_iff hp4 b).mp hb.1
        omega
      · intro y hy
        simp only [mem_filter, mem_Icc] at hy
        rcases hy with ⟨⟨hy1, hyp⟩, h4, hnot⟩
        refine ⟨p - y, ?_, by omega⟩
        simp only [Qquarter, mem_filter]
        have hmem : p - y ∈ Qset p := by
          by_contra hc
          exact hnot ((mem_Qset_compl hp4 y (by omega) (by omega)).mpr hc)
        refine ⟨hmem, ?_⟩
        have h1 : 4 * y = p * r + (4 * y) % p := by
          have := Nat.div_add_mod (4 * y) p; rw [h4] at this; exact this.symm
        have hmod_pos : 0 < (4 * y) % p := by
          refine Nat.pos_of_ne_zero (fun h0 => ?_)
          have hd : p ∣ 4 * y := Nat.dvd_of_mod_eq_zero h0
          rcases hp.dvd_mul.mp hd with h | h
          · have hle := Nat.le_of_dvd (by decide) h
            have h3 : p = 3 := by omega
            subst h3; exact absurd h (by decide)
          · have := Nat.le_of_dvd (by omega) h; omega
        have hmod_lt : (4 * y) % p < p := Nat.mod_lt _ hp.pos
        have h2 : 4 * (p - y) = p * (3 - r) + (p - (4 * y) % p) := by
          zify [show y ≤ p by omega, le_of_lt hmod_lt, show r ≤ 3 by omega] at h1 ⊢
          linarith
        rw [h2, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
    rw [hsub, hbij]
    have hdisj : Disjoint
        ((Finset.Icc 1 (p - 1)).filter (fun x => (4 * x) / p = r ∧ x ∈ Qset p))
        ((Finset.Icc 1 (p - 1)).filter (fun x => (4 * x) / p = r ∧ x ∉ Qset p)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [mem_filter] at h1 h2; exact h2.2.2 h1.2.2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext x
    simp only [mem_union, mem_filter]
    tauto
  constructor
  · have h0 := hcompl 0 (by omega)
    rw [h0]
    have heq : (Finset.Icc 1 (p - 1)).filter (fun x => (4 * x) / p = 0) =
        Finset.Icc 1 ((p - 3) / 4) := by
      ext x
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨hx1, hxp⟩, h4⟩
        have hd := Nat.div_add_mod (4 * x) p
        rw [h4] at hd
        have hlt : (4 * x) % p < p := Nat.mod_lt _ hp.pos
        omega
      · rintro ⟨hx1, hx2⟩
        exact ⟨⟨hx1, by omega⟩, Nat.div_eq_of_lt (by omega)⟩
    rw [heq]; simp
  · have h1 := hcompl 1 (by omega)
    rw [h1]
    have heq : (Finset.Icc 1 (p - 1)).filter (fun x => (4 * x) / p = 1) =
        Finset.Icc ((p - 3) / 4 + 1) ((p - 1) / 2) := by
      ext x
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨hx1, hxp⟩, h4⟩
        have hd := Nat.div_add_mod (4 * x) p
        rw [h4] at hd
        have hlt : (4 * x) % p < p := Nat.mod_lt _ hp.pos
        omega
      · rintro ⟨hx1, hx2⟩
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hsub : 4 * x = p * 1 + (4 * x - p) := by omega
        rw [hsub, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
    rw [heq, Nat.card_Icc]; omega

private lemma sum_Qset_mul_four {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    3 * (∑ q ∈ Qset p, q) =
      p * ((Qquarter p 1).card + 2 * (Qquarter p 2).card + 3 * (Qquarter p 3).card) := by
  have hp : p.Prime := Fact.out
  have hsum_mod : ∑ q ∈ Qset p, (4 * q) % p = ∑ q ∈ Qset p, q := by
    have hinj : Set.InjOn (mu4 p) (Qset p) :=
      (mu4_injOn_Qall hp4).mono (by intro x hx; exact mem_insert_of_mem hx)
    have himg : (Qset p).image (mu4 p) = Qset p := by
      have h0 : 0 ∉ Qset p := zero_not_mem_Qset hp4
      have h1 := image_mu4_Qall hp4
      unfold Qall at h1
      rw [Finset.image_insert, show mu4 p 0 = 0 by simp [mu4]] at h1
      have h0_not : 0 ∉ (Qset p).image (mu4 p) := by
        simp only [mem_image]; rintro ⟨q, hq, hq0⟩
        have hq' := (mem_Qset_iff hp4 q).mp hq
        have hd : p ∣ 4 * q := Nat.dvd_of_mod_eq_zero hq0
        rcases hp.dvd_mul.mp hd with h | h
        · have hle := Nat.le_of_dvd (by decide) h
          have h3 : p = 3 := by omega
          subst h3; exact absurd h (by decide)
        · have := Nat.le_of_dvd hq'.1 h; omega
      ext x
      have hx := Finset.ext_iff.mp h1 x
      simp only [mem_insert] at hx
      by_cases hx0 : x = 0
      · subst hx0; simp [h0, h0_not]
      · simpa [hx0] using hx
    calc ∑ q ∈ Qset p, (4 * q) % p
        = ∑ q ∈ Qset p, id (mu4 p q) := rfl
      _ = ∑ y ∈ (Qset p).image (mu4 p), id y := (Finset.sum_image (fun a ha b hb h => hinj ha hb h)).symm
      _ = ∑ q ∈ Qset p, q := by rw [himg]; rfl
  have hdiv_sum : 4 * (∑ q ∈ Qset p, q) =
      p * (∑ q ∈ Qset p, (4 * q) / p) + ∑ q ∈ Qset p, (4 * q) % p := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => (Nat.div_add_mod (4 * q) p).symm
  have hpart : ∑ q ∈ Qset p, (4 * q) / p =
      (Qquarter p 1).card + 2 * (Qquarter p 2).card + 3 * (Qquarter p 3).card := by
    have hlt4 : ∀ q ∈ Qset p, (4 * q) / p ∈ Finset.range 4 := by
      intro q hq
      have hqp := ((mem_Qset_iff hp4 q).mp hq).2.1
      rw [mem_range, Nat.div_lt_iff_lt_mul hp.pos]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hlt4]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hc : ∀ r : ℕ, ∑ x ∈ (Qset p).filter (fun q => (4 * q) / p = r), (4 * x) / p =
        r * (Qquarter p r).card := by
      intro r
      calc ∑ x ∈ (Qset p).filter (fun q => (4 * q) / p = r), (4 * x) / p
          = ∑ _x ∈ Qquarter p r, r := Finset.sum_congr rfl fun x hx => (mem_filter.mp hx).2
        _ = r * (Qquarter p r).card := by simp [mul_comm]
    rw [hc 0, hc 1, hc 2, hc 3]
    ring
  rw [hsum_mod, hpart] at hdiv_sum
  omega

private lemma Qset_mul_c_sum {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) (c : ℕ)
    (hc_sq : IsSquare (c : ZMod p)) (hc_ne : (c : ZMod p) ≠ 0) :
    ∑ q ∈ Qset p, (c * q) % p = ∑ q ∈ Qset p, q := by
  have hp : p.Prime := Fact.out
  let g : ℕ → ℕ := fun a => (c * a) % p
  have hinj : Set.InjOn g (Qset p) := by
    intro a ha b hb hab
    have ha' := (mem_Qset_iff hp4 a).mp ha
    have hb' := (mem_Qset_iff hp4 b).mp hb
    have hz : (c : ZMod p) * (a : ZMod p) = (c : ZMod p) * (b : ZMod p) := by
      have : (((c * a) % p : ℕ) : ZMod p) = (((c * b) % p : ℕ) : ZMod p) :=
        congrArg (fun n : ℕ => (n : ZMod p)) hab
      simpa [ZMod.natCast_mod] using this
    have hval := congrArg ZMod.val (mul_left_cancel₀ hc_ne hz)
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha'.2.1,
      Nat.mod_eq_of_lt hb'.2.1] at hval
    exact hval
  have himg : (Qset p).image g = Qset p := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      simp only [mem_image] at hy
      rcases hy with ⟨a, ha, rfl⟩
      rw [mem_Qset_iff hp4] at ha ⊢
      rcases ha with ⟨ha0, hap, ha_sq⟩
      refine ⟨Nat.pos_of_ne_zero (fun h0 => ?_), Nat.mod_lt _ hp.pos, ?_⟩
      · dsimp only [g] at h0
        have hz : (c : ZMod p) * (a : ZMod p) = 0 := by
          have : (((c * a) % p : ℕ) : ZMod p) = 0 := by simp [h0]
          simpa [ZMod.natCast_mod] using this
        rcases mul_eq_zero.mp hz with h1 | h2
        · exact hc_ne h1
        · have := Nat.le_of_dvd ha0 ((ZMod.natCast_eq_zero_iff a p).mp h2); omega
      · rcases hc_sq with ⟨r, hr⟩
        rcases ha_sq with ⟨s, hs⟩
        exact ⟨r * s, by simp only [g, ZMod.natCast_mod, Nat.cast_mul, hr, hs]; ring⟩
    · rw [Finset.card_image_of_injOn hinj]
  calc ∑ q ∈ Qset p, (c * q) % p
      = ∑ q ∈ Qset p, id (g q) := rfl
    _ = ∑ y ∈ (Qset p).image g, id y := (Finset.sum_image (fun a ha b hb h => hinj ha hb h)).symm
    _ = ∑ q ∈ Qset p, q := by rw [himg]; rfl

private lemma c0_mod_8_eq_3 {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 3) :
    ((Qall p).filter (fun x => x % 4 = 0)).card = 1 + (p - 3) / 8 := by
  have hp : p.Prime := Fact.out
  have hp4 : p % 4 = 3 := by omega
  have hne : ((p - 2 : ℕ) : ZMod p) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (p - 2) p).mp h)
    omega
  have hsq : IsSquare (((p - 2 : ℕ) : ZMod p)) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    simpa using (exists_sq_two_or_neg_two hp4).2 hp8
  have hsum := Qset_mul_c_sum hp4 (p - 2) hsq hne
  have hstep : ∀ q ∈ Qset p, ((p - 2) * q) % p + 2 * q =
      p * (if (4 * q) / p < 2 then 1 else 2) := by
    intro q hq
    have hq' := (mem_Qset_iff hp4 q).mp hq
    have hdiv := Nat.div_add_mod (4 * q) p
    set r := (4 * q) / p with hr_def
    have hr : r < 4 := by rw [hr_def, Nat.div_lt_iff_lt_mul hp.pos]; omega
    have hmod_lt : (4 * q) % p < p := Nat.mod_lt _ hp.pos
    have h2lt : r < 2 ↔ 2 * q < p := by
      interval_cases r <;> omega
    split_ifs with h
    · have h2q : 2 * q < p := h2lt.mp h
      have hmod : ((p - 2) * q) % p = p - 2 * q := by
        have heq : (p - 2) * q = p * (q - 1) + (p - 2 * q) := by
          zify [show 2 ≤ p by omega, show 1 ≤ q by omega, le_of_lt h2q]; ring
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h2q : p < 2 * q := by
        have hge : p ≤ 2 * q := Nat.le_of_not_lt (fun hc => h (h2lt.mpr hc))
        have hne2 : p ≠ 2 * q := by omega
        omega
      have hmod : ((p - 2) * q) % p = 2 * p - 2 * q := by
        have heq : (p - 2) * q = p * (q - 2) + (2 * p - 2 * q) := by
          zify [show 2 ≤ p by omega, show 2 ≤ q by omega, show 2 * q ≤ 2 * p by omega]; ring
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
  have htot : 3 * (∑ q ∈ Qset p, q) =
      p * ((Qquarter p 0).card + (Qquarter p 1).card +
        2 * (Qquarter p 2).card + 2 * (Qquarter p 3).card) := by
    have h1 : (∑ q ∈ Qset p, ((p - 2) * q) % p) + 2 * (∑ q ∈ Qset p, q) =
        p * ∑ q ∈ Qset p, (if (4 * q) / p < 2 then 1 else 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q hq => hstep q hq
    rw [hsum] at h1
    have h2 : ∑ q ∈ Qset p, (if (4 * q) / p < 2 then 1 else 2) =
        (Qquarter p 0).card + (Qquarter p 1).card +
          2 * (Qquarter p 2).card + 2 * (Qquarter p 3).card := by
      have hlt4 : ∀ q ∈ Qset p, (4 * q) / p ∈ Finset.range 4 := by
        intro q hq
        have hqp := ((mem_Qset_iff hp4 q).mp hq).2.1
        rw [mem_range, Nat.div_lt_iff_lt_mul hp.pos]; omega
      rw [← Finset.sum_fiberwise_of_maps_to hlt4]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have hc : ∀ r : ℕ, ∑ x ∈ (Qset p).filter (fun q => (4 * q) / p = r),
          (if (4 * x) / p < 2 then 1 else 2) =
          (if r < 2 then 1 else 2) * (Qquarter p r).card := by
        intro r
        calc ∑ x ∈ (Qset p).filter (fun q => (4 * q) / p = r), (if (4 * x) / p < 2 then 1 else 2)
            = ∑ _x ∈ Qquarter p r, (if r < 2 then 1 else 2) :=
              Finset.sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
          _ = (if r < 2 then 1 else 2) * (Qquarter p r).card := by simp [mul_comm]
      rw [hc 0, hc 1, hc 2, hc 3]
      norm_num
    rw [h2] at h1
    omega
  have h4 := sum_Qset_mul_four hp4
  have hcancel : (Qquarter p 0).card + (Qquarter p 1).card +
      2 * (Qquarter p 2).card + 2 * (Qquarter p 3).card =
      (Qquarter p 1).card + 2 * (Qquarter p 2).card + 3 * (Qquarter p 3).card :=
    Nat.eq_of_mul_eq_mul_left hp.pos (htot.symm.trans h4)
  have hpair := (Qquarter_pair_sums hp4).1
  have hq0 := Qquarter_zero_add_one hp4
  omega

private lemma c0_mod_8_eq_7 {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 7) :
    ((Qall p).filter (fun x => x % 4 = 0)).card % 2 =
      (((Qquarter p 2).card + (Qquarter p 3).card) + (p + 1) / 8) % 2 := by
  have hp : p.Prime := Fact.out
  have hp4 : p % 4 = 3 := by omega
  have hne : ((2 : ℕ) : ZMod p) ≠ 0 := by
    intro h; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h); omega
  have hsq : IsSquare (((2 : ℕ) : ZMod p)) := by simpa using (exists_sq_two_or_neg_two hp4).1 hp8
  have hsum := Qset_mul_c_sum hp4 2 hsq hne
  have hdiv_sum : 2 * (∑ q ∈ Qset p, q) =
      p * (∑ q ∈ Qset p, (2 * q) / p) + ∑ q ∈ Qset p, (2 * q) % p := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => (Nat.div_add_mod (2 * q) p).symm
  rw [hsum] at hdiv_sum
  have h2q : ∑ q ∈ Qset p, (2 * q) / p = (Qquarter p 2).card + (Qquarter p 3).card := by
    have hlt4 : ∀ q ∈ Qset p, (4 * q) / p ∈ Finset.range 4 := by
      intro q hq
      have hqp := ((mem_Qset_iff hp4 q).mp hq).2.1
      rw [mem_range, Nat.div_lt_iff_lt_mul hp.pos]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hlt4]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hc : ∀ r : ℕ, r < 4 → ∑ x ∈ (Qset p).filter (fun q => (4 * q) / p = r), (2 * x) / p =
        (if r < 2 then 0 else 1) * (Qquarter p r).card := by
      intro r hr
      calc ∑ x ∈ (Qset p).filter (fun q => (4 * q) / p = r), (2 * x) / p
          = ∑ _x ∈ Qquarter p r, (if r < 2 then 0 else 1) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have h4x : (4 * x) / p = r := (mem_filter.mp hx).2
            have hd := Nat.div_add_mod (4 * x) p
            rw [h4x] at hd
            have hm : (4 * x) % p < p := Nat.mod_lt _ hp.pos
            have hd2 := Nat.div_add_mod (2 * x) p
            have hm2 : (2 * x) % p < p := Nat.mod_lt _ hp.pos
            set q2 := (2 * x) / p with hq2_def
            have hq2 : q2 < 2 := by
              have hxp := ((mem_Qset_iff hp4 x).mp (mem_filter.mp hx).1).2.1
              rw [hq2_def, Nat.div_lt_iff_lt_mul hp.pos]; omega
            interval_cases r <;> interval_cases q2 <;> simp only [Nat.reduceLT, ↓reduceIte] <;> omega
        _ = (if r < 2 then 0 else 1) * (Qquarter p r).card := by simp [mul_comm]
    rw [hc 0 (by omega), hc 1 (by omega), hc 2 (by omega), hc 3 (by omega)]
    norm_num
  rw [h2q] at hdiv_sum
  have h3 := sum_Qset_mul_four hp4
  have h3' : 3 * (∑ q ∈ Qset p, q) = p * (3 * ((Qquarter p 2).card + (Qquarter p 3).card)) := by
    have : ∑ q ∈ Qset p, q = p * ((Qquarter p 2).card + (Qquarter p 3).card) := by omega
    rw [this]; ring
  have hcancel : (Qquarter p 1).card + 2 * (Qquarter p 2).card + 3 * (Qquarter p 3).card =
      3 * ((Qquarter p 2).card + (Qquarter p 3).card) :=
    Nat.eq_of_mul_eq_mul_left hp.pos (h3.symm.trans h3')
  have hpairs := Qquarter_pair_sums hp4
  have hq0 := Qquarter_zero_add_one hp4
  omega

private lemma m_factorial_eq_neg_one_pow_gt {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    (((p - 1) / 2).factorial : ZMod p) =
      (-1 : ZMod p) ^ ((Qquarter p 2).card + (Qquarter p 3).card) := by
  have hp : p.Prime := Fact.out
  set m := (p - 1) / 2
  have hfac : (m.factorial : ZMod p) = ∏ j ∈ Finset.Icc 1 m, (j : ZMod p) := by
    have : m.factorial = ∏ j ∈ Finset.Icc 1 m, j := by
      clear * -
      induction m with
      | zero => simp
      | succ k ih => rw [Nat.factorial_succ, Finset.prod_Icc_succ_top (by omega), ih, mul_comm]
    simpa [Nat.cast_prod] using congrArg (fun n : ℕ => (n : ZMod p)) this
  rw [hfac]
  let phi : ℕ → ℕ := fun q => if 2 * q < p then q else p - q
  have hprod : ∏ j ∈ Finset.Icc 1 m, (j : ZMod p) = ∏ q ∈ Qset p, (phi q : ZMod p) := by
    refine (Finset.prod_nbij phi ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro q hq
      have hq' := (mem_Qset_iff hp4 q).mp hq
      simp only [mem_Icc, phi]
      split_ifs <;> omega
    · intro a ha b hb hab
      have ha' := (mem_Qset_iff hp4 a).mp ha
      have hb' := (mem_Qset_iff hp4 b).mp hb
      dsimp only [phi] at hab
      split_ifs at hab with h1 h2 h2
      · exact hab
      · exfalso
        have hba : b = p - a := by omega
        subst hba
        exact ((mem_Qset_compl hp4 a ha'.1 ha'.2.1).mp ha) hb
      · exfalso
        have hab' : a = p - b := by omega
        subst hab'
        exact ((mem_Qset_compl hp4 b hb'.1 hb'.2.1).mp hb) ha
      · omega
    · intro j hj
      simp only [mem_coe, mem_Icc] at hj
      by_cases hjQ : j ∈ Qset p
      · refine ⟨j, hjQ, ?_⟩
        dsimp only [phi]; rw [if_pos (by omega)]
      · have hmem : p - j ∈ Qset p := by
          by_contra hc
          exact hjQ ((mem_Qset_compl hp4 j (by omega) (by omega)).mpr hc)
        refine ⟨p - j, hmem, ?_⟩
        dsimp only [phi]; rw [if_neg (by omega)]; omega
  rw [hprod]
  have hterm : ∀ q ∈ Qset p, (phi q : ZMod p) =
      (if 2 * q < p then (1 : ZMod p) else -1) * (q : ZMod p) := by
    intro q hq
    have hq' := (mem_Qset_iff hp4 q).mp hq
    dsimp only [phi]
    split_ifs
    · simp
    · rw [Nat.cast_sub (le_of_lt hq'.2.1), ZMod.natCast_self, zero_sub]; ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, prod_Qset hp4, mul_one]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have hdisj : Disjoint (Qquarter p 2) (Qquarter p 3) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Qquarter, mem_filter] at h1 h2; omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext q
  simp only [Qquarter, mem_filter, mem_union]
  constructor
  · rintro ⟨hq, hnot⟩
    have hqp := ((mem_Qset_iff hp4 q).mp hq).2.1
    have hd := Nat.div_add_mod (4 * q) p
    have hm : (4 * q) % p < p := Nat.mod_lt _ hp.pos
    set r := (4 * q) / p with hr_def
    have hr : r < 4 := by rw [hr_def, Nat.div_lt_iff_lt_mul hp.pos]; omega
    interval_cases r
    · omega
    · omega
    · left; exact ⟨hq, rfl⟩
    · right; exact ⟨hq, rfl⟩
  · rintro (⟨hq, hr⟩ | ⟨hq, hr⟩)
    · have hd := Nat.div_add_mod (4 * q) p; rw [hr] at hd; exact ⟨hq, by omega⟩
    · have hd := Nat.div_add_mod (4 * q) p; rw [hr] at hd; exact ⟨hq, by omega⟩

-- Section 2: Schur's proof of the sign of the quadratic Gauss sum for prime p ≡ 3 (mod 4)

private noncomputable def zetaC (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

private lemma zetaC_pow_p {p : ℕ} (hp : 0 < p) : (zetaC p) ^ p = 1 := by
  unfold zetaC
  rw [← Complex.exp_nat_mul]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp)
  have : (p : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hp0]
  rw [this, Complex.exp_two_pi_mul_I]

private lemma zetaC_pow_eq_one_iff {p : ℕ} (hp : 0 < p) (k : ℕ) :
    (zetaC p) ^ k = 1 ↔ p ∣ k := by
  have hprim : IsPrimitiveRoot (zetaC p) p := by
    simpa [zetaC, mul_div_assoc] using Complex.isPrimitiveRoot_exp p (ne_of_gt hp)
  exact hprim.pow_eq_one_iff_dvd k

private lemma zetaC_pow_mod {p : ℕ} (hp : 0 < p) (k : ℕ) :
    (zetaC p) ^ (k % p) = (zetaC p) ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k p]
  rw [pow_add, pow_mul, zetaC_pow_p hp, one_pow, one_mul]

private lemma sum_zetaC_pow {p : ℕ} (hp : 0 < p) (d : ℕ) :
    ∑ l : Fin p, (zetaC p) ^ (d * l.val) = if p ∣ d then (p : ℂ) else 0 := by
  have h1 : ∀ l : Fin p, (zetaC p) ^ (d * l.val) = ((zetaC p) ^ d) ^ l.val := fun l => pow_mul _ _ _
  simp_rw [h1]
  rw [Fin.sum_univ_eq_sum_range (fun n => ((zetaC p) ^ d) ^ n) p]
  split_ifs with hd
  · have hzd : (zetaC p) ^ d = 1 := (zetaC_pow_eq_one_iff hp d).mpr hd
    simp [hzd]
  · have hne : (zetaC p) ^ d ≠ 1 := fun h => hd ((zetaC_pow_eq_one_iff hp d).mp h)
    have hgeom := geom_sum_mul ((zetaC p) ^ d) p
    have hp0 : ((zetaC p) ^ d) ^ p = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, zetaC_pow_p hp, one_pow]
    rw [hp0, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)

private lemma zetaC_sub_eq_sin {p : ℕ} (hp : 0 < p) (a b : ℕ) (hab : a < b) :
    (zetaC p) ^ b - (zetaC p) ^ a =
      2 * Complex.I * (Real.sin (Real.pi * ((b - a : ℕ) : ℝ) / p) : ℂ) *
        Complex.exp (Complex.I * Real.pi * ((b + a : ℕ) : ℂ) / p) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp)
  have hsin : (Real.sin (Real.pi * ((b - a : ℕ) : ℝ) / p) : ℂ) =
      (Complex.exp (Complex.I * Real.pi * ((b - a : ℕ) : ℂ) / p) -
        Complex.exp (-(Complex.I * Real.pi * ((b - a : ℕ) : ℂ) / p))) / (2 * Complex.I) := by
    rw [Complex.ofReal_sin]
    have harg : ((Real.pi * ((b - a : ℕ) : ℝ) / p : ℝ) : ℂ) =
        Real.pi * ((b - a : ℕ) : ℂ) / p := by push_cast; rfl
    rw [harg, Complex.sin]
    have ha1 : Real.pi * ((b - a : ℕ) : ℂ) / p * Complex.I =
        Complex.I * Real.pi * ((b - a : ℕ) : ℂ) / p := by ring
    have ha2 : -(Real.pi * ((b - a : ℕ) : ℂ) / p) * Complex.I =
        -(Complex.I * Real.pi * ((b - a : ℕ) : ℂ) / p) := by ring
    rw [ha1, ha2]
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp [h2I]
    ring_nf
    simp [Complex.I_sq]
  rw [hsin]
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  unfold zetaC
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hsub : ((b - a : ℕ) : ℂ) = (b : ℂ) - (a : ℂ) := Nat.cast_sub (le_of_lt hab)
  have hadd : ((b + a : ℕ) : ℂ) = (b : ℂ) + (a : ℂ) := Nat.cast_add b a
  calc Complex.exp ((b : ℂ) * (2 * Real.pi * Complex.I / p)) -
        Complex.exp ((a : ℂ) * (2 * Real.pi * Complex.I / p))
      = Complex.exp (Complex.I * Real.pi * ((b - a : ℕ) : ℂ) / p +
          Complex.I * Real.pi * ((b + a : ℕ) : ℂ) / p) -
        Complex.exp (-(Complex.I * Real.pi * ((b - a : ℕ) : ℂ) / p) +
          Complex.I * Real.pi * ((b + a : ℕ) : ℂ) / p) := by
        congr 2 <;> { rw [hsub, hadd]; field_simp [hp0]; ring }
    _ = (Complex.exp (Complex.I * Real.pi * ((b - a : ℕ) : ℂ) / p) -
          Complex.exp (-(Complex.I * Real.pi * ((b - a : ℕ) : ℂ) / p))) *
        Complex.exp (Complex.I * Real.pi * ((b + a : ℕ) : ℂ) / p) := by
        rw [Complex.exp_add, Complex.exp_add]; ring
    _ = 2 * Complex.I *
          ((Complex.exp (Complex.I * Real.pi * ((b - a : ℕ) : ℂ) / p) -
            Complex.exp (-(Complex.I * Real.pi * ((b - a : ℕ) : ℂ) / p))) / (2 * Complex.I)) *
          Complex.exp (Complex.I * Real.pi * ((b + a : ℕ) : ℂ) / p) := by
        field_simp [h2I]

private noncomputable def gaussSumC (p : ℕ) : ℂ :=
  ∑ j : Fin p, (zetaC p) ^ (j.val * j.val)

private lemma gaussSumC_eq_legendre {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    gaussSumC p = ∑ x ∈ Finset.Icc 1 (p - 1),
      (legendreSym p (x : ℤ) : ℂ) * (zetaC p) ^ x := by
  have hp : p.Prime := Fact.out
  set m := (p - 1) / 2
  have hsum0 : ∑ x ∈ Finset.range p, (zetaC p) ^ x = 0 := by
    have h := sum_zetaC_pow hp.pos 1
    have hnd : ¬ p ∣ 1 := by intro hd; have := Nat.le_of_dvd one_pos hd; omega
    simp only [one_mul, hnd, ↓reduceIte] at h
    simpa [Fin.sum_univ_eq_sum_range] using h
  have hgs : gaussSumC p = 1 + 2 * ∑ q ∈ Qset p, (zetaC p) ^ q := by
    unfold gaussSumC
    rw [Fin.sum_univ_eq_sum_range (fun j => (zetaC p) ^ (j * j)) p]
    have hsplit : Finset.range p = insert 0 (Finset.Icc 1 m ∪ Finset.Icc (m + 1) (p - 1)) := by
      ext x; simp only [mem_range, mem_insert, mem_union, mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp only [mem_union, mem_Icc]; omega)]
    rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_Icc] at h1 h2; omega)]
    simp only [zero_mul, pow_zero]
    have hrev : ∑ j ∈ Finset.Icc (m + 1) (p - 1), (zetaC p) ^ (j * j) =
        ∑ j ∈ Finset.Icc 1 m, (zetaC p) ^ (j * j) := by
      refine Finset.sum_nbij (fun j => p - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_coe, mem_Icc] at hj ⊢; omega
      · intro a ha b hb h; simp only [mem_coe, mem_Icc] at ha hb; dsimp at h; omega
      · intro k hk; simp only [mem_coe, mem_Icc] at hk
        exact ⟨p - k, by simp only [mem_coe, mem_Icc]; omega, by dsimp; omega⟩
      · intro j hj; simp only [mem_coe, mem_Icc] at hj
        rw [← zetaC_pow_mod hp.pos (j * j), ← zetaC_pow_mod hp.pos ((p - j) * (p - j))]
        congr 1
        have hz : (((j * j) % p : ℕ) : ZMod p) = ((((p - j) * (p - j)) % p : ℕ) : ZMod p) := by
          simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub (by omega : j ≤ p),
            ZMod.natCast_self, zero_sub]; ring
        have hval := congrArg ZMod.val hz
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod, Nat.mod_mod] at hval
        exact hval
    rw [hrev, ← two_mul]
    congr 2
    unfold Qset
    rw [Finset.sum_image (fun a ha b hb h => Qset_sq_injOn hp4 ha hb h)]
    refine Finset.sum_congr rfl fun j _ => (zetaC_pow_mod hp.pos (j * j)).symm
  have hleg : ∑ x ∈ Finset.Icc 1 (p - 1), (legendreSym p (x : ℤ) : ℂ) * (zetaC p) ^ x =
      (∑ q ∈ Qset p, (zetaC p) ^ q) -
        ∑ n ∈ (Finset.Icc 1 (p - 1)).filter (· ∉ Qset p), (zetaC p) ^ n := by
    have hsplit : Finset.Icc 1 (p - 1) = Qset p ∪ (Finset.Icc 1 (p - 1)).filter (· ∉ Qset p) := by
      ext x; simp only [mem_Icc, mem_union, mem_filter]
      constructor
      · intro hx; by_cases h : x ∈ Qset p
        · left; exact h
        · right; exact ⟨hx, h⟩
      · rintro (hx | ⟨hx, _⟩)
        · have := (mem_Qset_iff hp4 x).mp hx; omega
        · exact hx
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union (by
      rw [Finset.disjoint_left]; intro x h1 h2; exact (mem_filter.mp h2).2 h1)]
    have h1 : ∀ q ∈ Qset p, (legendreSym p (q : ℤ) : ℂ) * (zetaC p) ^ q = (zetaC p) ^ q := by
      intro q hq
      have hq' := (mem_Qset_iff hp4 q).mp hq
      have hne : ((q : ℤ) : ZMod p) ≠ 0 := by
        intro h; have := Nat.le_of_dvd hq'.1 ((ZMod.natCast_eq_zero_iff q p).mp (by simpa using h)); omega
      have hl : legendreSym p (q : ℤ) = 1 := (legendreSym.eq_one_iff p hne).mpr (by simpa using hq'.2.2)
      simp [hl]
    have h2 : ∀ n ∈ (Finset.Icc 1 (p - 1)).filter (· ∉ Qset p),
        (legendreSym p (n : ℤ) : ℂ) * (zetaC p) ^ n = -((zetaC p) ^ n) := by
      intro n hn
      simp only [mem_filter, mem_Icc] at hn
      have hnsq : ¬ IsSquare ((n : ℤ) : ZMod p) := by
        intro h; exact hn.2 ((mem_Qset_iff hp4 n).mpr ⟨by omega, by omega, by simpa using h⟩)
      have hl : legendreSym p (n : ℤ) = -1 := (legendreSym.eq_neg_one_iff p).mpr hnsq
      simp [hl]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hsum_split : (1 : ℂ) + (∑ q ∈ Qset p, (zetaC p) ^ q) +
      ∑ n ∈ (Finset.Icc 1 (p - 1)).filter (· ∉ Qset p), (zetaC p) ^ n = 0 := by
    have hr : Finset.range p = insert 0 (Qset p ∪ (Finset.Icc 1 (p - 1)).filter (· ∉ Qset p)) := by
      ext x; simp only [mem_range, mem_insert, mem_union, mem_filter, mem_Icc]
      constructor
      · intro hx
        by_cases hx0 : x = 0
        · left; exact hx0
        · right; by_cases hQ : x ∈ Qset p
          · left; exact hQ
          · right; exact ⟨⟨by omega, by omega⟩, hQ⟩
      · rintro (rfl | hQ | ⟨⟨_, h2⟩, _⟩)
        · exact hp.pos
        · exact ((mem_Qset_iff hp4 x).mp hQ).2.1
        · omega
    rw [hr, Finset.sum_insert (by
      simp only [mem_union, mem_filter, mem_Icc]; rintro (h | ⟨⟨h1, _⟩, _⟩)
      · exact zero_not_mem_Qset hp4 h
      · omega)] at hsum0
    rw [Finset.sum_union (by
      rw [Finset.disjoint_left]; intro x h1 h2; exact (mem_filter.mp h2).2 h1)] at hsum0
    simpa [pow_zero, add_assoc] using hsum0
  rw [hgs, hleg]
  linear_combination hsum_split

private lemma gaussSumC_sq {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    (gaussSumC p) ^ 2 = -(p : ℂ) := by
  have hp : p.Prime := Fact.out
  rw [gaussSumC_eq_legendre hp4, sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hterm : ∀ x ∈ Finset.Icc 1 (p - 1),
      ∑ y ∈ Finset.Icc 1 (p - 1),
        (legendreSym p (x : ℤ) : ℂ) * (zetaC p) ^ x *
          ((legendreSym p (y : ℤ) : ℂ) * (zetaC p) ^ y) =
      ∑ t ∈ Finset.Icc 1 (p - 1),
        (legendreSym p (t : ℤ) : ℂ) * (zetaC p) ^ (x * (1 + t)) := by
    intro x hx
    simp only [mem_Icc] at hx
    have hxne : (x : ZMod p) ≠ 0 := by
      intro h; have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff x p).mp h); omega
    refine Finset.sum_nbij (fun y => ((y : ZMod p) * (x : ZMod p)⁻¹).val) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [mem_coe, mem_Icc] at hy ⊢
      have hyne : (y : ZMod p) ≠ 0 := by
        intro h; have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff y p).mp h); omega
      have hne : (y : ZMod p) * (x : ZMod p)⁻¹ ≠ 0 := mul_ne_zero hyne (inv_ne_zero hxne)
      have hpos : 0 < ((y : ZMod p) * (x : ZMod p)⁻¹).val := by
        by_contra h
        have hv : ((y : ZMod p) * (x : ZMod p)⁻¹).val = 0 := by omega
        have := ZMod.natCast_zmod_val ((y : ZMod p) * (x : ZMod p)⁻¹)
        rw [hv, Nat.cast_zero] at this
        exact hne this.symm
      have hlt := ((y : ZMod p) * (x : ZMod p)⁻¹).val_lt
      omega
    · intro y1 hy1 y2 hy2 heq
      simp only [mem_coe, mem_Icc] at hy1 hy2
      have hz : (y1 : ZMod p) * (x : ZMod p)⁻¹ = (y2 : ZMod p) * (x : ZMod p)⁻¹ := by
        rw [← ZMod.natCast_zmod_val ((y1 : ZMod p) * (x : ZMod p)⁻¹),
          ← ZMod.natCast_zmod_val ((y2 : ZMod p) * (x : ZMod p)⁻¹)]
        exact congrArg Nat.cast heq
      have hy12 : (y1 : ZMod p) = (y2 : ZMod p) := mul_right_cancel₀ (inv_ne_zero hxne) hz
      have hval := congrArg ZMod.val hy12
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hval
      exact hval
    · intro t ht
      simp only [mem_coe, mem_Icc] at ht
      have htne : (t : ZMod p) ≠ 0 := by
        intro h; have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff t p).mp h); omega
      let y := ((t : ZMod p) * (x : ZMod p)).val
      have hyne : (t : ZMod p) * (x : ZMod p) ≠ 0 := mul_ne_zero htne hxne
      have hypos : 0 < y := by
        by_contra h
        have hv : y = 0 := by omega
        have := ZMod.natCast_zmod_val ((t : ZMod p) * (x : ZMod p))
        rw [show ((t : ZMod p) * (x : ZMod p)).val = 0 from hv, Nat.cast_zero] at this
        exact hyne this.symm
      have hylt : y < p := ((t : ZMod p) * (x : ZMod p)).val_lt
      refine ⟨y, by simp only [mem_coe, mem_Icc]; omega, ?_⟩
      dsimp only [y]
      rw [ZMod.natCast_zmod_val, mul_assoc, mul_inv_cancel₀ hxne, mul_one,
        ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    · intro y hy
      simp only [mem_coe, mem_Icc] at hy
      set t := ((y : ZMod p) * (x : ZMod p)⁻¹).val
      have ht_eq : (x : ZMod p) * (t : ZMod p) = (y : ZMod p) := by
        simp only [t, ZMod.natCast_zmod_val]
        field_simp [hxne]
      have hleg_eq : legendreSym p (x : ℤ) * legendreSym p (y : ℤ) = legendreSym p (t : ℤ) := by
        have hxy : legendreSym p (y : ℤ) = legendreSym p (x : ℤ) * legendreSym p (t : ℤ) := by
          rw [← legendreSym.mul]
          simp only [legendreSym]
          congr 1
          simpa using ht_eq.symm
        rw [hxy, ← mul_assoc]
        have hsq : legendreSym p (x : ℤ) * legendreSym p (x : ℤ) = 1 := by
          have h1 := legendreSym.sq_one p (show ((x : ℤ) : ZMod p) ≠ 0 by simpa using hxne)
          simpa [sq] using h1
        rw [hsq, one_mul]
      have hpow_eq : (zetaC p) ^ x * (zetaC p) ^ y = (zetaC p) ^ (x * (1 + t)) := by
        rw [← pow_add, ← zetaC_pow_mod hp.pos (x + y), ← zetaC_pow_mod hp.pos (x * (1 + t))]
        congr 1
        have hz : (((x + y) % p : ℕ) : ZMod p) = (((x * (1 + t)) % p : ℕ) : ZMod p) := by
          simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
          rw [mul_add, mul_one, ht_eq]
        have hval := congrArg ZMod.val hz
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod, Nat.mod_mod] at hval
        exact hval
      calc (legendreSym p (x : ℤ) : ℂ) * (zetaC p) ^ x *
            ((legendreSym p (y : ℤ) : ℂ) * (zetaC p) ^ y)
          = ((legendreSym p (x : ℤ) * legendreSym p (y : ℤ) : ℤ) : ℂ) *
            ((zetaC p) ^ x * (zetaC p) ^ y) := by push_cast; ring
        _ = (legendreSym p (t : ℤ) : ℂ) * (zetaC p) ^ (x * (1 + t)) := by
            rw [hleg_eq, hpow_eq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hinner : ∀ t ∈ Finset.Icc 1 (p - 1),
      ∑ x ∈ Finset.Icc 1 (p - 1), (legendreSym p (t : ℤ) : ℂ) * (zetaC p) ^ (x * (1 + t)) =
      (legendreSym p (t : ℤ) : ℂ) * (if t = p - 1 then (p - 1 : ℂ) else -1) := by
    intro t ht
    simp only [mem_Icc] at ht
    rw [← Finset.mul_sum]
    congr 1
    have hfull := sum_zetaC_pow hp.pos (1 + t)
    have hsplit : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
      ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [Fin.sum_univ_eq_sum_range (fun l => (zetaC p) ^ ((1 + t) * l)) p, hsplit,
      Finset.sum_insert (by simp only [mem_Icc]; omega)] at hfull
    simp only [mul_zero, pow_zero] at hfull
    have hcomm : ∑ x ∈ Finset.Icc 1 (p - 1), (zetaC p) ^ (x * (1 + t)) =
        ∑ x ∈ Finset.Icc 1 (p - 1), (zetaC p) ^ ((1 + t) * x) :=
      Finset.sum_congr rfl fun x _ => by rw [mul_comm]
    rw [hcomm]
    by_cases htp : t = p - 1
    · subst htp
      have hd : p ∣ 1 + (p - 1) := by rw [show 1 + (p - 1) = p by omega]
      rw [if_pos hd] at hfull
      rw [if_pos rfl]
      linear_combination hfull
    · have hnd : ¬ p ∣ 1 + t := by
        intro hd; have := Nat.le_of_dvd (by omega) hd; omega
      rw [if_neg hnd] at hfull
      rw [if_neg htp]
      linear_combination hfull
  rw [Finset.sum_congr rfl hinner]
  have hsum_leg : ∑ t ∈ Finset.Icc 1 (p - 1), (legendreSym p (t : ℤ) : ℂ) = 0 := by
    have hsplit : Finset.Icc 1 (p - 1) = Qset p ∪ (Finset.Icc 1 (p - 1)).filter (· ∉ Qset p) := by
      ext x; simp only [mem_Icc, mem_union, mem_filter]
      constructor
      · intro hx; by_cases h : x ∈ Qset p
        · left; exact h
        · right; exact ⟨hx, h⟩
      · rintro (hx | ⟨hx, _⟩)
        · have := (mem_Qset_iff hp4 x).mp hx; omega
        · exact hx
    rw [hsplit, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro x h1 h2; exact (mem_filter.mp h2).2 h1)]
    have h1 : ∀ q ∈ Qset p, (legendreSym p (q : ℤ) : ℂ) = 1 := by
      intro q hq
      have hq' := (mem_Qset_iff hp4 q).mp hq
      have hne : ((q : ℤ) : ZMod p) ≠ 0 := by
        intro h; have := Nat.le_of_dvd hq'.1 ((ZMod.natCast_eq_zero_iff q p).mp (by simpa using h)); omega
      have hl : legendreSym p (q : ℤ) = 1 := (legendreSym.eq_one_iff p hne).mpr (by simpa using hq'.2.2)
      simp [hl]
    have h2 : ∀ n ∈ (Finset.Icc 1 (p - 1)).filter (· ∉ Qset p), (legendreSym p (n : ℤ) : ℂ) = -1 := by
      intro n hn
      simp only [mem_filter, mem_Icc] at hn
      have hnsq : ¬ IsSquare ((n : ℤ) : ZMod p) := by
        intro h; exact hn.2 ((mem_Qset_iff hp4 n).mpr ⟨by omega, by omega, by simpa using h⟩)
      have hl : legendreSym p (n : ℤ) = -1 := (legendreSym.eq_neg_one_iff p).mpr hnsq
      simp [hl]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    have hcard_c : ((Finset.Icc 1 (p - 1)).filter (· ∉ Qset p)).card = (Qset p).card := by
      have hsub : Qset p ⊆ Finset.Icc 1 (p - 1) := by
        intro x hx; have hx' := (mem_Qset_iff hp4 x).mp hx; simp only [mem_Icc]; omega
      have htot := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (p - 1)) (p := (· ∈ Qset p))
      have hfilt : (Finset.Icc 1 (p - 1)).filter (· ∈ Qset p) = Qset p := by
        ext x; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
      rw [hfilt, Qset_card hp4] at htot
      simp only [Nat.card_Icc] at htot
      rw [Qset_card hp4]; omega
    simp [hcard_c]
  have hleg_pm1 : legendreSym p ((p - 1 : ℕ) : ℤ) = -1 := by
    have hmod : legendreSym p ((p - 1 : ℕ) : ℤ) = legendreSym p (-1) := by
      simp only [legendreSym]
      congr 1
      simp [Nat.cast_sub hp.one_le]
    rw [hmod]
    have hsqn1 : ¬ IsSquare (-1 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
    exact (legendreSym.eq_neg_one_iff p).mpr (by simpa using hsqn1)
  have hsplit_top : Finset.Icc 1 (p - 1) = insert (p - 1) (Finset.Icc 1 (p - 2)) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  have hval : ∑ t ∈ Finset.Icc 1 (p - 1),
      (legendreSym p (t : ℤ) : ℂ) * (if t = p - 1 then (p - 1 : ℂ) else -1) =
      (legendreSym p ((p - 1 : ℕ) : ℤ) : ℂ) * (p : ℂ) -
        ∑ t ∈ Finset.Icc 1 (p - 1), (legendreSym p (t : ℤ) : ℂ) := by
    rw [hsplit_top, Finset.sum_insert (by simp only [mem_Icc]; omega),
      Finset.sum_insert (by simp only [mem_Icc]; omega)]
    have hrest : ∑ t ∈ Finset.Icc 1 (p - 2),
        (legendreSym p (t : ℤ) : ℂ) * (if t = p - 1 then (p - 1 : ℂ) else -1) =
        - ∑ t ∈ Finset.Icc 1 (p - 2), (legendreSym p (t : ℤ) : ℂ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      simp only [mem_Icc] at ht
      rw [if_neg (by omega)]; ring
    rw [if_pos rfl, hrest]; ring
  rw [hval, hsum_leg, hleg_pm1]
  simp

private lemma gaussSumC_eq_I_mul_sqrt {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    gaussSumC p = Complex.I * (Real.sqrt p : ℂ) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hsqp_pos : (0 : ℝ) < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hsqp_ne : (Real.sqrt p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsqp_pos)
  have hsqp_sq : (Real.sqrt p : ℂ) ^ 2 = (p : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hp_pos), Complex.ofReal_natCast]
  let M : Matrix (Fin p) (Fin p) ℂ := Matrix.of fun j k => (zetaC p) ^ (j.val * k.val)
  let A : Matrix (Fin p) (Fin p) ℂ := ((Real.sqrt p : ℂ)⁻¹) • M
  let J : Matrix (Fin p) (Fin p) ℂ := Matrix.of fun j k => if (j.val + k.val) % p = 0 then 1 else 0
  have hM2 : M * M = (p : ℂ) • J := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, M, J, Matrix.of_apply]
    have hterm : ∀ l : Fin p, (zetaC p) ^ (j.val * l.val) * (zetaC p) ^ (l.val * k.val) =
        (zetaC p) ^ ((j.val + k.val) * l.val) := fun l => by
      rw [← pow_add]; congr 1; ring
    simp_rw [hterm, sum_zetaC_pow hp.pos (j.val + k.val)]
    by_cases hd : p ∣ j.val + k.val
    · rw [if_pos hd, if_pos (Nat.mod_eq_zero_of_dvd hd), mul_one]
    · rw [if_neg hd, if_neg (fun h => hd (Nat.dvd_of_mod_eq_zero h)), mul_zero]
  have hA2 : A * A = J := by
    simp only [A, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hM2]
    have : (Real.sqrt p : ℂ)⁻¹ * ((Real.sqrt p : ℂ)⁻¹ * (p : ℂ)) = 1 := by
      rw [← hsqp_sq]; field_simp [hsqp_ne]
    rw [this, one_smul]
  have hJ2 : J * J = 1 := by
    have hmod_iff : ∀ j k : Fin p, (j.val + k.val) % p = 0 ↔
        (j.val : ZMod p) + (k.val : ZMod p) = 0 := by
      intro j k
      rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff, Nat.cast_add]
    ext j k
    simp only [Matrix.mul_apply, Matrix.one_apply, J, Matrix.of_apply]
    let l0 : Fin p := ⟨(-(j.val : ZMod p)).val, ZMod.val_lt _⟩
    have hl0_z : (j.val : ZMod p) + (l0.val : ZMod p) = 0 := by
      simp [l0, ZMod.natCast_zmod_val]
    have hiff : ∀ l : Fin p, (j.val + l.val) % p = 0 ↔ l = l0 := by
      intro l
      rw [hmod_iff]
      constructor
      · intro hl
        have hlz : (l.val : ZMod p) = -(j.val : ZMod p) := eq_neg_of_add_eq_zero_right hl
        apply Fin.ext
        have := congrArg ZMod.val hlz
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt l.isLt] at this
        exact this
      · rintro rfl; exact hl0_z
    rw [Finset.sum_eq_single l0]
    · rw [if_pos ((hiff l0).mpr rfl), one_mul]
      by_cases hjk : j = k
      · subst hjk
        rw [if_pos rfl, if_pos (by rw [add_comm]; exact (hiff l0).mpr rfl)]
      · rw [if_neg hjk, if_neg]
        intro hk
        rw [hmod_iff] at hk
        have hkz : (k.val : ZMod p) = (j.val : ZMod p) := by linear_combination hk - hl0_z
        have := congrArg ZMod.val hkz
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt, Nat.mod_eq_of_lt j.isLt] at this
        exact hjk (Fin.ext this.symm)
    · intro l _ hlne
      rw [if_neg (fun h => hlne ((hiff l).mp h)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ l0) h
  have hA4 : A ^ 4 = 1 := by
    have h4 : A ^ 4 = (A * A) * (A * A) := by simp [pow_succ, mul_assoc]
    rw [h4, hA2, hJ2]
  have htrJ : Matrix.trace J = 1 := by
    simp only [Matrix.trace, Matrix.diag, J, Matrix.of_apply]
    rw [Finset.sum_eq_single (⟨0, hp.pos⟩ : Fin p)]
    · simp
    · intro j _ hjne
      have hj0 : j.val ≠ 0 := fun h => hjne (Fin.ext h)
      have hj := j.isLt
      rw [if_neg]
      intro hd
      have hdvd : p ∣ 2 * j.val := by rw [two_mul]; exact Nat.dvd_of_mod_eq_zero hd
      rcases hp.dvd_mul.mp hdvd with h2 | hj'
      · have := Nat.le_of_dvd (by decide) h2; omega
      · have := Nat.le_of_dvd (by omega) hj'; omega
    · intro h; exact absurd (Finset.mem_univ _) h
  have htrA : Matrix.trace A = (Real.sqrt p : ℂ)⁻¹ * gaussSumC p := by
    simp [A, M, gaussSumC, Matrix.trace, Matrix.diag, Finset.mul_sum]
  let lam : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]
  let P : Fin 4 → Matrix (Fin p) (Fin p) ℂ := fun r =>
    (1 / 4 : ℂ) • (1 + (lam r)⁻¹ • A + ((lam r)⁻¹ ^ 2) • (A ^ 2) + ((lam r)⁻¹ ^ 3) • (A ^ 3))
  have hlam4 : ∀ r : Fin 4, (lam r) ^ 4 = 1 := by
    intro r
    fin_cases r
    · simp [lam]
    · simp [lam]; norm_num
    · simp [lam, pow_succ, Complex.I_sq]
    · simp [lam, pow_succ, Complex.I_sq]
  have hlam_ne : ∀ r : Fin 4, lam r ≠ 0 := by
    intro r; fin_cases r <;> simp [lam, Complex.I_ne_zero]
  have hsumP : ∑ r : Fin 4, P r = 1 := by
    simp only [Fin.sum_univ_four, P, lam, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have hi : Complex.I⁻¹ = -Complex.I := Complex.inv_I
    have hni : (-Complex.I)⁻¹ = Complex.I := by rw [inv_neg, Complex.inv_I, neg_neg]
    have h1 : (-Complex.I) ^ 2 = -1 := by simp [sq]
    have h2 : (-Complex.I) ^ 3 = Complex.I := by simp [pow_succ]
    have h3 : Complex.I ^ 2 = -1 := Complex.I_sq
    have h4 : Complex.I ^ 3 = -Complex.I := by simp [pow_succ]
    ext j k
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hi, hni,
      inv_one, inv_neg, h1, h2, h3, h4]
    ring
  have hAP : ∀ r : Fin 4, A * P r = lam r • P r := by
    intro r
    have hlr : lam r * (lam r)⁻¹ = 1 := mul_inv_cancel₀ (hlam_ne r)
    have hlr4 : (lam r)⁻¹ ^ 4 = 1 := by rw [inv_pow, hlam4 r, inv_one]
    have hc2 : lam r * (lam r)⁻¹ ^ 2 = (lam r)⁻¹ := by rw [sq, ← mul_assoc, hlr, one_mul]
    have hc3 : lam r * (lam r)⁻¹ ^ 3 = (lam r)⁻¹ ^ 2 := by rw [pow_succ', ← mul_assoc, hlr, one_mul]
    have hc5 : (lam r)⁻¹ ^ 3 = lam r := by
      have : lam r * (lam r)⁻¹ ^ 4 = lam r := by rw [hlr4, mul_one]
      rw [pow_succ', ← mul_assoc, hlr, one_mul] at this
      exact this
    have hA_mul : A * (1 + (lam r)⁻¹ • A + ((lam r)⁻¹ ^ 2) • (A ^ 2) + ((lam r)⁻¹ ^ 3) • (A ^ 3)) =
        lam r • (1 + (lam r)⁻¹ • A + ((lam r)⁻¹ ^ 2) • (A ^ 2) + ((lam r)⁻¹ ^ 3) • (A ^ 3)) := by
      rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one,
        Matrix.mul_smul A (lam r)⁻¹ A, Matrix.mul_smul A ((lam r)⁻¹ ^ 2) (A ^ 2),
        Matrix.mul_smul A ((lam r)⁻¹ ^ 3) (A ^ 3),
        show A * A = A ^ 2 from (sq A).symm,
        show A * A ^ 2 = A ^ 3 from (pow_succ' A 2).symm,
        show A * A ^ 3 = A ^ 4 from (pow_succ' A 3).symm, hA4]
      rw [smul_add, smul_add, smul_add,
        smul_smul (lam r) (lam r)⁻¹ A,
        smul_smul (lam r) ((lam r)⁻¹ ^ 2) (A ^ 2),
        smul_smul (lam r) ((lam r)⁻¹ ^ 3) (A ^ 3),
        hlr, hc2, hc3, one_smul, hc5]
      abel
    simp only [P, Matrix.mul_smul A (1 / 4 : ℂ), smul_comm (lam r), hA_mul]
  have hAPk : ∀ (k : ℕ) (r : Fin 4), A ^ k * P r = (lam r) ^ k • P r := by
    intro k r
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_assoc, hAP r, Matrix.mul_smul, ih, smul_smul, pow_succ, mul_comm (lam r)]
  have hPP : ∀ r s : Fin 4, P r * P s = if r = s then P r else 0 := by
    intro r s
    have hlin : P r * P s =
        ((1 / 4 : ℂ) * (1 + (lam r)⁻¹ * lam s + (lam r)⁻¹ ^ 2 * (lam s) ^ 2 +
          (lam r)⁻¹ ^ 3 * (lam s) ^ 3)) • P s := by
      conv_lhs => arg 1; simp only [P]
      rw [Matrix.smul_mul (1 / 4 : ℂ), Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul,
        Matrix.smul_mul (lam r)⁻¹ A (P s), Matrix.smul_mul ((lam r)⁻¹ ^ 2) (A ^ 2) (P s),
        Matrix.smul_mul ((lam r)⁻¹ ^ 3) (A ^ 3) (P s),
        hAP s, hAPk 2 s, hAPk 3 s]
      simp only [smul_smul, ← add_smul]
      rw [show P s = (1 : ℂ) • P s by simp]
      simp only [← add_smul, smul_smul]
      congr 1; ring
    rw [hlin]
    fin_cases r <;> fin_cases s <;>
      simp [lam, Complex.inv_I, pow_succ] <;> norm_num
  let V : Fin 4 → Submodule ℂ (Fin p → ℂ) := fun r => LinearMap.range (Matrix.toLin' (P r))
  let m : Fin 4 → ℕ := fun r => Module.finrank ℂ (V r)
  let bV : ∀ r : Fin 4, Module.Basis (Fin (m r)) ℂ (V r) := fun r => Module.finBasis ℂ (V r)
  let v : (Σ r : Fin 4, Fin (m r)) → (Fin p → ℂ) := fun x => (bV x.1 x.2 : Fin p → ℂ)
  have hPv : ∀ (r s : Fin 4) (i : Fin (m s)),
      Matrix.toLin' (P r) (v ⟨s, i⟩) = if r = s then v ⟨s, i⟩ else 0 := by
    intro r s i
    rcases (bV s i).2 with ⟨u, hu⟩
    change Matrix.toLin' (P r) (bV s i : Fin p → ℂ) = _
    rw [← hu, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, hPP r s]
    split_ifs with h
    · subst h; exact hu
    · simp
  have hv_lin : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc ⟨r, i⟩
    have hPr := congrArg (Matrix.toLin' (P r)) hc
    rw [map_sum, map_zero] at hPr
    have hterm : ∀ x : (Σ s : Fin 4, Fin (m s)),
        Matrix.toLin' (P r) (c x • v x) = if x.1 = r then c x • v x else 0 := by
      rintro ⟨s, j⟩
      rw [map_smul, hPv r s j]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · simp
    simp_rw [hterm] at hPr
    rw [Fintype.sum_sigma] at hPr
    have houter : ∀ s : Fin 4, ∑ j : Fin (m s), (if s = r then c ⟨s, j⟩ • v ⟨s, j⟩ else 0) =
        if s = r then ∑ j : Fin (m s), c ⟨s, j⟩ • v ⟨s, j⟩ else 0 := fun s => by
      split_ifs <;> simp
    simp only [houter, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hPr
    have hsub : (∑ j : Fin (m r), c ⟨r, j⟩ • bV r j) = 0 := by
      apply Subtype.ext
      simpa [v] using hPr
    exact (Fintype.linearIndependent_iff.mp (bV r).linearIndependent (fun j => c ⟨r, j⟩) hsub) i
  have hv_span : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro w _
    have hw : w = ∑ r : Fin 4, Matrix.toLin' (P r) w := by
      have := congrArg (fun X => Matrix.toLin' X w) hsumP
      simpa [map_sum] using this.symm
    rw [hw]
    refine Submodule.sum_mem _ fun r _ => ?_
    let wr : V r := ⟨Matrix.toLin' (P r) w, ⟨w, rfl⟩⟩
    have hmem : wr ∈ Submodule.span ℂ (Set.range (bV r)) := by
      rw [(bV r).span_eq]; trivial
    have hmap := Submodule.apply_mem_span_image_of_mem_span (V r).subtype hmem
    rw [← Set.range_comp] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨r, i⟩, rfl⟩
  let b : Module.Basis (Σ r : Fin 4, Fin (m r)) ℂ (Fin p → ℂ) := Module.Basis.mk hv_lin hv_span
  have hb_eig : ∀ (r : Fin 4) (i : Fin (m r)),
      Matrix.toLin' A (b ⟨r, i⟩) = lam r • b ⟨r, i⟩ := by
    intro r i
    have hb_eq : b ⟨r, i⟩ = v ⟨r, i⟩ := Module.Basis.mk_apply hv_lin hv_span ⟨r, i⟩
    rw [hb_eq]
    rcases (bV r i).2 with ⟨u, hu⟩
    change Matrix.toLin' A (bV r i : Fin p → ℂ) = lam r • (bV r i : Fin p → ℂ)
    rw [← hu, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, hAP r, map_smul, LinearMap.smul_apply]
  have hmatA : LinearMap.toMatrix b b (Matrix.toLin' A) = Matrix.diagonal (fun x => lam x.1) := by
    ext x y
    rcases x with ⟨r1, i1⟩; rcases y with ⟨r2, i2⟩
    rw [LinearMap.toMatrix_apply, hb_eig r2 i2, map_smul, Finsupp.smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases h : (⟨r1, i1⟩ : Σ r : Fin 4, Fin (m r)) = ⟨r2, i2⟩
    · rw [if_pos h.symm, if_pos h, mul_one]; cases h; rfl
    · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
  have hmatA2 : LinearMap.toMatrix b b (Matrix.toLin' (A ^ 2)) =
      Matrix.diagonal (fun x => (lam x.1) ^ 2) := by
    rw [show A ^ 2 = A * A from sq A, Matrix.toLin'_mul, LinearMap.toMatrix_comp b b b, hmatA,
      Matrix.diagonal_mul_diagonal]
    congr 1; ext x; ring
  have hsum_m : m 0 + m 1 + m 2 + m 3 = p := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at h1
    rw [Fintype.card_sigma] at h1
    simp only [Fintype.card_fin, Fin.sum_univ_four] at h1
    omega
  have htrace_eq : ∀ X : Matrix (Fin p) (Fin p) ℂ,
      Matrix.trace X = Matrix.trace (LinearMap.toMatrix b b (Matrix.toLin' X)) := by
    intro X
    have hstd : LinearMap.trace ℂ (Fin p → ℂ) (Matrix.toLin' X) = Matrix.trace X := by
      rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin p))]
      congr 1
      ext i j
      simp [LinearMap.toMatrix_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← hstd, LinearMap.trace_eq_matrix_trace ℂ b]
  have htrA_m : Matrix.trace A =
      ((m 0 : ℂ) - (m 1 : ℂ)) + Complex.I * ((m 2 : ℂ) - (m 3 : ℂ)) := by
    rw [htrace_eq A, hmatA, Matrix.trace_diagonal, Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Fin.sum_univ_four, lam, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  have htrA2_m : Matrix.trace (A ^ 2) =
      ((m 0 : ℂ) + (m 1 : ℂ)) - ((m 2 : ℂ) + (m 3 : ℂ)) := by
    rw [htrace_eq (A ^ 2), hmatA2, Matrix.trace_diagonal, Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Fin.sum_univ_four, lam, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring_nf; simp [Complex.I_sq]; ring
  have hdetA_m : Matrix.det A =
      (-1 : ℂ) ^ (m 1 + m 3) * Complex.I ^ (m 2 + m 3) := by
    have h1 : Matrix.det A = LinearMap.det (Matrix.toLin' A) := by
      rw [LinearMap.det_toLin']
    rw [h1, ← LinearMap.det_toMatrix b, hmatA, Matrix.det_diagonal, Fintype.prod_sigma]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fin.prod_univ_four, lam, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_pow]
    rw [show (-Complex.I) ^ m 3 = (-1 : ℂ) ^ m 3 * Complex.I ^ m 3 by
      rw [← mul_pow]; congr 1; ring]
    rw [pow_add, pow_add]; ring
  have htrA2_eq : Matrix.trace (A ^ 2) = 1 := by
    rw [sq, hA2, htrJ]
  have hm01 : m 0 + m 1 = (p + 1) / 2 := by
    have hre := congrArg Complex.re (htrA2_m.symm.trans htrA2_eq)
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re] at hre
    have : (m 0 : ℤ) + (m 1 : ℤ) - ((m 2 : ℤ) + (m 3 : ℤ)) = 1 := by exact_mod_cast hre
    omega
  have hm23 : m 2 + m 3 = (p - 1) / 2 := by omega
  have htrA_sq : (Matrix.trace A) ^ 2 = -1 := by
    rw [htrA, mul_pow, gaussSumC_sq hp4, inv_pow, hsqp_sq]
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp.pos)
    field_simp [hp0]
  have htrA_cases : Matrix.trace A = Complex.I ∨ Matrix.trace A = -Complex.I := by
    have hfac : (Matrix.trace A - Complex.I) * (Matrix.trace A + Complex.I) = 0 := by
      linear_combination htrA_sq - Complex.I_sq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; exact eq_neg_of_add_eq_zero_left h2
  have hm1_eq : m 1 = (p + 1) / 4 := by
    have hre_zero : (Matrix.trace A).re = 0 := by
      rcases htrA_cases with h | h <;> simp [h]
    rw [htrA_m] at hre_zero
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.sub_im, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, one_mul,
      add_zero, sub_self] at hre_zero
    have hm01_eq : (m 0 : ℝ) = (m 1 : ℝ) := sub_eq_zero.mp hre_zero
    have : m 0 = m 1 := Nat.cast_injective hm01_eq
    omega
  have hdetM_vander : Matrix.det M =
      ∏ j : Fin p, ∏ k ∈ Finset.Ioi j, ((zetaC p) ^ k.val - (zetaC p) ^ j.val) := by
    have hM_eq : M = (Matrix.vandermonde (fun j : Fin p => (zetaC p) ^ j.val)) := by
      ext j k
      simp [M, Matrix.vandermonde, pow_mul]
    rw [hM_eq, Matrix.det_vandermonde]
  have hdetM_arg : ∃ R : ℝ, 0 < R ∧ Matrix.det M = (R : ℂ) * Complex.I ^ (p * (p - 1) / 2) := by
    rw [hdetM_vander]
    let pairSet : Finset (Fin p × Fin p) := (Finset.univ ×ˢ Finset.univ).filter (fun x => x.1 < x.2)
    have hprod_pair : (∏ j : Fin p, ∏ k ∈ Finset.Ioi j, ((zetaC p) ^ k.val - (zetaC p) ^ j.val)) =
        ∏ x ∈ pairSet, ((zetaC p) ^ x.2.val - (zetaC p) ^ x.1.val) := by
      have hsig : (∏ j : Fin p, ∏ k ∈ Finset.Ioi j, ((zetaC p) ^ k.val - (zetaC p) ^ j.val)) =
          ∏ s ∈ Finset.univ.sigma (fun j : Fin p => Finset.Ioi j),
            ((zetaC p) ^ s.2.val - (zetaC p) ^ s.1.val) :=
        (Finset.prod_sigma Finset.univ (fun j : Fin p => Finset.Ioi j)
          (fun s => (zetaC p) ^ s.2.val - (zetaC p) ^ s.1.val)).symm
      rw [hsig]
      refine Finset.prod_nbij (fun s => (s.1, s.2)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro s hs; simp only [pairSet, mem_coe, mem_sigma, mem_univ, mem_Ioi, mem_filter,
          mem_product, true_and] at hs ⊢; exact hs
      · intro s1 _ s2 _ h; exact Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2)
      · intro x hx; simp only [pairSet, mem_coe, mem_filter, mem_product, mem_univ, true_and] at hx
        exact ⟨⟨x.1, x.2⟩, by simp [hx], rfl⟩
    rw [hprod_pair]
    have hfactor : ∀ x ∈ pairSet, (zetaC p) ^ x.2.val - (zetaC p) ^ x.1.val =
        ((2 * Real.sin (Real.pi * ((x.2.val - x.1.val : ℕ) : ℝ) / p) : ℝ) : ℂ) *
          (Complex.I * Complex.exp (Complex.I * Real.pi * ((x.2.val + x.1.val : ℕ) : ℂ) / p)) := by
      intro x hx
      simp only [pairSet, mem_filter, mem_product] at hx
      rw [zetaC_sub_eq_sin hp.pos x.1.val x.2.val hx.2]
      push_cast; ring
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    refine ⟨∏ x ∈ pairSet, (2 * Real.sin (Real.pi * ((x.2.val - x.1.val : ℕ) : ℝ) / p)), ?_, ?_⟩
    · refine Finset.prod_pos fun x hx => ?_
      simp only [pairSet, mem_filter, mem_product] at hx
      have h1 : 0 < x.2.val - x.1.val := by omega
      have h2 : x.2.val - x.1.val < p := by have := x.2.isLt; omega
      refine mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
      · positivity
      · rw [mul_div_assoc]
        exact mul_lt_of_lt_one_right Real.pi_pos ((div_lt_one hp_pos).mpr (Nat.cast_lt.mpr h2))
    · push_cast
      rw [Finset.prod_const, ← Complex.exp_sum]
      have hcard : pairSet.card = p * (p - 1) / 2 := by
        have h1 : pairSet.card = ((Finset.range p ×ˢ Finset.range p).filter (fun x => x.1 < x.2)).card := by
          refine Finset.card_bij (fun x _ => (x.1.val, x.2.val)) ?_ ?_ ?_
          · intro x hx; simp only [pairSet, mem_filter, mem_product, mem_range] at hx ⊢
            exact ⟨⟨x.1.isLt, x.2.isLt⟩, hx.2⟩
          · intro x _ y _ h; exact Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2)
          · intro y hy; simp only [mem_filter, mem_product, mem_range] at hy
            exact ⟨(⟨y.1, hy.1.1⟩, ⟨y.2, hy.1.2⟩), by simp [pairSet, hy.2], rfl⟩
        rw [h1]
        have hsum : ((Finset.range p ×ˢ Finset.range p).filter (fun x => x.1 < x.2)).card =
            ∑ k ∈ Finset.range p, k := by
          have hsp : ((Finset.range p ×ˢ Finset.range p).filter (fun x => x.1 < x.2)) =
              (Finset.range p).biUnion (fun k => (Finset.range k).image (fun j => (j, k))) := by
            ext ⟨j, k⟩
            simp only [mem_filter, mem_product, mem_range, mem_biUnion, mem_image, Prod.mk.injEq]
            exact ⟨fun ⟨⟨_, hkp⟩, hjk⟩ => ⟨k, hkp, j, hjk, rfl, rfl⟩,
              fun ⟨k', hk', j', hj', e1, e2⟩ => by subst e1; subst e2; exact ⟨⟨by omega, hk'⟩, hj'⟩⟩
          rw [hsp, Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_range]
          · intro k1 _ k2 _ hne
            rw [Function.onFun, Finset.disjoint_left]; intro x hx1 hx2
            simp only [mem_image] at hx1 hx2
            rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, h⟩
            exact hne (Prod.mk.inj h).2.symm
        rw [hsum, Finset.sum_range_id]
      have hsum_add : ∑ x ∈ pairSet, (x.2.val + x.1.val) = (p - 1) * (p * (p - 1) / 2) := by
        have h2 : 2 * ∑ x ∈ pairSet, (x.2.val + x.1.val) =
            ∑ j : Fin p, ∑ k : Fin p, (if j ≠ k then (k.val + j.val) else 0) := by
          have hswap : ∑ x ∈ pairSet, (x.2.val + x.1.val) =
              ∑ x ∈ (Finset.univ ×ˢ Finset.univ).filter (fun x : Fin p × Fin p => x.2 < x.1),
                (x.2.val + x.1.val) := by
            refine Finset.sum_nbij (fun x => (x.2, x.1)) ?_ ?_ ?_ (fun x _ => by ring)
            · intro x hx; simp only [pairSet, mem_coe, mem_filter, mem_product, mem_univ, true_and] at hx ⊢; exact hx
            · intro x _ y _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
            · intro y hy; simp only [mem_coe, mem_filter, mem_product, mem_univ, true_and] at hy
              exact ⟨(y.2, y.1), by simp [pairSet, hy], rfl⟩
          rw [two_mul]
          conv_lhs => arg 2; rw [hswap]
          rw [← Finset.sum_union (by
            rw [Finset.disjoint_left]; intro x h1 h2; simp only [pairSet, mem_filter] at h1 h2; exact lt_asymm h1.2 h2.2)]
          have hu : pairSet ∪ (Finset.univ ×ˢ Finset.univ).filter (fun x : Fin p × Fin p => x.2 < x.1) =
              (Finset.univ ×ˢ Finset.univ).filter (fun x : Fin p × Fin p => x.1 ≠ x.2) := by
            ext ⟨a, b⟩; simp only [pairSet, mem_union, mem_filter, mem_product, mem_univ, true_and]
            exact ⟨fun h => by rcases h with h | h; exact ne_of_lt h; exact ne_of_gt h,
              fun h => lt_or_gt_of_ne h⟩
          rw [hu, Finset.sum_filter, Finset.sum_product]
        have hfull : ∑ j : Fin p, ∑ k : Fin p, (if j ≠ k then (k.val + j.val) else 0) =
            2 * (p - 1) * (∑ j : Fin p, j.val) := by
          have h1 : ∀ j : Fin p, ∑ k : Fin p, (if j ≠ k then (k.val + j.val) else 0) =
              (∑ k : Fin p, k.val) + (p - 1) * j.val - j.val := by
            intro j
            have htot : (∑ k : Fin p, (if j ≠ k then (k.val + j.val) else 0)) + (j.val + j.val) =
                ∑ k : Fin p, (k.val + j.val) := by
              conv_rhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
              congr 1
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext k; simp [ne_comm]
            have hrhs : ∑ k : Fin p, (k.val + j.val) = (∑ k : Fin p, k.val) + p * j.val := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            have hle : 1 ≤ p := hp.one_le
            have : p * j.val = (p - 1) * j.val + j.val := by
              cases p with | zero => omega | succ q => simp [Nat.succ_mul]
            omega
          have hle_j : ∀ j : Fin p, j.val ≤ ∑ k : Fin p, k.val := fun j =>
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          have hsum_j : ∑ j : Fin p, ((∑ k : Fin p, k.val) + (p - 1) * j.val - j.val) +
              ∑ j : Fin p, j.val =
              p * (∑ k : Fin p, k.val) + (p - 1) * (∑ j : Fin p, j.val) := by
            rw [← Finset.sum_add_distrib]
            have hstep : ∀ j ∈ (Finset.univ : Finset (Fin p)),
                ((∑ k : Fin p, k.val) + (p - 1) * j.val - j.val) + j.val =
                (∑ k : Fin p, k.val) + (p - 1) * j.val := fun j _ => by
              have := hle_j j; omega
            rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
          rw [Finset.sum_congr rfl (fun j _ => h1 j)]
          have hge1 : 1 ≤ p := hp.one_le
          zify [hge1] at hsum_j ⊢
          linarith
        have hsum_fin : ∑ j : Fin p, j.val = p * (p - 1) / 2 := by
          rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i) p]; exact Finset.sum_range_id p
        rw [hfull, hsum_fin] at h2
        rw [show 2 * (p - 1) * (p * (p - 1) / 2) = 2 * ((p - 1) * (p * (p - 1) / 2)) by ring] at h2
        exact Nat.eq_of_mul_eq_mul_left two_pos h2
      have hexp1 : Complex.exp (∑ x ∈ pairSet,
          Complex.I * Real.pi * ((x.2.val + x.1.val : ℕ) : ℂ) / p) = 1 := by
        have hsumC : ∑ x ∈ pairSet, Complex.I * Real.pi * ((x.2.val + x.1.val : ℕ) : ℂ) / p =
            Complex.I * Real.pi * ((∑ x ∈ pairSet, (x.2.val + x.1.val) : ℕ) : ℂ) / p := by
          rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
        rw [hsumC, hsum_add]
        have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp.pos)
        set k := (p - 1) / 2
        have hpk : p - 1 = 2 * k := by omega
        have hdiv_eq : p * (p - 1) / 2 = p * k := by
          rw [hpk, show p * (2 * k) = 2 * (p * k) by ring, Nat.mul_div_cancel_left _ two_pos]
        rw [hdiv_eq, hpk]
        have hcast : ((2 * k * (p * k) : ℕ) : ℂ) = 2 * (k * k : ℕ) * (p : ℂ) := by
          push_cast; ring
        rw [hcast]
        have harg : Complex.I * Real.pi * (2 * (k * k : ℕ) * (p : ℂ)) / (p : ℂ) =
            ((k * k : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
          field_simp [hp0]
        rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
      rw [hcard]
      simp only [← Nat.cast_add]
      rw [hexp1, mul_one]
  rcases hdetM_arg with ⟨R, hRpos, hdetM_eq⟩
  have hR_eq : R = (Real.sqrt p) ^ p := by
    have hdetJ_norm : ‖Matrix.det J‖ = 1 := by
      have h1 : (Matrix.det J) ^ 2 = 1 := by
        rw [sq, ← Matrix.det_mul, hJ2, Matrix.det_one]
      have h2 := congrArg norm h1
      rw [norm_pow, norm_one] at h2
      nlinarith [norm_nonneg (Matrix.det J)]
    have hnormM : ‖Matrix.det M‖ = R := by
      rw [hdetM_eq, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (le_of_lt hRpos)]
    have hsqM : ‖Matrix.det M‖ ^ 2 = (p : ℝ) ^ p := by
      rw [← norm_pow, sq, ← Matrix.det_mul, hM2, Matrix.det_smul, Fintype.card_fin,
        norm_mul, hdetJ_norm, mul_one, norm_pow, Complex.norm_natCast]
    rw [hnormM] at hsqM
    have hrhs : ((Real.sqrt p) ^ p) ^ 2 = (p : ℝ) ^ p := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (le_of_lt hp_pos)]
    nlinarith [pow_pos hsqp_pos p]
  have hdetA_vander : Matrix.det A = Complex.I ^ (p * (p - 1) / 2) := by
    rw [show A = ((Real.sqrt p : ℂ)⁻¹) • M from rfl, Matrix.det_smul, Fintype.card_fin,
      hdetM_eq, hR_eq]
    push_cast
    rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero p hsqp_ne), one_mul]
  have hdet_eq : (-1 : ℂ) ^ (m 1 + m 3) * Complex.I ^ (m 2 + m 3) =
      Complex.I ^ (p * (p - 1) / 2) := hdetA_m.symm.trans hdetA_vander
  have hI_ratio : Complex.I ^ (p * (p - 1) / 2) = -Complex.I ^ ((p - 1) / 2) := by
    set u := (p - 3) / 4
    have hpu : p = 4 * u + 3 := by omega
    have h1 : (p - 1) / 2 = 2 * u + 1 := by omega
    have h2 : p * (p - 1) / 2 = (4 * u + 3) * (2 * u + 1) := by
      have hp1 : p - 1 = 2 * (2 * u + 1) := by omega
      rw [hp1, hpu, show (4 * u + 3) * (2 * (2 * u + 1)) = 2 * ((4 * u + 3) * (2 * u + 1)) by ring,
        Nat.mul_div_cancel_left _ two_pos]
    have h3 : (4 * u + 3) * (2 * u + 1) = 4 * (2 * u * u + 2 * u) + (2 * u + 1) + 2 := by ring
    rw [h1, h2, h3, pow_add, pow_add, pow_mul, show Complex.I ^ 4 = 1 by simp [pow_succ],
      one_pow, one_mul, Complex.I_sq]
    ring
  rw [hm23, hI_ratio] at hdet_eq
  have hsign : (-1 : ℂ) ^ (m 1 + m 3) = -1 := by
    have hne : Complex.I ^ ((p - 1) / 2) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    apply mul_right_cancel₀ hne
    simpa using hdet_eq
  rcases htrA_cases with hpos | hneg
  · rw [htrA] at hpos
    calc gaussSumC p = (Real.sqrt p : ℂ) * ((Real.sqrt p : ℂ)⁻¹ * gaussSumC p) := by
          field_simp [hsqp_ne]
      _ = (Real.sqrt p : ℂ) * Complex.I := by rw [hpos]
      _ = Complex.I * (Real.sqrt p : ℂ) := mul_comm _ _
  · exfalso
    rw [htrA_m] at hneg
    have him := congrArg Complex.im hneg
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.natCast_re, Complex.natCast_im, Complex.neg_im, sub_zero, zero_mul, one_mul,
      zero_add, add_zero] at him
    have hm3_eq : m 3 = (p + 1) / 4 := by
      have : (m 2 : ℤ) - (m 3 : ℤ) = -1 := by exact_mod_cast him
      omega
    rw [hm1_eq, hm3_eq, ← two_mul, pow_mul] at hsign
    norm_num at hsign

-- Section 3: Cyclotomic reduction for VQ = vander (Qset p) Nat.cast and final assembly

private lemma diff_count_Qset {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) (d : ZMod p) (hd : d ≠ 0) :
    ((Qset p ×ˢ Qset p).filter (fun rs => ((rs.2 : ZMod p) - (rs.1 : ZMod p)) = d)).card =
      (p - 3) / 4 := by
  have hp : p.Prime := Fact.out
  let cnt : ZMod p → ℕ := fun x =>
    ((Qset p ×ˢ Qset p).filter (fun rs => ((rs.2 : ZMod p) - (rs.1 : ZMod p)) = x)).card
  have hscale : ∀ (u x : ZMod p), IsSquare u → u ≠ 0 → cnt (u * x) = cnt x := by
    intro u x hu hu0
    refine (Finset.card_bij (fun rs _ => ((u * (rs.1 : ZMod p)).val, (u * (rs.2 : ZMod p)).val))
      ?_ ?_ ?_).symm
    · intro rs hrs
      simp only [mem_filter, mem_product] at hrs ⊢
      rcases hrs with ⟨⟨h1, h2⟩, hsub⟩
      have h1' := (mem_Qset_iff hp4 rs.1).mp h1
      have h2' := (mem_Qset_iff hp4 rs.2).mp h2
      have hne1 : (rs.1 : ZMod p) ≠ 0 := by
        intro h; have := Nat.le_of_dvd h1'.1 ((ZMod.natCast_eq_zero_iff rs.1 p).mp h); omega
      have hne2 : (rs.2 : ZMod p) ≠ 0 := by
        intro h; have := Nat.le_of_dvd h2'.1 ((ZMod.natCast_eq_zero_iff rs.2 p).mp h); omega
      have hmem_mul : ∀ q : ℕ, q ∈ Qset p → (u * (q : ZMod p)).val ∈ Qset p := by
        intro q hq
        have hq' := (mem_Qset_iff hp4 q).mp hq
        have hqne : (q : ZMod p) ≠ 0 := by
          intro h; have := Nat.le_of_dvd hq'.1 ((ZMod.natCast_eq_zero_iff q p).mp h); omega
        have hprod_ne : u * (q : ZMod p) ≠ 0 := mul_ne_zero hu0 hqne
        rw [mem_Qset_iff hp4]
        refine ⟨?_, ZMod.val_lt _, ?_⟩
        · by_contra h0
          have hv : (u * (q : ZMod p)).val = 0 := by omega
          have := ZMod.natCast_zmod_val (u * (q : ZMod p))
          rw [hv, Nat.cast_zero] at this
          exact hprod_ne this.symm
        · rw [ZMod.natCast_zmod_val]
          rcases hu with ⟨a, ha⟩; rcases hq'.2.2 with ⟨b, hb⟩
          exact ⟨a * b, by rw [ha, hb]; ring⟩
      refine ⟨⟨hmem_mul rs.1 h1, hmem_mul rs.2 h2⟩, ?_⟩
      simp only [ZMod.natCast_zmod_val]
      rw [← mul_sub, hsub]
    · intro a ha b hb hab
      simp only [mem_filter, mem_product] at ha hb
      have h1 := (Prod.mk.inj hab).1
      have h2 := (Prod.mk.inj hab).2
      have hz1 : u * (a.1 : ZMod p) = u * (b.1 : ZMod p) := by
        rw [← ZMod.natCast_zmod_val (u * (a.1 : ZMod p)),
          ← ZMod.natCast_zmod_val (u * (b.1 : ZMod p))]
        exact congrArg Nat.cast h1
      have hz2 : u * (a.2 : ZMod p) = u * (b.2 : ZMod p) := by
        rw [← ZMod.natCast_zmod_val (u * (a.2 : ZMod p)),
          ← ZMod.natCast_zmod_val (u * (b.2 : ZMod p))]
        exact congrArg Nat.cast h2
      have ha1 := ((mem_Qset_iff hp4 a.1).mp ha.1.1).2.1
      have ha2 := ((mem_Qset_iff hp4 a.2).mp ha.1.2).2.1
      have hb1 := ((mem_Qset_iff hp4 b.1).mp hb.1.1).2.1
      have hb2 := ((mem_Qset_iff hp4 b.2).mp hb.1.2).2.1
      have he1 := congrArg ZMod.val (mul_left_cancel₀ hu0 hz1)
      have he2 := congrArg ZMod.val (mul_left_cancel₀ hu0 hz2)
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at he1
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2] at he2
      exact Prod.ext he1 he2
    · intro y hy
      simp only [mem_filter, mem_product] at hy
      rcases hy with ⟨⟨hy1, hy2⟩, hsub⟩
      have huinv_sq : IsSquare u⁻¹ := by
        rcases hu with ⟨a, ha⟩; exact ⟨a⁻¹, by rw [ha, mul_inv]⟩
      have hmem_inv : ∀ q : ℕ, q ∈ Qset p → (u⁻¹ * (q : ZMod p)).val ∈ Qset p := by
        intro q hq
        have hq' := (mem_Qset_iff hp4 q).mp hq
        have hqne : (q : ZMod p) ≠ 0 := by
          intro h; have := Nat.le_of_dvd hq'.1 ((ZMod.natCast_eq_zero_iff q p).mp h); omega
        have hprod_ne : u⁻¹ * (q : ZMod p) ≠ 0 := mul_ne_zero (inv_ne_zero hu0) hqne
        rw [mem_Qset_iff hp4]
        refine ⟨?_, ZMod.val_lt _, ?_⟩
        · by_contra h0
          have hv : (u⁻¹ * (q : ZMod p)).val = 0 := by omega
          have := ZMod.natCast_zmod_val (u⁻¹ * (q : ZMod p))
          rw [hv, Nat.cast_zero] at this
          exact hprod_ne this.symm
        · rw [ZMod.natCast_zmod_val]
          rcases huinv_sq with ⟨a, ha⟩; rcases hq'.2.2 with ⟨b, hb⟩
          exact ⟨a * b, by rw [ha, hb]; ring⟩
      refine ⟨((u⁻¹ * (y.1 : ZMod p)).val, (u⁻¹ * (y.2 : ZMod p)).val), ?_, ?_⟩
      · simp only [mem_filter, mem_product]
        refine ⟨⟨hmem_inv y.1 hy1, hmem_inv y.2 hy2⟩, ?_⟩
        simp only [ZMod.natCast_zmod_val]
        rw [← mul_sub, hsub, inv_mul_cancel_left₀ hu0]
      · have hy1_lt := ((mem_Qset_iff hp4 y.1).mp hy1).2.1
        have hy2_lt := ((mem_Qset_iff hp4 y.2).mp hy2).2.1
        simp only [ZMod.natCast_zmod_val, mul_inv_cancel_left₀ hu0, ZMod.val_natCast,
          Nat.mod_eq_of_lt hy1_lt, Nat.mod_eq_of_lt hy2_lt]
  have hneg : ∀ x : ZMod p, cnt (-x) = cnt x := by
    intro x
    refine Finset.card_bij (fun rs _ => (rs.2, rs.1)) ?_ ?_ ?_
    · intro rs hrs; simp only [mem_filter, mem_product] at hrs ⊢
      exact ⟨⟨hrs.1.2, hrs.1.1⟩, by linear_combination -hrs.2⟩
    · intro a _ b _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro y hy; simp only [mem_filter, mem_product] at hy
      exact ⟨(y.2, y.1), by simp [hy.1.1, hy.1.2, show (y.1 : ZMod p) - y.2 = -x by linear_combination -hy.2], rfl⟩
  have hconst : ∀ x : ZMod p, x ≠ 0 → cnt x = cnt 1 := by
    intro x hx
    by_cases hsq : IsSquare x
    · simpa using hscale x 1 hsq hx
    · have hsqn : IsSquare (-x) := by
        have hsqn1 : ¬ IsSquare (-1 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
        have hxpos : 0 < x.val := by
          by_contra h; have hv : x.val = 0 := by omega
          have := ZMod.natCast_zmod_val x; rw [hv, Nat.cast_zero] at this; exact hx this.symm
        have hnotQ : x.val ∉ Qset p := fun h => hsq (by
          have := ((mem_Qset_iff hp4 x.val).mp h).2.2
          rwa [ZMod.natCast_zmod_val] at this)
        have hQ : p - x.val ∈ Qset p := by
          by_contra hc
          exact hnotQ ((mem_Qset_compl hp4 x.val hxpos x.val_lt).mpr hc)
        have hsq' := ((mem_Qset_iff hp4 (p - x.val)).mp hQ).2.2
        rwa [Nat.cast_sub (le_of_lt x.val_lt), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val] at hsq'
      rw [← hneg x]
      simpa using hscale (-x) 1 hsqn (neg_ne_zero.mpr hx)
  have hsum : ∑ x ∈ Finset.univ.erase (0 : ZMod p), cnt x =
      ((Qset p ×ˢ Qset p).filter (fun rs => rs.1 ≠ rs.2)).card := by
    have hmaps : ∀ rs ∈ (Qset p ×ˢ Qset p).filter (fun rs => rs.1 ≠ rs.2),
        ((rs.2 : ZMod p) - (rs.1 : ZMod p)) ∈ Finset.univ.erase (0 : ZMod p) := by
      intro rs hrs
      simp only [mem_filter, mem_product, mem_erase, mem_univ, and_true] at hrs ⊢
      intro h0
      have heq : (rs.2 : ZMod p) = (rs.1 : ZMod p) := sub_eq_zero.mp h0
      have h1 := ((mem_Qset_iff hp4 rs.1).mp hrs.1.1).2.1
      have h2 := ((mem_Qset_iff hp4 rs.2).mp hrs.1.2).2.1
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h1] at hval
      exact hrs.2 hval.symm
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [mem_erase] at hx
    simp only [cnt]
    congr 1; ext rs
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨h1, h2⟩, hsub⟩
      refine ⟨⟨⟨h1, h2⟩, ?_⟩, hsub⟩
      intro heq; rw [heq, sub_self] at hsub; exact hx.1 hsub.symm
    · rintro ⟨⟨h12, _⟩, hsub⟩; exact ⟨h12, hsub⟩
  have hlhs : ∑ x ∈ Finset.univ.erase (0 : ZMod p), cnt x = (p - 1) * cnt 1 := by
    have : ∀ x ∈ Finset.univ.erase (0 : ZMod p), cnt x = cnt 1 := fun x hx =>
      hconst x (mem_erase.mp hx).1
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card p, smul_eq_mul]
  have hrhs : ((Qset p ×ˢ Qset p).filter (fun rs => rs.1 ≠ rs.2)).card =
      ((p - 1) / 2) * ((p - 1) / 2 - 1) := by
    have hdiag : ((Qset p ×ˢ Qset p).filter (fun rs => rs.1 = rs.2)).card = (Qset p).card := by
      refine Finset.card_bij (fun rs _ => rs.1) ?_ ?_ ?_
      · intro rs hrs; exact (mem_product.mp (mem_filter.mp hrs).1).1
      · intro a ha b hb h; simp only [mem_filter] at ha hb
        exact Prod.ext h (ha.2.symm.trans (h.trans hb.2))
      · intro q hq; exact ⟨(q, q), by simp [hq], rfl⟩
    have htot := Finset.card_filter_add_card_filter_not (s := Qset p ×ˢ Qset p)
      (p := fun rs : ℕ × ℕ => rs.1 = rs.2)
    rw [Finset.card_product, hdiag, Qset_card hp4] at htot
    have hne : ((Qset p ×ˢ Qset p).filter (fun rs => ¬ rs.1 = rs.2)) =
        ((Qset p ×ˢ Qset p).filter (fun rs => rs.1 ≠ rs.2)) := rfl
    rw [hne] at htot
    set m := (p - 1) / 2
    have hm1 : 1 ≤ m := by omega
    have : m * m = m + m * (m - 1) := by
      cases hm : m with
      | zero => omega
      | succ k => simp [Nat.mul_succ]; ring
    omega
  rw [hlhs, hrhs] at hsum
  have hmul : (p - 1) * cnt 1 = (p - 1) * ((p - 3) / 4) := by
    rw [hsum]
    set u := (p - 3) / 4
    have hm : (p - 1) / 2 = 2 * u + 1 := by omega
    have hm1 : (p - 1) / 2 - 1 = 2 * u := by omega
    have hpu : p - 1 = 4 * u + 2 := by omega
    rw [hm1, hm, hpu]
    ring
  have h1 : cnt 1 = (p - 3) / 4 := Nat.eq_of_mul_eq_mul_left (by omega) hmul
  rw [show ((Qset p ×ˢ Qset p).filter (fun rs => ((rs.2 : ZMod p) - (rs.1 : ZMod p)) = d)).card =
    cnt d from rfl, hconst d hd, h1]

private lemma prod_zetaC_sub_one {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    ∏ d ∈ Finset.Icc 1 (p - 1), ((zetaC p) ^ d - 1) = (p : ℂ) := by
  have hp : p.Prime := Fact.out
  have hroots_inj : Set.InjOn (fun d : ℕ => (zetaC p) ^ d) (Finset.range p) := by
    intro a ha b hb hab
    simp only [mem_coe, mem_range] at ha hb
    have hle_case : ∀ x y : ℕ, x < p → y < p → x ≤ y → (zetaC p) ^ x = (zetaC p) ^ y → x = y := by
      intro x y hx hy hle hxy
      have h1 : (zetaC p) ^ (y - x) = 1 := by
        have hne : (zetaC p) ^ x ≠ 0 := pow_ne_zero x (Complex.exp_ne_zero _)
        apply mul_left_cancel₀ hne
        rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hxy]
      have hd : p ∣ y - x := (zetaC_pow_eq_one_iff hp.pos (y - x)).mp h1
      by_contra hne
      have := Nat.le_of_dvd (by omega) hd; omega
    rcases le_total a b with hle | hle
    · exact hle_case a b ha hb hle hab
    · exact (hle_case b a hb ha hle hab.symm).symm
  have hpoly_eq : (Polynomial.X : Polynomial ℂ) ^ p - 1 =
      ∏ d ∈ Finset.range p, (Polynomial.X - Polynomial.C ((zetaC p) ^ d)) := by
    have hdvd : (∏ d ∈ Finset.range p, (Polynomial.X - Polynomial.C ((zetaC p) ^ d))) ∣
        ((Polynomial.X : Polynomial ℂ) ^ p - 1) := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro a ha b hb hab
        have hne : (zetaC p) ^ a ≠ (zetaC p) ^ b := fun h => hab (hroots_inj ha hb h)
        exact Polynomial.pairwise_coprime_X_sub_C (fun _ _ h => h) hne
      · intro d _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, ← pow_mul, mul_comm,
          pow_mul, zetaC_pow_p hp.pos, one_pow, sub_self]
    have hmon1 : ((Polynomial.X : Polynomial ℂ) ^ p - 1).Monic :=
      Polynomial.monic_X_pow_sub_C 1 (ne_of_gt hp.pos)
    have hmon2 : (∏ d ∈ Finset.range p, (Polynomial.X - Polynomial.C ((zetaC p) ^ d))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    have hdeg1 : ((Polynomial.X : Polynomial ℂ) ^ p - 1).natDegree = p :=
      Polynomial.natDegree_X_pow_sub_C
    have hdeg2 : (∏ d ∈ Finset.range p, (Polynomial.X - Polynomial.C ((zetaC p) ^ d))).natDegree = p := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    rcases hdvd with ⟨q, hq⟩
    have hq_mon : q.Monic := by
      rw [hq] at hmon1
      exact Polynomial.Monic.of_mul_monic_left hmon2 hmon1
    have hq_deg : q.natDegree = 0 := by
      have hne1 : (∏ d ∈ Finset.range p, (Polynomial.X - Polynomial.C ((zetaC p) ^ d))) ≠ 0 :=
        hmon2.ne_zero
      have hne2 : q ≠ 0 := hq_mon.ne_zero
      have := Polynomial.natDegree_mul hne1 hne2
      rw [← hq, hdeg1, hdeg2] at this
      omega
    have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_mon hq_deg
    rw [hq, hq1, mul_one]
  have hgeom : (Polynomial.X : Polynomial ℂ) ^ p - 1 =
      (Polynomial.X - 1) * ∑ i ∈ Finset.range p, Polynomial.X ^ i := by
    rw [mul_comm, geom_sum_mul]
  have hsplit : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
    ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hsplit, Finset.prod_insert (by simp only [mem_Icc]; omega), pow_zero, map_one] at hpoly_eq
  have hcancel : ∑ i ∈ Finset.range p, (Polynomial.X : Polynomial ℂ) ^ i =
      ∏ d ∈ Finset.Icc 1 (p - 1), (Polynomial.X - Polynomial.C ((zetaC p) ^ d)) :=
    mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (1 : ℂ)) (hgeom.symm.trans hpoly_eq)
  have heval := congrArg (Polynomial.eval (1 : ℂ)) hcancel
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C] at heval
  have hflip : ∏ d ∈ Finset.Icc 1 (p - 1), ((zetaC p) ^ d - 1) =
      (-1 : ℂ) ^ (p - 1) * ∏ d ∈ Finset.Icc 1 (p - 1), (1 - (zetaC p) ^ d) := by
    have hpow : (-1 : ℂ) ^ (p - 1) = ∏ _d ∈ Finset.Icc 1 (p - 1), (-1 : ℂ) := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun _ _ => by ring
  rw [hflip, ← heval]
  have hev : Even (p - 1) := ⟨(p - 1) / 2, by omega⟩
  rw [hev.neg_one_pow, one_mul]

private lemma prod_Qset_diff_zetaC {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) (hp3 : 3 < p) :
    ∏ rs ∈ (Qset p ×ˢ Qset p).filter (fun rs => rs.1 ≠ rs.2),
      ((zetaC p) ^ rs.2 - (zetaC p) ^ rs.1) = (p : ℂ) ^ ((p - 3) / 4) := by
  have hp : p.Prime := Fact.out
  have hsum_dvd : p ∣ ∑ q ∈ Qset p, q := by
    have h3 := sum_Qset_mul_four hp4
    have hd : p ∣ 3 * ∑ q ∈ Qset p, q := ⟨_, h3⟩
    rcases hp.dvd_mul.mp hd with h3' | h
    · have := Nat.le_of_dvd (by decide) h3'; omega
    · exact h
  have hfactor : ∀ rs ∈ (Qset p ×ˢ Qset p).filter (fun rs => rs.1 ≠ rs.2),
      (zetaC p) ^ rs.2 - (zetaC p) ^ rs.1 =
        (zetaC p) ^ rs.1 * ((zetaC p) ^ (((rs.2 : ZMod p) - (rs.1 : ZMod p)).val) - 1) := by
    intro rs hrs
    simp only [mem_filter, mem_product] at hrs
    have h1 := ((mem_Qset_iff hp4 rs.1).mp hrs.1.1).2.1
    have h2 := ((mem_Qset_iff hp4 rs.2).mp hrs.1.2).2.1
    rw [mul_sub, mul_one, ← pow_add, ← zetaC_pow_mod hp.pos (rs.1 + ((rs.2 : ZMod p) - rs.1).val),
      ← zetaC_pow_mod hp.pos rs.2]
    congr 1
    congr 1
    have hz : (((rs.1 + ((rs.2 : ZMod p) - rs.1).val) % p : ℕ) : ZMod p) =
        ((rs.2 % p : ℕ) : ZMod p) := by
      simp only [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]
      ring
    have hval := congrArg ZMod.val hz
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod, Nat.mod_mod] at hval
    exact hval.symm
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
  have hfirst : ∏ rs ∈ (Qset p ×ˢ Qset p).filter (fun rs => rs.1 ≠ rs.2), (zetaC p) ^ rs.1 = 1 := by
    have hmaps : ∀ rs ∈ (Qset p ×ˢ Qset p).filter (fun rs => rs.1 ≠ rs.2), rs.1 ∈ Qset p :=
      fun rs hrs => (mem_product.mp (mem_filter.mp hrs).1).1
    rw [← Finset.prod_fiberwise_of_maps_to hmaps]
    have hfib : ∀ r ∈ Qset p,
        ∏ rs ∈ ((Qset p ×ˢ Qset p).filter (fun rs => rs.1 ≠ rs.2)).filter (fun rs => rs.1 = r),
          (zetaC p) ^ rs.1 = ((zetaC p) ^ r) ^ ((p - 1) / 2 - 1) := by
      intro r hr
      have hconst : ∀ rs ∈ ((Qset p ×ˢ Qset p).filter (fun rs => rs.1 ≠ rs.2)).filter (fun rs => rs.1 = r),
          (zetaC p) ^ rs.1 = (zetaC p) ^ r := fun rs hrs => by rw [(mem_filter.mp hrs).2]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const]
      congr 1
      have hcard : (((Qset p ×ˢ Qset p).filter (fun rs => rs.1 ≠ rs.2)).filter (fun rs => rs.1 = r)).card =
          ((Qset p).erase r).card := by
        refine Finset.card_bij (fun rs _ => rs.2) ?_ ?_ ?_
        · intro rs hrs; simp only [mem_filter, mem_product, mem_erase] at hrs ⊢
          exact ⟨fun h => hrs.1.2 (hrs.2.trans h.symm), hrs.1.1.2⟩
        · intro a ha b hb h; simp only [mem_filter] at ha hb
          exact Prod.ext (ha.2.trans hb.2.symm) h
        · intro s hs; simp only [mem_erase] at hs
          exact ⟨(r, s), by simp [hr, hs.2, hs.1.symm], rfl⟩
      rw [hcard, Finset.card_erase_of_mem hr, Qset_card hp4]
    rw [Finset.prod_congr rfl hfib, Finset.prod_pow, Finset.prod_pow_eq_pow_sum]
    rw [(zetaC_pow_eq_one_iff hp.pos (∑ q ∈ Qset p, q)).mpr hsum_dvd, one_pow]
  have hsecond : ∏ rs ∈ (Qset p ×ˢ Qset p).filter (fun rs => rs.1 ≠ rs.2),
      ((zetaC p) ^ (((rs.2 : ZMod p) - (rs.1 : ZMod p)).val) - 1) = (p : ℂ) ^ ((p - 3) / 4) := by
    have hmaps : ∀ rs ∈ (Qset p ×ˢ Qset p).filter (fun rs => rs.1 ≠ rs.2),
        ((rs.2 : ZMod p) - (rs.1 : ZMod p)) ∈ Finset.univ.erase (0 : ZMod p) := by
      intro rs hrs
      simp only [mem_filter, mem_product, mem_erase, mem_univ, and_true] at hrs ⊢
      intro h0
      have h1 := ((mem_Qset_iff hp4 rs.1).mp hrs.1.1).2.1
      have h2 := ((mem_Qset_iff hp4 rs.2).mp hrs.1.2).2.1
      have hval := congrArg ZMod.val (sub_eq_zero.mp h0)
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h1] at hval
      exact hrs.2 hval.symm
    rw [← Finset.prod_fiberwise_of_maps_to hmaps]
    have hfib : ∀ d ∈ Finset.univ.erase (0 : ZMod p),
        ∏ rs ∈ ((Qset p ×ˢ Qset p).filter (fun rs => rs.1 ≠ rs.2)).filter
          (fun rs => (rs.2 : ZMod p) - (rs.1 : ZMod p) = d),
          ((zetaC p) ^ (((rs.2 : ZMod p) - (rs.1 : ZMod p)).val) - 1) =
        ((zetaC p) ^ d.val - 1) ^ ((p - 3) / 4) := by
      intro d hd
      have hd0 : d ≠ 0 := (mem_erase.mp hd).1
      have hconst : ∀ rs ∈ ((Qset p ×ˢ Qset p).filter (fun rs => rs.1 ≠ rs.2)).filter
          (fun rs => (rs.2 : ZMod p) - (rs.1 : ZMod p) = d),
          ((zetaC p) ^ (((rs.2 : ZMod p) - (rs.1 : ZMod p)).val) - 1) =
          ((zetaC p) ^ d.val - 1) := fun rs hrs => by rw [(mem_filter.mp hrs).2]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const]
      congr 1
      have heq : ((Qset p ×ˢ Qset p).filter (fun rs => rs.1 ≠ rs.2)).filter
          (fun rs => (rs.2 : ZMod p) - (rs.1 : ZMod p) = d) =
          (Qset p ×ˢ Qset p).filter (fun rs => (rs.2 : ZMod p) - (rs.1 : ZMod p) = d) := by
        ext rs; simp only [mem_filter, mem_product]
        constructor
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; refine ⟨⟨h1, fun heq => ?_⟩, h2⟩
          rw [heq, sub_self] at h2; exact hd0 h2.symm
      rw [heq]
      exact diff_count_Qset hp4 d hd0
    rw [Finset.prod_congr rfl hfib, Finset.prod_pow]
    congr 1
    rw [← prod_zetaC_sub_one hp4]
    refine Finset.prod_nbij ZMod.val ?_ ?_ ?_ (fun _ _ => rfl)
    · intro d hd
      simp only [mem_coe, mem_erase, mem_univ, and_true, mem_Icc] at hd ⊢
      have hpos : 0 < d.val := by
        by_contra h; have hv : d.val = 0 := by omega
        have := ZMod.natCast_zmod_val d; rw [hv, Nat.cast_zero] at this; exact hd this.symm
      have hlt := d.val_lt
      omega
    · intro a _ b _ h; exact ZMod.val_injective p h
    · intro k hk
      simp only [mem_coe, mem_Icc] at hk
      refine ⟨(k : ZMod p), ?_, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]⟩
      simp only [mem_coe, mem_erase, mem_univ, and_true]
      intro h; have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k p).mp h); omega
  rw [hfirst, one_mul, hsecond]

private lemma card_pairQ {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    ((Qset p ×ˢ Qset p).filter (fun x => x.1 < x.2)).card =
      ((p - 1) / 2) * ((p - 1) / 2 - 1) / 2 := by
  set m := (p - 1) / 2
  have hQcard : (Qset p).card = m := Qset_card hp4
  set pairQ := (Qset p ×ˢ Qset p).filter (fun x => x.1 < x.2)
  have h1 : pairQ.card = ((Qset p ×ˢ Qset p).filter (fun x => x.2 < x.1)).card := by
    refine Finset.card_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_
    · intro x hx; simp only [pairQ, mem_filter, mem_product] at hx ⊢; exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩
    · intro x _ y _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro y hy; simp only [mem_filter, mem_product] at hy
      exact ⟨(y.2, y.1), by simp [pairQ, hy.1.1, hy.1.2, hy.2], rfl⟩
  have hunion : pairQ ∪ (Qset p ×ˢ Qset p).filter (fun x => x.2 < x.1) =
      (Qset p ×ˢ Qset p).filter (fun x => x.1 ≠ x.2) := by
    ext ⟨a, b⟩; simp only [pairQ, mem_union, mem_filter, mem_product]
    exact ⟨fun h => by rcases h with ⟨h, hlt⟩ | ⟨h, hlt⟩ <;> exact ⟨h, by omega⟩,
      fun ⟨h, hne⟩ => by rcases lt_or_gt_of_ne hne with h1 | h2
                         · left; exact ⟨h, h1⟩
                         · right; exact ⟨h, h2⟩⟩
  have hdisj : Disjoint pairQ ((Qset p ×ˢ Qset p).filter (fun x => x.2 < x.1)) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [pairQ, mem_filter] at h1 h2; omega
  have hdiag : ((Qset p ×ˢ Qset p).filter (fun x => x.1 = x.2)).card = m := by
    rw [← hQcard]
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx; exact (mem_product.mp (mem_filter.mp hx).1).1
    · intro a ha b hb h; simp only [mem_filter] at ha hb
      exact Prod.ext h (ha.2.symm.trans (h.trans hb.2))
    · intro q hq; exact ⟨(q, q), by simp [hq], rfl⟩
  have htot := Finset.card_filter_add_card_filter_not (s := Qset p ×ˢ Qset p)
    (p := fun x : ℕ × ℕ => x.1 = x.2)
  rw [Finset.card_product, hdiag, hQcard] at htot
  have h2 := Finset.card_union_of_disjoint hdisj
  rw [hunion, ← h1] at h2
  have hne_card : ((Qset p ×ˢ Qset p).filter (fun x => x.1 ≠ x.2)).card = m * (m - 1) := by
    have hm1 : 1 ≤ m := by omega
    have : m * m = m + m * (m - 1) := by
      cases hm : m with | zero => omega | succ k => simp [Nat.mul_succ]; ring
    change ((Qset p ×ˢ Qset p).filter (fun x => ¬ x.1 = x.2)).card = m * (m - 1)
    omega
  rw [hne_card] at h2
  omega

private lemma vander_Qset_zetaC_eq {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) (hp3 : 3 < p) :
    (p % 8 = 3 → vander (Qset p) (fun q => (zetaC p) ^ q) =
      (-1 : ℂ) ^ ((p - 3) / 8) * (p : ℂ) ^ ((p - 3) / 8)) ∧
    (p % 8 = 7 → vander (Qset p) (fun q => (zetaC p) ^ q) =
      (-1 : ℂ) ^ ((p - 7) / 8 + 1) * (p : ℂ) ^ ((p - 7) / 8) * gaussSumC p) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  set m := (p - 1) / 2
  set pairQ := (Qset p ×ˢ Qset p).filter (fun x => x.1 < x.2)
  have hcardQ : pairQ.card = m * (m - 1) / 2 := card_pairQ hp4
  have hAQ_arg : ∃ R : ℝ, 0 < R ∧
      vander (Qset p) (fun q => (zetaC p) ^ q) = (R : ℂ) * Complex.I ^ (m * (m - 1) / 2) := by
    refine ⟨∏ x ∈ pairQ, (2 * Real.sin (Real.pi * ((x.2 - x.1 : ℕ) : ℝ) / p)), ?_, ?_⟩
    · refine Finset.prod_pos fun x hx => ?_
      simp only [pairQ, mem_filter, mem_product] at hx
      have h1 : 0 < x.2 - x.1 := by omega
      have h2 : x.2 - x.1 < p := by have := ((mem_Qset_iff hp4 x.2).mp hx.1.2).2.1; omega
      refine mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
      · positivity
      · rw [mul_div_assoc]
        exact mul_lt_of_lt_one_right Real.pi_pos ((div_lt_one hp_pos).mpr (Nat.cast_lt.mpr h2))
    · unfold vander
      change ∏ x ∈ pairQ, ((zetaC p) ^ x.2 - (zetaC p) ^ x.1) = _
      have hfactor : ∀ x ∈ pairQ, (zetaC p) ^ x.2 - (zetaC p) ^ x.1 =
          ((2 * Real.sin (Real.pi * ((x.2 - x.1 : ℕ) : ℝ) / p) : ℝ) : ℂ) *
            (Complex.I * Complex.exp (Complex.I * Real.pi * ((x.2 + x.1 : ℕ) : ℂ) / p)) := by
        intro x hx
        simp only [pairQ, mem_filter, mem_product] at hx
        rw [zetaC_sub_eq_sin hp.pos x.1 x.2 hx.2]
        push_cast; ring
      rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      push_cast
      rw [Finset.prod_const, hcardQ, ← Complex.exp_sum]
      have hsum_add : ∑ x ∈ pairQ, (x.2 + x.1) = (m - 1) * ∑ q ∈ Qset p, q := by
        have hswap : ∑ x ∈ pairQ, (x.2 + x.1) =
            ∑ x ∈ (Qset p ×ˢ Qset p).filter (fun x => x.2 < x.1), (x.2 + x.1) := by
          refine Finset.sum_nbij (fun x => (x.2, x.1)) ?_ ?_ ?_ (fun _ _ => by ring)
          · intro x hx; simp only [pairQ, mem_coe, mem_filter, mem_product] at hx ⊢
            exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩
          · intro a _ b _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
          · intro y hy; simp only [mem_coe, mem_filter, mem_product] at hy
            exact ⟨(y.2, y.1), by simp [pairQ, hy.1.1, hy.1.2, hy.2], rfl⟩
        have h2 : 2 * ∑ x ∈ pairQ, (x.2 + x.1) =
            ∑ x ∈ (Qset p ×ˢ Qset p).filter (fun x => x.1 ≠ x.2), (x.2 + x.1) := by
          rw [two_mul]
          conv_lhs => arg 2; rw [hswap]
          rw [← Finset.sum_union (by
            rw [Finset.disjoint_left]; intro x h1 h2; simp only [pairQ, mem_filter] at h1 h2; omega)]
          congr 1; ext ⟨a, b⟩; simp only [pairQ, mem_union, mem_filter, mem_product]
          exact ⟨fun h => by rcases h with ⟨h, hlt⟩ | ⟨h, hlt⟩ <;> exact ⟨h, by omega⟩,
            fun ⟨h, hne⟩ => by rcases lt_or_gt_of_ne hne with h1 | h2
                               · left; exact ⟨h, h1⟩
                               · right; exact ⟨h, h2⟩⟩
        have hfull : (∑ x ∈ (Qset p ×ˢ Qset p).filter (fun x => x.1 ≠ x.2), (x.2 + x.1)) +
            2 * (∑ q ∈ Qset p, q) = 2 * m * (∑ q ∈ Qset p, q) := by
          have hdiag : ∑ x ∈ (Qset p ×ˢ Qset p).filter (fun x => x.1 = x.2), (x.2 + x.1) =
              2 * ∑ q ∈ Qset p, q := by
            rw [Finset.mul_sum]
            refine Finset.sum_nbij (fun x => x.1) ?_ ?_ ?_ ?_
            · intro x hx; exact (mem_product.mp (mem_filter.mp hx).1).1
            · intro a ha b hb h; simp only [mem_coe, mem_filter] at ha hb
              exact Prod.ext h (ha.2.symm.trans (h.trans hb.2))
            · intro q hq; exact ⟨(q, q), by simp [mem_coe.mp hq], rfl⟩
            · intro x hx; simp only [mem_filter] at hx; rw [hx.2]; ring
          rw [← hdiag]
          have hdisj : Disjoint ((Qset p ×ˢ Qset p).filter (fun x => x.1 ≠ x.2))
              ((Qset p ×ˢ Qset p).filter (fun x => x.1 = x.2)) := by
            rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_filter] at h1 h2; exact h1.2 h2.2
          rw [← Finset.sum_union hdisj]
          have hu : ((Qset p ×ˢ Qset p).filter (fun x => x.1 ≠ x.2)) ∪
              ((Qset p ×ˢ Qset p).filter (fun x => x.1 = x.2)) = Qset p ×ˢ Qset p := by
            ext x; simp only [mem_union, mem_filter]; tauto
          rw [hu, Finset.sum_product]
          simp only [Finset.sum_add_distrib, Finset.sum_const, Qset_card hp4, smul_eq_mul]
          rw [← Finset.mul_sum]
          dsimp only [m]
          ring
        have hm1 : 1 ≤ m := by omega
        have h2m : 2 * m * ∑ q ∈ Qset p, q = 2 * ((m - 1) * ∑ q ∈ Qset p, q) + 2 * ∑ q ∈ Qset p, q := by
          zify [hm1]; ring
        rw [← h2, h2m] at hfull
        exact Nat.eq_of_mul_eq_mul_left two_pos (by omega)
      have hexp1 : Complex.exp (∑ x ∈ pairQ,
          Complex.I * Real.pi * ((x.2 + x.1 : ℕ) : ℂ) / p) = 1 := by
        have hsumC : ∑ x ∈ pairQ, Complex.I * Real.pi * ((x.2 + x.1 : ℕ) : ℂ) / p =
            Complex.I * Real.pi * ((∑ x ∈ pairQ, (x.2 + x.1) : ℕ) : ℂ) / p := by
          rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
        rw [hsumC, hsum_add]
        have hsum_dvd : p ∣ ∑ q ∈ Qset p, q := by
          have hd : p ∣ 3 * ∑ q ∈ Qset p, q := ⟨_, sum_Qset_mul_four hp4⟩
          rcases hp.dvd_mul.mp hd with h3' | h
          · have := Nat.le_of_dvd (by decide) h3'; omega
          · exact h
        rcases hsum_dvd with ⟨kQ, hkQ⟩
        have hm_even : m - 1 = 2 * ((m - 1) / 2) := by omega
        have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp.pos)
        rw [hkQ, hm_even]
        have harg : Complex.I * Real.pi * ((2 * ((m - 1) / 2) * (p * kQ) : ℕ) : ℂ) / (p : ℂ) =
            ((((m - 1) / 2) * kQ : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [hp0]
        rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
      simp only [← Nat.cast_add]
      rw [hexp1, mul_one]
  have hAQ_sq : (vander (Qset p) (fun q => (zetaC p) ^ q)) ^ 2 =
      (-1 : ℂ) ^ (m * (m - 1) / 2) * (p : ℂ) ^ ((p - 3) / 4) := by
    have hflip : ∏ x ∈ (Qset p ×ˢ Qset p).filter (fun x => x.2 < x.1),
        ((zetaC p) ^ x.2 - (zetaC p) ^ x.1) =
        (-1 : ℂ) ^ pairQ.card * ∏ x ∈ pairQ, ((zetaC p) ^ x.2 - (zetaC p) ^ x.1) := by
      have hswap : ∏ x ∈ (Qset p ×ˢ Qset p).filter (fun x => x.2 < x.1),
          ((zetaC p) ^ x.2 - (zetaC p) ^ x.1) =
          ∏ x ∈ pairQ, (-1 * ((zetaC p) ^ x.2 - (zetaC p) ^ x.1)) := by
        refine (Finset.prod_nbij (fun x => (x.2, x.1)) ?_ ?_ ?_ (fun _ _ => by ring)).symm
        · intro x hx; simp only [pairQ, mem_coe, mem_filter, mem_product] at hx ⊢
          exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩
        · intro a _ b _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
        · intro y hy; simp only [mem_coe, mem_filter, mem_product] at hy
          exact ⟨(y.2, y.1), by simp [pairQ, hy.1.1, hy.1.2, hy.2], rfl⟩
      rw [hswap, Finset.prod_mul_distrib, Finset.prod_const]
    have hdisj : Disjoint pairQ ((Qset p ×ˢ Qset p).filter (fun x => x.2 < x.1)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [pairQ, mem_filter] at h1 h2; omega
    have hu : pairQ ∪ (Qset p ×ˢ Qset p).filter (fun x => x.2 < x.1) =
        (Qset p ×ˢ Qset p).filter (fun x => x.1 ≠ x.2) := by
      ext ⟨a, b⟩; simp only [pairQ, mem_union, mem_filter, mem_product]
      exact ⟨fun h => by rcases h with ⟨h, hlt⟩ | ⟨h, hlt⟩ <;> exact ⟨h, by omega⟩,
        fun ⟨h, hne⟩ => by rcases lt_or_gt_of_ne hne with h1 | h2
                           · left; exact ⟨h, h1⟩
                           · right; exact ⟨h, h2⟩⟩
    have hprod := prod_Qset_diff_zetaC hp4 hp3
    rw [← hu, Finset.prod_union hdisj, hflip, hcardQ] at hprod
    have hneg_sq : (-1 : ℂ) ^ (m * (m - 1) / 2) * (-1 : ℂ) ^ (m * (m - 1) / 2) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    unfold vander
    change (∏ x ∈ pairQ, ((zetaC p) ^ x.2 - (zetaC p) ^ x.1)) ^ 2 = _
    calc (∏ x ∈ pairQ, ((zetaC p) ^ x.2 - (zetaC p) ^ x.1)) ^ 2
        = ((-1 : ℂ) ^ (m * (m - 1) / 2) * (-1 : ℂ) ^ (m * (m - 1) / 2)) *
          ((∏ x ∈ pairQ, ((zetaC p) ^ x.2 - (zetaC p) ^ x.1)) *
            (∏ x ∈ pairQ, ((zetaC p) ^ x.2 - (zetaC p) ^ x.1))) := by rw [hneg_sq, one_mul, sq]
      _ = (-1 : ℂ) ^ (m * (m - 1) / 2) *
          ((∏ x ∈ pairQ, ((zetaC p) ^ x.2 - (zetaC p) ^ x.1)) *
            ((-1 : ℂ) ^ (m * (m - 1) / 2) * ∏ x ∈ pairQ, ((zetaC p) ^ x.2 - (zetaC p) ^ x.1))) := by ring
      _ = (-1 : ℂ) ^ (m * (m - 1) / 2) * (p : ℂ) ^ ((p - 3) / 4) := by rw [hprod]
  rcases hAQ_arg with ⟨R, hRpos, hAQ_eq⟩
  have hR_sq : R ^ 2 = (p : ℝ) ^ ((p - 3) / 4) := by
    have hnorm := congrArg norm hAQ_sq
    rw [hAQ_eq, norm_pow, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (le_of_lt hRpos),
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow, Complex.norm_natCast] at hnorm
    exact hnorm
  constructor
  · intro hp8
    set t := (p - 3) / 8
    have hpt : (p - 3) / 4 = 2 * t := by omega
    have hR : R = (p : ℝ) ^ t := by
      have : R ^ 2 = ((p : ℝ) ^ t) ^ 2 := by rw [hR_sq, hpt, ← pow_mul, mul_comm]
      nlinarith [pow_pos hp_pos t]
    have hI : Complex.I ^ (m * (m - 1) / 2) = (-1 : ℂ) ^ t := by
      have hm_eq : m = 4 * t + 1 := by omega
      have hm1_eq : m - 1 = 4 * t := by omega
      have hexp : m * (m - 1) / 2 = 4 * (2 * t * t) + 2 * t := by
        rw [hm1_eq, hm_eq, show (4 * t + 1) * (4 * t) = 2 * (4 * (2 * t * t) + 2 * t) by ring,
          Nat.mul_div_cancel_left _ two_pos]
      rw [hexp, pow_add, pow_mul, show Complex.I ^ 4 = 1 by simp [pow_succ], one_pow, one_mul,
        pow_mul, Complex.I_sq]
    rw [hAQ_eq, hR, hI]; push_cast; ring
  · intro hp8
    set t := (p - 7) / 8
    have hpt : (p - 3) / 4 = 2 * t + 1 := by omega
    have hR : R = (p : ℝ) ^ t * Real.sqrt p := by
      have : R ^ 2 = ((p : ℝ) ^ t * Real.sqrt p) ^ 2 := by
        rw [hR_sq, hpt, mul_pow, ← pow_mul, Real.sq_sqrt (le_of_lt hp_pos), pow_succ, mul_comm t 2]
      nlinarith [mul_pos (pow_pos hp_pos t) (Real.sqrt_pos.mpr hp_pos)]
    have hI : Complex.I ^ (m * (m - 1) / 2) = (-1 : ℂ) ^ (t + 1) * Complex.I := by
      have hm_eq : m = 4 * t + 3 := by omega
      have hm1_eq : m - 1 = 4 * t + 2 := by omega
      have hexp : m * (m - 1) / 2 = 4 * (2 * t * t + 2 * t) + 2 * (t + 1) + 1 := by
        rw [hm1_eq, hm_eq, show (4 * t + 3) * (4 * t + 2) =
          2 * (4 * (2 * t * t + 2 * t) + 2 * (t + 1) + 1) by ring,
          Nat.mul_div_cancel_left _ two_pos]
      rw [hexp, pow_add, pow_add, pow_one, pow_mul, show Complex.I ^ 4 = 1 by simp [pow_succ],
        one_pow, one_mul, pow_mul, Complex.I_sq]
    rw [hAQ_eq, hR, hI, gaussSumC_eq_I_mul_sqrt hp4]; push_cast; ring

private lemma cyclotomic_dvd_of_aeval_zetaC_eq_zero {p : ℕ} [Fact p.Prime]
    (H : Polynomial ℤ) (hH : Polynomial.aeval (zetaC p) H = 0) :
    Polynomial.cyclotomic p ℤ ∣ H := by
  have hp : p.Prime := Fact.out
  have hprim : IsPrimitiveRoot (zetaC p) p := by
    simpa [zetaC, mul_div_assoc] using Complex.isPrimitiveRoot_exp p (ne_of_gt hp.pos)
  have hirr : Irreducible (Polynomial.cyclotomic p ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hp.pos
  have hroot_phi : Polynomial.aeval (zetaC p) (Polynomial.cyclotomic p ℚ) = 0 := by
    have h1 := Polynomial.isRoot_cyclotomic_iff (n := p) (R := ℂ) (μ := zetaC p)
    have h2 : Polynomial.IsRoot (Polynomial.cyclotomic p ℂ) (zetaC p) := h1.mpr hprim
    have hmap : (Polynomial.cyclotomic p ℚ).map (algebraMap ℚ ℂ) = Polynomial.cyclotomic p ℂ :=
      Polynomial.map_cyclotomic p (algebraMap ℚ ℂ)
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hmap]
    exact h2
  have hHq : Polynomial.aeval (zetaC p) (H.map (Int.castRingHom ℚ)) = 0 := by
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, Polynomial.aeval_map_algebraMap]
    exact hH
  have hdvd_Q : Polynomial.cyclotomic p ℚ ∣ H.map (Int.castRingHom ℚ) := by
    have hmin : minpoly ℚ (zetaC p) = Polynomial.cyclotomic p ℚ :=
      (minpoly.eq_of_irreducible_of_monic hirr hroot_phi (Polynomial.cyclotomic.monic p ℚ)).symm
    rw [← hmin]
    exact minpoly.dvd ℚ (zetaC p) hHq
  have hmon : (Polynomial.cyclotomic p ℤ).Monic := Polynomial.cyclotomic.monic p ℤ
  have hrem_zero : H %ₘ Polynomial.cyclotomic p ℤ = 0 := by
    have hmap_rem : (H %ₘ Polynomial.cyclotomic p ℤ).map (Int.castRingHom ℚ) = 0 := by
      rw [Polynomial.map_modByMonic (Int.castRingHom ℚ) hmon, Polynomial.map_cyclotomic]
      exact Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.cyclotomic.monic p ℚ) |>.mpr hdvd_Q
    exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      (by rw [hmap_rem, Polynomial.map_zero])
  exact (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mp hrem_zero

private lemma coeff_comp_one_add_X_eq_zero {p : ℕ} [Fact p.Prime]
    (H : Polynomial ℤ) (hH : Polynomial.aeval (zetaC p) H = 0) (j : ℕ) (hj : j < p - 1) :
    ((H.map (Int.castRingHom (ZMod p))).comp (1 + Polynomial.X)).coeff j = 0 := by
  have hp : p.Prime := Fact.out
  rcases cyclotomic_dvd_of_aeval_zetaC_eq_zero H hH with ⟨Q, hQ⟩
  have hphi_comp : ((Polynomial.cyclotomic p ℤ).map (Int.castRingHom (ZMod p))).comp
      (1 + Polynomial.X) = (Polynomial.X : Polynomial (ZMod p)) ^ (p - 1) := by
    rw [Polynomial.map_cyclotomic, Polynomial.cyclotomic_prime (ZMod p) p]
    have hmul : (Polynomial.X : Polynomial (ZMod p)) *
        ((∑ i ∈ Finset.range p, Polynomial.X ^ i).comp (1 + Polynomial.X)) =
        (Polynomial.X : Polynomial (ZMod p)) * (Polynomial.X : Polynomial (ZMod p)) ^ (p - 1) := by
      have hgeom : ((1 + Polynomial.X) - 1) *
          ((∑ i ∈ Finset.range p, (Polynomial.X : Polynomial (ZMod p)) ^ i).comp (1 + Polynomial.X)) =
          (1 + Polynomial.X) ^ p - 1 := by
        have h1 := geom_sum_mul (1 + (Polynomial.X : Polynomial (ZMod p))) p
        rw [Polynomial.sum_comp]
        simp only [Polynomial.pow_comp, Polynomial.X_comp]
        rw [mul_comm]; exact h1
      rw [show (1 + (Polynomial.X : Polynomial (ZMod p))) - 1 = Polynomial.X by ring] at hgeom
      rw [hgeom, add_pow_char, one_pow, add_sub_cancel_left, ← pow_succ',
        show p - 1 + 1 = p by omega]
    exact mul_left_cancel₀ Polynomial.X_ne_zero hmul
  rw [hQ, Polynomial.map_mul, Polynomial.mul_comp, hphi_comp, Polynomial.coeff_X_pow_mul']
  rw [if_neg (not_le_of_gt hj)]

private lemma sum_zmod_pow_eq_zero {p : ℕ} [Fact p.Prime] (d : ℕ) (hd0 : 0 < d) (hdp : d < p - 1) :
    ∑ x ∈ Finset.Icc 1 (p - 1), (x : ZMod p) ^ d = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hgd_ne : (g : ZMod p) ^ d ≠ 1 := by
    intro h
    have hgu : g ^ d = 1 := Units.ext (by simpa using h)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime hp]
    have hdvd : p - 1 ∣ d := by rw [← hord]; exact orderOf_dvd_of_pow_eq_one hgu
    have := Nat.le_of_dvd hd0 hdvd; omega
  have hmul : (g : ZMod p) ^ d * ∑ x ∈ Finset.Icc 1 (p - 1), (x : ZMod p) ^ d =
      ∑ x ∈ Finset.Icc 1 (p - 1), (x : ZMod p) ^ d := by
    rw [Finset.mul_sum]
    have h1 : ∀ x ∈ Finset.Icc 1 (p - 1), (g : ZMod p) ^ d * (x : ZMod p) ^ d =
        ((((g : ZMod p) * (x : ZMod p)).val : ℕ) : ZMod p) ^ d := by
      intro x _; rw [ZMod.natCast_zmod_val, mul_pow]
    rw [Finset.sum_congr rfl h1]
    refine Finset.sum_nbij (fun x => ((g : ZMod p) * (x : ZMod p)).val) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      simp only [mem_Icc] at hx ⊢
      have hxne : (x : ZMod p) ≠ 0 := by
        intro h; have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff x p).mp h); omega
      have hne : (g : ZMod p) * (x : ZMod p) ≠ 0 := mul_ne_zero g.ne_zero hxne
      have hpos : 0 < ((g : ZMod p) * (x : ZMod p)).val := by
        by_contra h; have hv : ((g : ZMod p) * (x : ZMod p)).val = 0 := by omega
        have := ZMod.natCast_zmod_val ((g : ZMod p) * (x : ZMod p))
        rw [hv, Nat.cast_zero] at this; exact hne this.symm
      have hlt := ((g : ZMod p) * (x : ZMod p)).val_lt
      omega
    · intro a ha b hb hab
      simp only [mem_coe, mem_Icc] at ha hb
      have hz : (g : ZMod p) * (a : ZMod p) = (g : ZMod p) * (b : ZMod p) := by
        rw [← ZMod.natCast_zmod_val ((g : ZMod p) * (a : ZMod p)),
          ← ZMod.natCast_zmod_val ((g : ZMod p) * (b : ZMod p))]
        exact congrArg Nat.cast hab
      have hval := congrArg ZMod.val (mul_left_cancel₀ g.ne_zero hz)
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hval
      exact hval
    · intro y hy
      simp only [mem_coe, mem_Icc] at hy
      have hyne : (y : ZMod p) ≠ 0 := by
        intro h; have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff y p).mp h); omega
      let x := ((g⁻¹ : (ZMod p)ˣ) * (y : ZMod p)).val
      have hxne : ((g⁻¹ : (ZMod p)ˣ) : ZMod p) * (y : ZMod p) ≠ 0 :=
        mul_ne_zero (g⁻¹).ne_zero hyne
      have hxpos : 0 < x := by
        by_contra h; have hv : x = 0 := by omega
        have := ZMod.natCast_zmod_val (((g⁻¹ : (ZMod p)ˣ) : ZMod p) * (y : ZMod p))
        rw [show (((g⁻¹ : (ZMod p)ˣ) : ZMod p) * (y : ZMod p)).val = 0 from hv, Nat.cast_zero] at this
        exact hxne this.symm
      have hxlt : x < p := (((g⁻¹ : (ZMod p)ˣ) : ZMod p) * (y : ZMod p)).val_lt
      refine ⟨x, by simp only [mem_coe, mem_Icc]; omega, ?_⟩
      dsimp only [x]
      rw [ZMod.natCast_zmod_val, ← mul_assoc, Units.mul_inv, one_mul, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega)]
  have hfac : ((g : ZMod p) ^ d - 1) * ∑ x ∈ Finset.Icc 1 (p - 1), (x : ZMod p) ^ d = 0 := by
    linear_combination hmul
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hgd_ne)

private lemma vander_Qset_mod_p {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) (hp3 : 3 < p) :
    (p % 8 = 3 → vander (Qset p) (fun q => (q : ZMod p)) = 1) ∧
    (p % 8 = 7 → vander (Qset p) (fun q => (q : ZMod p)) = (((p - 1) / 2).factorial : ZMod p)) := by
  have hp : p.Prime := Fact.out
  set m := (p - 1) / 2
  set pairQ := (Qset p ×ˢ Qset p).filter (fun x => x.1 < x.2)
  have hcardQ : pairQ.card = m * (m - 1) / 2 := card_pairQ hp4
  let GPoly : Polynomial ℤ :=
    ∏ x ∈ pairQ, Polynomial.X ^ x.1 * ∑ i ∈ Finset.range (x.2 - x.1), Polynomial.X ^ i
  let UPoly : Polynomial ℤ :=
    ∏ d ∈ Finset.Icc 1 (p - 1), ∑ i ∈ Finset.range d, Polynomial.X ^ i
  have hG_eval1 : (GPoly.map (Int.castRingHom (ZMod p))).eval 1 =
      vander (Qset p) (fun q => (q : ZMod p)) := by
    simp only [GPoly, Polynomial.map_prod, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_sum, Polynomial.map_X, Polynomial.eval_prod, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_finsetSum, Polynomial.eval_X, one_pow, one_mul,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    unfold vander
    refine Finset.prod_congr rfl fun x hx => ?_
    have hlt : x.1 < x.2 := (mem_filter.mp hx).2
    exact Nat.cast_sub (le_of_lt hlt)
  have hU_eval1 : (UPoly.map (Int.castRingHom (ZMod p))).eval 1 = -1 := by
    simp only [UPoly, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_prod, Polynomial.eval_finsetSum, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hfac : ∏ d ∈ Finset.Icc 1 (p - 1), (d : ZMod p) = ((p - 1).factorial : ZMod p) := by
      have : ∀ t : ℕ, ∏ d ∈ Finset.Icc 1 t, d = t.factorial := by
        intro t; induction t with
        | zero => simp
        | succ k ih => rw [Finset.prod_Icc_succ_top (by omega), Nat.factorial_succ, ih, mul_comm]
      simpa [Nat.cast_prod] using congrArg (fun n : ℕ => (n : ZMod p)) (this (p - 1))
    rw [hfac, ZMod.wilsons_lemma p]
  have hG_zeta : (zetaC p - 1) ^ (m * (m - 1) / 2) * Polynomial.aeval (zetaC p) GPoly =
      vander (Qset p) (fun q => (zetaC p) ^ q) := by
    rw [← hcardQ]
    simp only [GPoly, map_prod, map_mul, map_pow, map_sum, Polynomial.aeval_X]
    rw [← Finset.prod_const (zetaC p - 1), ← Finset.prod_mul_distrib]
    unfold vander
    refine Finset.prod_congr rfl fun x hx => ?_
    have hlt : x.1 < x.2 := (mem_filter.mp hx).2
    calc (zetaC p - 1) * ((zetaC p) ^ x.1 * ∑ i ∈ Finset.range (x.2 - x.1), (zetaC p) ^ i)
        = (zetaC p) ^ x.1 * ((∑ i ∈ Finset.range (x.2 - x.1), (zetaC p) ^ i) * (zetaC p - 1)) := by ring
      _ = (zetaC p) ^ x.1 * ((zetaC p) ^ (x.2 - x.1) - 1) := by rw [geom_sum_mul]
      _ = (zetaC p) ^ (x.1 + (x.2 - x.1)) - (zetaC p) ^ x.1 := by rw [mul_sub, mul_one, pow_add]
      _ = (zetaC p) ^ x.2 - (zetaC p) ^ x.1 := by rw [Nat.add_sub_cancel' (le_of_lt hlt)]
  have hU_zeta : (zetaC p - 1) ^ (p - 1) * Polynomial.aeval (zetaC p) UPoly = (p : ℂ) := by
    rw [← prod_zetaC_sub_one hp4]
    simp only [UPoly, map_prod, map_sum, map_pow, Polynomial.aeval_X]
    have hpow : (zetaC p - 1) ^ (p - 1) = ∏ _d ∈ Finset.Icc 1 (p - 1), (zetaC p - 1) := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun d _ => ?_
    rw [mul_comm, geom_sum_mul]
  have hzm1_ne : zetaC p - 1 ≠ 0 := by
    intro h
    have h1 : (zetaC p) ^ 1 = 1 := by simpa using sub_eq_zero.mp h
    have hd := (zetaC_pow_eq_one_iff hp.pos 1).mp h1
    have := Nat.le_of_dvd one_pos hd; omega
  constructor
  · intro hp8
    set t := (p - 3) / 8
    have hexp : m * (m - 1) / 2 = (p - 1) * t := by
      have hm_eq : m = 4 * t + 1 := by omega
      have hm1_eq : m - 1 = 4 * t := by omega
      have hp1 : p - 1 = 8 * t + 2 := by omega
      rw [hm1_eq, hm_eq, hp1, show (4 * t + 1) * (4 * t) = 2 * ((8 * t + 2) * t) by ring,
        Nat.mul_div_cancel_left _ two_pos]
    let H : Polynomial ℤ := GPoly - (-1 : Polynomial ℤ) ^ t * UPoly ^ t
    have hH : Polynomial.aeval (zetaC p) H = 0 := by
      have hmul : (zetaC p - 1) ^ ((p - 1) * t) * Polynomial.aeval (zetaC p) H = 0 := by
        simp only [H, map_sub, map_mul, map_pow, map_neg, map_one]
        rw [mul_sub, ← hexp, hG_zeta, (vander_Qset_zetaC_eq hp4 hp3).1 hp8]
        have h2 : (zetaC p - 1) ^ ((p - 1) * t) * ((-1 : ℂ) ^ t * (Polynomial.aeval (zetaC p) UPoly) ^ t) =
            (-1 : ℂ) ^ t * ((zetaC p - 1) ^ (p - 1) * Polynomial.aeval (zetaC p) UPoly) ^ t := by
          rw [pow_mul, mul_pow]; ring
        rw [hexp, h2, hU_zeta, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hzm1_ne)
    have hcoeff0 := coeff_comp_one_add_X_eq_zero H hH 0 (by omega)
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X, add_zero] at hcoeff0
    simp only [H, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg,
      Polynomial.map_one, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_neg, Polynomial.eval_one, hG_eval1, hU_eval1] at hcoeff0
    have hneg_sq : (-1 : ZMod p) ^ t * (-1 : ZMod p) ^ t = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hneg_sq] at hcoeff0
    exact sub_eq_zero.mp hcoeff0
  · intro hp8
    set t := (p - 7) / 8
    have hexp : m * (m - 1) / 2 = (p - 1) * t + m := by
      have hm_eq : m = 4 * t + 3 := by omega
      have hm1_eq : m - 1 = 4 * t + 2 := by omega
      have hp1 : p - 1 = 8 * t + 6 := by omega
      rw [hm1_eq, hm_eq, hp1, show (4 * t + 3) * (4 * t + 2) = 2 * ((8 * t + 6) * t + (4 * t + 3)) by ring,
        Nat.mul_div_cancel_left _ two_pos]
    let PgPoly : Polynomial ℤ :=
      ∑ x ∈ Finset.Icc 1 (p - 1), Polynomial.C (legendreSym p (x : ℤ)) * Polynomial.X ^ x
    have hPg_zeta : Polynomial.aeval (zetaC p) PgPoly = gaussSumC p := by
      rw [gaussSumC_eq_legendre hp4]
      simp [PgPoly]
    let H : Polynomial ℤ :=
      (Polynomial.X - 1) ^ m * GPoly - (-1 : Polynomial ℤ) ^ (t + 1) * UPoly ^ t * PgPoly
    have hH : Polynomial.aeval (zetaC p) H = 0 := by
      have hmul : (zetaC p - 1) ^ ((p - 1) * t) * Polynomial.aeval (zetaC p) H = 0 := by
        simp only [H, map_sub, map_mul, map_pow, map_neg, map_one, Polynomial.aeval_X, hPg_zeta]
        rw [mul_sub, ← mul_assoc, ← pow_add, ← hexp, hG_zeta, (vander_Qset_zetaC_eq hp4 hp3).2 hp8]
        have h2 : (zetaC p - 1) ^ ((p - 1) * t) *
            ((-1 : ℂ) ^ (t + 1) * (Polynomial.aeval (zetaC p) UPoly) ^ t * gaussSumC p) =
            (-1 : ℂ) ^ (t + 1) * ((zetaC p - 1) ^ (p - 1) * Polynomial.aeval (zetaC p) UPoly) ^ t *
              gaussSumC p := by
          rw [pow_mul, mul_pow]; ring
        rw [h2, hU_zeta, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hzm1_ne)
    have hcoeff_m := coeff_comp_one_add_X_eq_zero H hH m (by omega)
    have hPg_coeff : ∀ j : ℕ, j ≤ m →
        ((PgPoly.map (Int.castRingHom (ZMod p))).comp (1 + Polynomial.X)).coeff j =
          if j < m then 0 else -((m.factorial : ZMod p)⁻¹) := by
      intro j hj
      have hcomp : (PgPoly.map (Int.castRingHom (ZMod p))).comp (1 + Polynomial.X) =
          ∑ x ∈ Finset.Icc 1 (p - 1),
            Polynomial.C ((x : ZMod p) ^ m) * (1 + Polynomial.X) ^ x := by
        simp only [PgPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.sum_comp, Polynomial.mul_comp,
          Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 2
        have heuler := legendreSym.eq_pow p (x : ℤ)
        rw [show p / 2 = m by omega] at heuler
        simpa using heuler
      rw [hcomp, Polynomial.finsetSum_coeff]
      have hterm : ∀ x ∈ Finset.Icc 1 (p - 1),
          (Polynomial.C ((x : ZMod p) ^ m) * (1 + Polynomial.X) ^ x).coeff j =
          (x : ZMod p) ^ m * ((Nat.choose x j : ℕ) : ZMod p) := by
        intro x _
        rw [Polynomial.coeff_C_mul, add_comm (1 : Polynomial (ZMod p)) Polynomial.X,
          Polynomial.coeff_X_add_one_pow]
      rw [Finset.sum_congr rfl hterm]
      have hjfac_ne : (j.factorial : ZMod p) ≠ 0 := by
        intro h
        have hd : p ∣ j.factorial := (ZMod.natCast_eq_zero_iff j.factorial p).mp h
        have hle := hp.dvd_factorial.mp hd
        omega
      apply mul_left_cancel₀ hjfac_ne
      rw [Finset.mul_sum]
      let fPoly : Polynomial (ZMod p) :=
        ∏ i ∈ Finset.range j, (Polynomial.X - Polynomial.C (i : ZMod p))
      have hfPoly_eval : ∀ x : ℕ, fPoly.eval (x : ZMod p) = ((x.descFactorial j : ℕ) : ZMod p) := by
        intro x
        dsimp only [fPoly]
        clear * -
        induction j with
        | zero => simp
        | succ k ih =>
          rw [Finset.prod_range_succ, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, ih, Nat.descFactorial_succ, Nat.cast_mul]
          by_cases hkx : k ≤ x
          · rw [Nat.cast_sub hkx]; ring
          · have hzero : x.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
            simp [hzero]
      have hdesc : ∀ x ∈ Finset.Icc 1 (p - 1),
          (j.factorial : ZMod p) * ((x : ZMod p) ^ m * ((Nat.choose x j : ℕ) : ZMod p)) =
          (x : ZMod p) ^ m * fPoly.eval (x : ZMod p) := by
        intro x _
        have hnat : j.factorial * x.choose j = x.descFactorial j :=
          (Nat.descFactorial_eq_factorial_mul_choose x j).symm
        have hcast : (j.factorial : ZMod p) * ((x.choose j : ℕ) : ZMod p) =
            ((x.descFactorial j : ℕ) : ZMod p) := by
          simpa [Nat.cast_mul] using congrArg (fun n : ℕ => (n : ZMod p)) hnat
        rw [hfPoly_eval]
        linear_combination (x : ZMod p) ^ m * hcast
      rw [Finset.sum_congr rfl hdesc]
      have hmon_poch : fPoly.Monic :=
        Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
      have hdeg_poch : fPoly.natDegree = j := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      have hexpand : ∑ x ∈ Finset.Icc 1 (p - 1),
          (x : ZMod p) ^ m * fPoly.eval (x : ZMod p) =
          ∑ k ∈ Finset.range (j + 1),
            fPoly.coeff k * ∑ x ∈ Finset.Icc 1 (p - 1), (x : ZMod p) ^ (m + k) := by
        have heval : ∀ x ∈ Finset.Icc 1 (p - 1),
            (x : ZMod p) ^ m * fPoly.eval (x : ZMod p) =
            ∑ k ∈ Finset.range (j + 1), fPoly.coeff k * (x : ZMod p) ^ (m + k) := by
          intro x _
          rw [Polynomial.eval_eq_sum_range' (show fPoly.natDegree < j + 1 by omega),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [pow_add]; ring
        rw [Finset.sum_congr rfl heval, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      rw [hexpand]
      split_ifs with hlt
      · rw [mul_zero]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkj : k < j + 1 := mem_range.mp hk
        rw [sum_zmod_pow_eq_zero (m + k) (by omega) (by omega), mul_zero]
      · have hjm : j = m := by omega
        subst hjm
        rw [Finset.sum_range_succ]
        have hlow : ∑ k ∈ Finset.range m,
            fPoly.coeff k * ∑ x ∈ Finset.Icc 1 (p - 1), (x : ZMod p) ^ (m + k) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkm : k < m := mem_range.mp hk
          rw [sum_zmod_pow_eq_zero (m + k) (by omega) (by omega), mul_zero]
        rw [hlow, zero_add]
        have hlead : fPoly.coeff m = 1 := by
          rw [← hdeg_poch]; exact hmon_poch.leadingCoeff
        have htop : ∑ x ∈ Finset.Icc 1 (p - 1), (x : ZMod p) ^ (m + m) = -1 := by
          have h1 : ∀ x ∈ Finset.Icc 1 (p - 1), (x : ZMod p) ^ (m + m) = 1 := by
            intro x hx
            simp only [mem_Icc] at hx
            have hxne : (x : ZMod p) ≠ 0 := by
              intro h; have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff x p).mp h); omega
            rw [show m + m = p - 1 by omega]
            exact ZMod.pow_card_sub_one_eq_one hxne
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc]
          simp only [show p - 1 + 1 - 1 = p - 1 by omega, nsmul_eq_mul, mul_one]
          rw [Nat.cast_sub hp.one_le, ZMod.natCast_self, zero_sub, Nat.cast_one]
        rw [hlead, one_mul, htop, mul_neg, mul_inv_cancel₀ hjfac_ne]
    simp only [H, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg,
      Polynomial.map_one, Polynomial.map_X, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.neg_comp, Polynomial.one_comp, Polynomial.X_comp,
      Polynomial.coeff_sub] at hcoeff_m
    have hX1 : (1 + (Polynomial.X : Polynomial (ZMod p)) - 1) ^ m = Polynomial.X ^ m := by
      congr 1; ring
    rw [hX1, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X, add_zero, hG_eval1] at hcoeff_m
    have hsec : (((-1 : Polynomial (ZMod p)) ^ (t + 1) *
        (UPoly.map (Int.castRingHom (ZMod p))).comp (1 + Polynomial.X) ^ t) *
        (PgPoly.map (Int.castRingHom (ZMod p))).comp (1 + Polynomial.X)).coeff m =
        -((m.factorial : ZMod p)⁻¹) * (-1 : ZMod p) ^ (t + 1) * (-1 : ZMod p) ^ t := by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [Finset.sum_eq_single 0]
      · simp only [Nat.sub_zero, hPg_coeff m le_rfl, lt_irrefl, ↓reduceIte]
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_comp,
          Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, add_zero, hU_eval1]
        ring
      · intro k hk hk0
        have hkm : m - k < m := by
          have := mem_range.mp hk; omega
        rw [hPg_coeff (m - k) (by omega), if_pos hkm, mul_zero]
      · intro h; exact absurd (mem_range.mpr (by omega)) h
    rw [hsec] at hcoeff_m
    have hneg_prod : (-1 : ZMod p) ^ (t + 1) * (-1 : ZMod p) ^ t = -1 := by
      rw [pow_succ, mul_comm ((-1 : ZMod p) ^ t), mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [mul_assoc, hneg_prod] at hcoeff_m
    have hinv_eq : vander (Qset p) (fun q => (q : ZMod p)) = (m.factorial : ZMod p)⁻¹ := by
      linear_combination hcoeff_m
    have hm_sq : (m.factorial : ZMod p) * (m.factorial : ZMod p) = 1 := by
      have hp2 : p ≠ 2 := by omega
      have hwp := wilsons_pair hp2 m (by omega)
      rw [show p - 1 - m = m by omega] at hwp
      rw [hwp]
      have hev : Even (m + 1) := ⟨(p + 1) / 4, by omega⟩
      exact hev.neg_one_pow
    have hm_inv : (m.factorial : ZMod p)⁻¹ = (m.factorial : ZMod p) := by
      have hne : (m.factorial : ZMod p) ≠ 0 := by
        intro h; rw [h, zero_mul] at hm_sq; exact zero_ne_one hm_sq
      apply mul_left_cancel₀ hne
      rw [mul_inv_cancel₀ hne, hm_sq]
    rw [hinv_eq, hm_inv]

private lemma main_proof : ∀ p : ℕ, p.Prime → p % 4 = 3 → T p % 2 = ((p + 1) / 8) % 2 := by
  intro p hp hp4
  by_cases hp3 : p = 3
  · subst hp3; decide
  · have hgt3 : 3 < p := by have := hp.two_le; omega
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := by omega
    have h1 := vander_fMod_eq (p := p) hp4
    have h2 := vander_image_eq (Finset.Icc 0 ((p - 1) / 2)) (fMod p)
      (fMod_injOn hp hp4) (fun x => (x : ZMod p))
    rw [← T_eq_invCount hp4] at h2
    have hA0 : (Finset.Icc 0 ((p - 1) / 2)).image (fMod p) = A0 p := rfl
    rw [hA0, vander_A0_eq hp4] at h2
    have hcomb : (-1 : ZMod p) ^ ((p + 1) / 4) =
        (-1 : ZMod p) ^ (T p) * ((-1 : ZMod p) ^ invCount (A0 p) (psi0 p) *
          vander (Qset p) (fun q => (q : ZMod p))) := h1.symm.trans h2
    have hpsi_pow : (-1 : ZMod p) ^ invCount (A0 p) (psi0 p) =
        (-1 : ZMod p) ^ ((Qall p).filter (fun x => x % 4 = 0)).card :=
      (neg_one_pow_eq_iff_mod_two hp2 _ _).mpr (invCount_psi0_mod_two hp4)
    rw [hpsi_pow] at hcomb
    have hmod8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
    rcases hmod8 with hp8 | hp8
    · rw [(vander_Qset_mod_p hp4 hgt3).1 hp8, mul_one, c0_mod_8_eq_3 hp8] at hcomb
      have hpow_eq : (-1 : ZMod p) ^ (T p + (1 + (p - 3) / 8)) =
          (-1 : ZMod p) ^ ((p + 1) / 4) := by
        rw [pow_add, hcomb]
      have hmod := (neg_one_pow_eq_iff_mod_two hp2 _ _).mp hpow_eq
      omega
    · rw [(vander_Qset_mod_p hp4 hgt3).2 hp8, m_factorial_eq_neg_one_pow_gt hp4] at hcomb
      have hc0 := c0_mod_8_eq_7 hp8
      have hc0_pow : (-1 : ZMod p) ^ ((Qall p).filter (fun x => x % 4 = 0)).card =
          (-1 : ZMod p) ^ (((Qquarter p 2).card + (Qquarter p 3).card) + (p + 1) / 8) :=
        (neg_one_pow_eq_iff_mod_two hp2 _ _).mpr hc0
      rw [hc0_pow] at hcomb
      have hpow_eq : (-1 : ZMod p) ^ (T p + (((Qquarter p 2).card + (Qquarter p 3).card) +
          (p + 1) / 8 + ((Qquarter p 2).card + (Qquarter p 3).card))) =
          (-1 : ZMod p) ^ ((p + 1) / 4) := by
        rw [pow_add, pow_add, hcomb]
      have hmod := (neg_one_pow_eq_iff_mod_two hp2 _ _).mp hpow_eq
      omega

end OMA.A320260Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a320260.main :=
  OMA.A320260Proof.main_proof
