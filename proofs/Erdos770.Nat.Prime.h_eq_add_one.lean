import FormalConjectures.ErdosProblems.«770»

/-! Unifies both directions of `Erdos770.h n = n + 1 ↔ (n + 1).Prime` using a single root-counting
contradiction over `ZMod q` (at most `n` roots of `X^n - 1` vs `n + 1` distinct residues `1..n+1`). -/

open Finset

theorem OMA.solution : type_of% @Erdos770.Nat.Prime.h_eq_add_one := by
  intro n hn
  have cast_pow {q i : ℕ} (hi : 1 ≤ i) (h : q ∣ i ^ n - 1) : ((i : ℕ) : ZMod q) ^ n = 1 := by
    have h1 := (ZMod.natCast_eq_zero_iff (i ^ n - 1) q).mpr h
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hi), sub_eq_zero] at h1
    exact_mod_cast h1
  have roots {q : ℕ} [Fact q.Prime] (hq : n + 1 < q)
      (h : ∀ i ∈ Icc 1 (n + 1), ((i : ℕ) : ZMod q) ^ n = 1) : False := by
    have hinj : Set.InjOn (fun i : ℕ => (i : ZMod q)) (Icc 1 (n + 1) : Finset ℕ) :=
      fun a ha b hb hab => by
        simp only [coe_Icc, Set.mem_Icc] at ha hb
        have := (ZMod.natCast_eq_natCast_iff' a b q).mp hab
        rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    have hsub : (Icc 1 (n + 1)).image (fun i : ℕ => (i : ZMod q)) ⊆
        (Polynomial.nthRoots n (1 : ZMod q)).toFinset := fun _ hx => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots (by omega)).mpr (h i hi))
    have h1 := card_le_card hsub
    rw [card_image_of_injOn hinj, Nat.card_Icc] at h1
    have h2 := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n (1 : ZMod q))
    omega
  have pgt {q k : ℕ} (hq : q.Prime) (h : ∀ i ∈ Icc 2 k, q ∣ i ^ n - 1) : k < q := by
    by_contra hc
    refine hq.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right (h q (mem_Icc.mpr ⟨hq.two_le, by omega⟩))).mp ?_))
    rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ hq.pos)]
    exact dvd_pow_self q (by omega)
  have gcd_one {k : ℕ} (hk : n ≤ k) (hcomp : k = n → ¬(n + 1).Prime) :
      ((Icc 2 k).image fun i => i ^ n - 1).gcd id = 1 := by
    rw [Nat.eq_one_iff_not_exists_prime_dvd]
    intro q hq hd
    have hall : ∀ i ∈ Icc 2 k, q ∣ i ^ n - 1 := fun i hi =>
      hd.trans (Finset.gcd_dvd (f := id) (mem_image_of_mem _ hi))
    have hlt := pgt hq hall
    have : Fact q.Prime := ⟨hq⟩
    have hqgt : n + 1 < q := by
      rcases Nat.eq_or_lt_of_le hk with rfl | hgt
      · have hne : q ≠ n + 1 := fun e => hcomp rfl (e ▸ hq)
        omega
      · omega
    refine roots hqgt fun i hi => ?_
    rw [mem_Icc] at hi
    rcases Nat.eq_or_lt_of_le hi.1 with rfl | h1
    · simp
    by_cases hik : i ≤ k
    · exact cast_pow (by omega) (hall i (mem_Icc.mpr ⟨by omega, hik⟩))
    · have hkn : k = n := by omega
      obtain ⟨a, ⟨b, hab⟩, ha2, halt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) (hcomp hkn)
      have hb2 : 2 ≤ b := by rcases b with _ | _ | b <;> simp at hab ⊢ <;> omega
      rw [show i = a * b by omega, Nat.cast_mul, mul_pow,
        cast_pow (by omega) (hall a (mem_Icc.mpr ⟨ha2, by omega⟩)),
        cast_pow (by omega) (hall b (mem_Icc.mpr ⟨hb2, by nlinarith⟩)), one_mul]
  unfold Erdos770.h
  constructor
  · intro h; by_contra hnp
    have : n + 1 ≤ n := by
      exact_mod_cast h.symm.le.trans (sInf_le ⟨(by exact_mod_cast hn : (2 : ℕ∞) < (n : ℕ)), by
        rw [ENat.toNat_natCast]; exact gcd_one le_rfl fun _ => hnp⟩)
    omega
  · intro hp
    apply le_antisymm
    · refine sInf_le ⟨(by exact_mod_cast (by omega : 2 < n + 1) : (2 : ℕ∞) < ((n + 1 : ℕ) : ℕ∞)), ?_⟩
      change ((Icc 2 ((n + 1 : ℕ) : ℕ∞).toNat).image fun i => i ^ n - 1).gcd id = 1
      rw [ENat.toNat_natCast]; exact gcd_one (by omega) (by omega)
    · refine le_sInf fun m ⟨hm2, hmg⟩ => ?_
      cases m with
      | top => exact le_top
      | coe k =>
        rw [ENat.toNat_natCast] at hmg
        have hk2 : 2 < k := by exact_mod_cast hm2
        by_contra hc
        have hkn : k ≤ n := by by_contra h4; exact hc (by exact_mod_cast (by omega : n + 1 ≤ k))
        have : Fact (n + 1).Prime := ⟨hp⟩
        have hd : n + 1 ∣ ((Icc 2 k).image fun i => i ^ n - 1).gcd id := Finset.dvd_gcd fun b hb => by
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hb; rw [mem_Icc] at hi
          have hi0 : ((i : ℕ) : ZMod (n + 1)) ≠ 0 := fun h0 => by
            have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h0); omega
          have h1 := ZMod.pow_card_sub_one_eq_one hi0
          rw [Nat.add_sub_cancel] at h1
          dsimp only [id_eq]
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), sub_eq_zero]
          exact_mod_cast h1
        rw [hmg] at hd; have := Nat.dvd_one.mp hd; omega
