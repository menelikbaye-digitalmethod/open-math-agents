import OMAStatements.S_oeis_a308828
import Mathlib.NumberTheory.Multiplicity

namespace OMA.A308828Proof
open OMA.S_oeis_a308828
open Finset

private def Good (n b c : ℕ) : Prop :=
  ∀ r < n, ∃ i ∈ Icc 1 n, lcg n b c i = r

private def geom (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => b * geom b i + 1

private theorem geom_pos (b i : ℕ) : 0 < geom b (i + 1) := by simp [geom]

private theorem geom_one (i : ℕ) : geom 1 i = i := by
  induction i <;> simp_all [geom]

private theorem geom_mul_sub {b : ℕ} (hb : 1 ≤ b) (i : ℕ) :
    (b - 1) * geom b i + 1 = b ^ i := by
  induction i with
  | zero => simp [geom]
  | succ i ih =>
    rw [geom, pow_succ, ← ih]
    have h : b - 1 + 1 = b := by omega
    linear_combination h

private theorem geom_add (b i j : ℕ) :
    geom b (i + j) = b ^ j * geom b i + geom b j := by
  induction j with
  | zero => simp [geom]
  | succ j ih => rw [Nat.add_succ, geom, geom, ih, pow_succ]; ring

private theorem lcg_eq (n b c i : ℕ) : lcg n b c i = (c * geom b i) % n := by
  induction i with
  | zero => simp [lcg, geom]
  | succ i ih =>
    rw [lcg, ih, geom, Nat.mul_add, Nat.mul_one, ← mul_assoc, mul_comm c b, mul_assoc]
    exact (Nat.add_mod _ _ _).trans (by rw [Nat.mul_mod_mod, ← Nat.add_mod])

private theorem geom_cast_succ {n b i : ℕ} :
    (geom b (i + 1) : ZMod n) = b * (geom b i : ZMod n) + 1 := by
  simp [geom]

private theorem lcg_cast {n b c i : ℕ} (d : ℕ) (hd : d ∣ n) :
    (lcg n b c i : ZMod d) = c * (geom b i : ZMod d) := by
  rw [lcg_eq, ← ZMod.natCast_mod ((c * geom b i) % n) d, Nat.mod_mod_of_dvd _ hd, ZMod.natCast_mod, Nat.cast_mul]

private theorem local_cover {n b c d : ℕ} [NeZero d] (h : Good n b c)
    (hd : d ∣ n) (hdn : d ≤ n) (x : ZMod d) :
    ∃ i : ℕ, 0 < i ∧ (c : ZMod d) * (geom b i : ZMod d) = x := by
  obtain ⟨i, hi, hix⟩ := h x.val ((ZMod.val_lt x).trans_le hdn)
  refine ⟨i, (mem_Icc.mp hi).1, ?_⟩
  rw [← lcg_cast d hd, hix, ZMod.natCast_zmod_val]

-- When the multiplier differs from one, the affine map has a fixed point modulo p.
private theorem prime_conditions {n b c p : ℕ} (hn : 0 < n) (h : Good n b c)
    (hp : p.Prime) (hpn : p ∣ n) : ¬p ∣ c ∧ (b : ZMod p) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have cover := local_cover h hpn (Nat.le_of_dvd hn hpn)
  have hc : (c : ZMod p) ≠ 0 := by
    obtain ⟨i, _, hi⟩ := cover 1
    intro hzero
    simp [hzero] at hi
  have hb : (b : ZMod p) ≠ 0 := by
    obtain ⟨i, hi, hx⟩ := cover 0
    cases i with
    | zero => omega
    | succ i => intro hb; simp [geom_cast_succ, hb, hc] at hx
  refine ⟨fun h => hc ((ZMod.natCast_eq_zero_iff c p).2 h), ?_⟩
  by_contra hb1
  have hbsub : (b : ZMod p) - 1 ≠ 0 := sub_ne_zero.mpr hb1
  obtain ⟨i, _, hi⟩ := cover (-(c : ZMod p) / ((b : ZMod p) - 1))
  have he (j : ℕ) : ((b : ZMod p) - 1) * (geom b j : ZMod p) + 1 = (b : ZMod p) ^ j := by
    induction j with
    | zero => simp [geom]
    | succ j ih => rw [geom_cast_succ, pow_succ, ← ih]; ring
  have hz : ((b : ZMod p) - 1) * ((c : ZMod p) * (geom b i : ZMod p)) = -(c : ZMod p) := by
    rw [hi, mul_comm, div_mul_cancel₀ _ hbsub]
  have hh : (c : ZMod p) * (b : ZMod p) ^ i = 0 := by
    rw [← he]
    linear_combination hz
  exact (mul_ne_zero hc (pow_ne_zero _ hb)) hh


private theorem four_condition {n b c : ℕ} (hn : 0 < n) (h : Good n b c)
    (h4 : 4 ∣ n) : (b : ZMod 4) = 1 := by
  have h2 : 2 ∣ n := dvd_trans (by decide : 2 ∣ 4) h4
  have ⟨hc, hb⟩ := prime_conditions hn h Nat.prime_two h2
  have hb' : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (b : ZMod 4) = 1 := by
    simpa only [map_natCast] using hb
  have cases4 : ∀ x : ZMod 4, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x = 1 →
      x = 1 ∨ x = -1 := by decide
  rcases cases4 _ hb' with hh | hh
  · exact hh
  have hg (i : ℕ) : (geom b i : ZMod 4) = 0 ∨ (geom b i : ZMod 4) = 1 := by
    induction i with
    | zero => simp [geom]
    | succ i ih => rcases ih with ih | ih <;> simp [geom_cast_succ, hh, ih]
  obtain ⟨i, _, hi⟩ := local_cover h h4 (Nat.le_of_dvd hn h4) (2 : ZMod 4)
  rcases hg i with hgi | hgi
  · rw [hgi, mul_zero] at hi
    exact False.elim ((by decide : (0 : ZMod 4) ≠ 2) hi)
  · rw [hgi, mul_one] at hi
    have hz := congrArg (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) hi
    rw [map_natCast, show ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (2 : ZMod 4) = 0 by decide] at hz
    exact False.elim (hc ((ZMod.natCast_eq_zero_iff c 2).mp hz))

-- Lifting the exponent transfers divisibility of the geometric sum to its length.
private theorem prime_geom {p b j k : ℕ} (hp : p.Prime) (hb : 1 ≤ b)
    (hp1 : p ∣ b - 1) (h4 : p = 2 → 2 ≤ k → 4 ∣ b - 1) :
    p ^ k ∣ geom b j ↔ p ^ k ∣ j := by
  by_cases he : b = 1
  · subst b; simp [geom_one]
  have hsub : b - 1 ≠ 0 := by omega
  have hprod : (b - 1) * geom b j = b ^ j - 1 := by
    have := geom_mul_sub hb j
    omega
  have hnb : ¬p ∣ b := by
    intro h
    have := Nat.dvd_sub h hp1
    rw [Nat.sub_sub_self hb] at this
    exact hp.not_dvd_one this
  have hfinite : emultiplicity p (b - 1) ≠ ⊤ := by
    rw [← padicValNat_eq_emultiplicity_of_ne_one hp.ne_one hsub]
    simp
  by_cases htwo : p = 2
  · subst p
    rcases k with _ | _ | k
    · simp
    · have hcast : (b : ZMod 2) = 1 := by
        have hh := (ZMod.natCast_eq_zero_iff (b - 1) 2).2 hp1
        rwa [Nat.cast_sub hb, Nat.cast_one, sub_eq_zero] at hh
      have hg (i : ℕ) : (geom b i : ZMod 2) = i := by
        induction i with
        | zero => simp [geom]
        | succ i ih => simp [geom_cast_succ, hcast, ih]
      simp only [← ZMod.natCast_eq_zero_iff, hg]
    · have h4' := h4 rfl (by omega)
      have e := Int.two_pow_sub_pow' (x := (b : ℤ)) (y := 1) j
        (by exact_mod_cast h4') (by exact_mod_cast hnb)
      have e' : emultiplicity (2 : ℕ) (b ^ j - 1) =
          emultiplicity (2 : ℕ) (b - 1) + emultiplicity (2 : ℕ) j := by
        have hpow : 1 ≤ b ^ j := Nat.one_le_pow _ _ hb
        simpa only [one_pow, ← Int.natCast_one, ← Int.natCast_pow, ← Int.natCast_sub hpow,
          ← Int.natCast_sub hb, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, Int.natCast_emultiplicity] using e
      rw [← hprod, emultiplicity_mul Nat.prime_two.prime] at e'
      have ee := WithTop.add_left_cancel hfinite e'
      rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity, ee]
  · have e := Nat.emultiplicity_pow_sub_pow (y := 1) hp
        ((hp.odd_of_ne_two htwo)) hp1 hnb j
    rw [one_pow, ← hprod, emultiplicity_mul hp.prime] at e
    have ee := WithTop.add_left_cancel hfinite e
    rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity, ee]

private theorem coprime_of_local {n c : ℕ} (h : ∀ p : ℕ, p.Prime → p ∣ n → ¬p ∣ c) :
    c.Coprime n := by
  by_contra hc
  obtain ⟨p, hp, hpc, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  exact h p hp hpn hpc

private theorem sufficient {n b c : ℕ} (hn : 0 < n) (hb : 1 ≤ b) (hc : c.Coprime n)
    (hp1 : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ b - 1)
    (h4 : 4 ∣ n → 4 ∣ b - 1) : Good n b c := by
  classical
  have hbc : b.Coprime n := coprime_of_local fun p hp hpn hpb => by
    have hh := Nat.dvd_sub hpb (hp1 p hp hpn)
    rw [Nat.sub_sub_self hb] at hh
    exact hp.not_dvd_one hh
  let x (i : ℕ) := lcg n b c i
  have hlt (i : ℕ) : x i < n := by
    dsimp [x]
    rw [lcg_eq]
    exact Nat.mod_lt _ hn
  have hdistinct {i j : ℕ} (hij : i < j) (hi : 1 ≤ i) (hj : j ≤ n) : x i ≠ x j := by
    intro he
    have hx : (x i : ZMod n) = (x j : ZMod n) := congrArg (fun t : ℕ => (t : ZMod n)) he
    simp only [x, lcg_cast n (dvd_refl n)] at hx
    have huv (d : ℕ) : n ∣ geom b d → n ∣ d := by
      intro hd
      apply (Nat.dvd_iff_prime_pow_dvd_dvd d n).2
      intro p k hp hpk
      rcases k with _ | k
      · simp
      have hpn := (dvd_pow_self p (Nat.succ_ne_zero k)).trans hpk
      apply (prime_geom hp hb (hp1 p hp hpn) ?_).1 (hpk.trans hd)
      intro htwo hk
      apply h4
      subst p
      exact (pow_dvd_pow 2 hk).trans hpk
    have hdiff : j = (j - i) + i := by omega
    conv_rhs at hx => rw [hdiff, geom_add]
    push_cast at hx
    have hz : (c : ZMod n) * (b : ZMod n) ^ i * (geom b (j - i) : ZMod n) = 0 := by
      linear_combination -hx
    have hu : IsUnit ((c : ZMod n) * (b : ZMod n) ^ i) :=
      (ZMod.isUnit_iff_coprime _ _ |>.2 hc).mul
        ((ZMod.isUnit_iff_coprime _ _ |>.2 hbc).pow i)
    have hd := huv (j - i) ((ZMod.natCast_eq_zero_iff _ n).1 (hu.mul_left_cancel (hz.trans (mul_zero _).symm)))
    have := Nat.le_of_dvd (by omega : 0 < j - i) hd
    omega
  have hinj : Set.InjOn x (↑(Icc 1 n) : Set ℕ) := by
    intro i hi j hj he
    simp only [mem_coe, mem_Icc] at hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (hdistinct h hi.1 hj.2 he)
    · exact h
    · exact False.elim (hdistinct h hj.1 hi.2 he.symm)
  have himg : (Icc 1 n).image x = range n := by
    apply eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨i, _, rfl⟩ := mem_image.mp hr
      exact mem_range.mpr (hlt i)
    · rw [card_image_of_injOn hinj, Nat.card_Icc, card_range]
      omega
  intro r hr
  have hm : r ∈ (Icc 1 n).image x := by rw [himg]; exact mem_range.mpr hr
  exact mem_image.mp hm


private theorem rad_dvd_iff {m t : ℕ} (hm : m ≠ 0) :
    (∏ p ∈ m.primeFactors, p) ∣ t ↔ ∀ p : ℕ, p.Prime → p ∣ m → p ∣ t := by
  constructor
  · intro h p hp hpm
    exact (dvd_prod_of_mem (fun p => p) (hp.mem_primeFactors hpm hm)).trans h
  · intro h
    by_cases ht : t = 0
    · simp [ht]
    rw [Nat.prod_primeFactors_dvd_iff ht]
    intro p hp
    obtain ⟨hpp, hpm, _⟩ := Nat.mem_primeFactors.mp hp
    exact hpp.mem_primeFactors (h p hpp hpm) ht

-- The multiplier conditions combine into one divisor of n.
private theorem divisor_spec {n g m : ℕ} (hn : 0 < n) (hg : g = n.gcd 2)
    (hm : m = n / g) :
    let D := g * ∏ p ∈ m.primeFactors, p
    D ∣ n ∧ (1 < n → 1 < D) ∧
      ∀ t : ℕ, D ∣ t ↔
        (∀ p : ℕ, p.Prime → p ∣ n → p ∣ t) ∧ (4 ∣ n → 4 ∣ t) := by
  have hgn : g ∣ n := hg.symm ▸ Nat.gcd_dvd_left n 2
  have hg2 : g ∣ 2 := hg.symm ▸ Nat.gcd_dvd_right n 2
  have he : g * m = n := by rw [hm, Nat.mul_div_cancel' hgn]
  have hm0 : m ≠ 0 := by
    intro hz
    simp [hz] at he
    omega
  have hD : g * (∏ p ∈ m.primeFactors, p) ∣ n :=
    he ▸ mul_dvd_mul_left g (Nat.prod_primeFactors_dvd m)
  dsimp
  refine ⟨hD, ?_, ?_⟩
  · intro hn1
    rcases (Nat.dvd_prime Nat.prime_two).1 hg2 with hg1 | hg2
    · have hmn : m = n := by simpa [hg1] using he
      obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
      have hpd : p ∣ g * (∏ q ∈ m.primeFactors, q) := by
        simpa [hg1] using
          (dvd_prod_of_mem (fun q => q) (hp.mem_primeFactors (hmn.symm ▸ hpn) hm0))
      exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hD hn) hpd)
    · have hr : 0 < ∏ p ∈ m.primeFactors, p :=
        Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd m) (Nat.pos_of_ne_zero hm0)
      simp only [hg2]
      omega
  · intro t
    rcases (Nat.dvd_prime Nat.prime_two).1 hg2 with hg1 | hg2
    · have hn2 : ¬2 ∣ n := by
        intro hd
        have := Nat.dvd_gcd hd (dvd_refl 2)
        rw [← hg, hg1] at this
        omega
      have hmn : m = n := by simpa [hg1] using he
      rw [hg1, one_mul, rad_dvd_iff hm0, hmn]
      exact ⟨fun h => ⟨h, fun hd => (hn2 ((by decide : 2 ∣ 4).trans hd)).elim⟩, And.left⟩
    · have hnm : n = 2 * m := by simpa [hg2] using he.symm
      have h4m : 4 ∣ n ↔ 2 ∣ m := by
        rw [hnm, show 4 = 2 * 2 by decide, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
      rw [hg2]
      constructor
      · rintro ⟨u, rfl⟩
        let R := ∏ p ∈ m.primeFactors, p
        refine ⟨?_, ?_⟩
        · intro p hp hpn
          rw [hnm, hp.dvd_mul] at hpn
          rcases hpn with hh | hh
          · exact (hh.trans (dvd_mul_right 2 R)).trans (dvd_mul_right _ u)
          · have hpR : p ∣ R := dvd_prod_of_mem (fun p => p) (hp.mem_primeFactors hh hm0)
            exact (hpR.trans (dvd_mul_left R 2)).trans (dvd_mul_right _ u)
        · intro h4n
          have h2R : 2 ∣ R := dvd_prod_of_mem (fun p => p)
            (Nat.prime_two.mem_primeFactors (h4m.mp h4n) hm0)
          exact (mul_dvd_mul_left 2 h2R).trans (dvd_mul_right _ u)
      · rintro ⟨hp, h4⟩
        have ht2 : 2 ∣ t := hp 2 Nat.prime_two (hnm ▸ dvd_mul_right 2 m)
        obtain ⟨u, rfl⟩ := ht2
        apply mul_dvd_mul_left
        apply (rad_dvd_iff hm0).2
        intro p hpp hpm
        have hpt := hp p hpp (hnm ▸ hpm.trans (dvd_mul_left m 2))
        by_cases hp2 : p = 2
        · subst p
          exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).1 (h4 (h4m.mpr hpm))
        · exact (hpp.dvd_mul.mp hpt).resolve_left
            (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).1 h))


private theorem necessary {n b c : ℕ} (hn : 1 < n) (h : Good n b c) :
    1 ≤ b ∧ c.Coprime n ∧ (∀ p : ℕ, p.Prime → p ∣ n → p ∣ b - 1) ∧
      (4 ∣ n → 4 ∣ b - 1) := by
  have hn0 : 0 < n := by omega
  have hb : 1 ≤ b := by
    by_contra hh
    have hb0 : b = 0 := by omega
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    let : Fact p.Prime := ⟨hp⟩
    have hh := (prime_conditions hn0 h hp hpn).2
    simp [hb0] at hh
  refine ⟨hb, coprime_of_local (fun p hp hpn => (prime_conditions hn0 h hp hpn).1), ?_, ?_⟩
  · intro p hp hpn
    apply (ZMod.natCast_eq_zero_iff (b - 1) p).1
    rw [Nat.cast_sub hb, Nat.cast_one, (prime_conditions hn0 h hp hpn).2, sub_self]
  · intro hd
    apply (ZMod.natCast_eq_zero_iff (b - 1) 4).1
    rw [Nat.cast_sub hb, Nat.cast_one, four_condition hn0 h hd, sub_self]

private theorem lcg_inj {n b b' c c' : ℕ}
    (hb : b < n) (hb' : b' < n) (hc : c < n) (hc' : c' < n)
    (hcop : c.Coprime n) (h : lcg n b c = lcg n b' c') : b = b' ∧ c = c' := by
  have e1 := congrFun h 1
  simp [lcg, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'] at e1
  subst c'
  refine ⟨?_, rfl⟩
  have he := congrArg (fun t : ℕ => (t : ZMod n)) (congrFun h 2)
  simp only [lcg_cast n (dvd_refl n), show geom b 2 = b + 1 by simp [geom],
    show geom b' 2 = b' + 1 by simp [geom], Nat.cast_add, Nat.cast_one] at he
  have hu := (ZMod.isUnit_iff_coprime c n).2 hcop
  have he' : (b : ZMod n) = (b' : ZMod n) :=
    add_right_cancel (hu.mul_left_cancel he)
  simpa only [ZMod.val_natCast_of_lt hb, ZMod.val_natCast_of_lt hb'] using congrArg ZMod.val he'

private theorem count {n : ℕ} (hn : 1 < n) : a n = n.totient * a003557 (n / n.gcd 2) := by
  classical
  let g := n.gcd 2
  let m := n / g
  let D := g * ∏ p ∈ m.primeFactors, p
  obtain ⟨hDn, hD', hs⟩ := divisor_spec (g := g) (m := m) (by omega : 0 < n) rfl rfl
  change D ∣ n at hDn
  have hD : 1 < D := hD' hn
  let q := n / D
  have he : D * q = n := Nat.mul_div_cancel' hDn
  let C := {c : ℕ // c < n ∧ n.Coprime c}
  let F : Fin q × C → (ℕ → ℕ) := fun s => lcg n (1 + D * s.1.val) s.2.val
  have hbnd (k : ℕ) : 1 + D * k < n ↔ k < q := by
    constructor
    · intro hk
      by_contra h
      have hle := Nat.mul_le_mul_left D (show q ≤ k by omega)
      omega
    · intro hk
      have hle := Nat.mul_le_mul_left D (show k + 1 ≤ q by omega)
      rw [Nat.mul_succ] at hle
      omega
  have hf : Function.Injective F := by
    intro ⟨k, c⟩ ⟨k', c'⟩ h
    obtain ⟨he₁, he₂⟩ := lcg_inj
      ((hbnd k).2 k.isLt) ((hbnd k').2 k'.isLt)
      c.property.1 c'.property.1 c.property.2.symm h
    change 1 + D * k.val = 1 + D * k'.val at he₁
    apply Prod.ext
    · apply Fin.ext
      exact Nat.eq_of_mul_eq_mul_left (by omega : D > 0) (Nat.add_left_cancel he₁)
    · exact Subtype.ext he₂
  have hrange : a n = (Set.range F).ncard := by
    unfold a
    congr 1
    ext f
    constructor
    · rintro ⟨b, hb, c, hc, rfl, hgood⟩
      obtain ⟨hbpos, hcop, hp, h4⟩ := necessary hn hgood
      obtain ⟨k, hk⟩ := (hs (b - 1)).2 ⟨hp, h4⟩
      change b - 1 = D * k at hk
      have hk' : b = 1 + D * k := by omega
      exact ⟨(⟨k, (hbnd k).1 (hk' ▸ hb)⟩, ⟨c, hc, hcop.symm⟩), by simp [F, ← hk']⟩
    · rintro ⟨⟨k, c⟩, rfl⟩
      have hd : D ∣ (1 + D * k.val) - 1 := by
        rw [Nat.add_comm, Nat.add_sub_cancel]
        exact dvd_mul_right _ _
      obtain ⟨hp, h4⟩ := (hs _).1 hd
      refine ⟨_, (hbnd k).2 k.isLt, _, c.property.1, rfl, ?_⟩
      exact sufficient (by omega) (by omega) c.property.2.symm hp h4
  have hq : q = a003557 m := by
    dsimp [q, D, a003557, m]
    rw [Nat.div_div_eq_div_mul]
  rw [hrange, Set.ncard_range_of_injective hf, Nat.card_prod, Nat.card_fin]
  change q * Nat.card C = _
  have hC : Nat.card C = n.totient := (Nat.totient_eq_card_lt_and_coprime n).symm
  rw [hC, hq, mul_comm]

end OMA.A308828Proof

open OMA.A308828Proof OMA.S_oeis_a308828 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a308828.main := by
  intro n hn
  rcases eq_or_lt_of_le hn with he | h
  · subst n
    have ha : a 1 = 1 := by
      unfold a
      have h : {f : ℕ → ℕ | ∃ b < 1, ∃ c < 1, f = lcg 1 b c ∧
           ∀ r < 1, ∃ i ∈ Icc 1 1, f i = r} = {lcg 1 0 0} := by
        ext f
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨b, hb, c, hc, rfl, _⟩
          have : b = 0 := by omega
          have : c = 0 := by omega
          simp_all
        · rintro rfl
          refine ⟨0, by decide, 0, by decide, rfl, ?_⟩
          intro r hr
          have : r = 0 := by omega
          subst r
          exact ⟨1, by simp, rfl⟩
      rw [h, Set.ncard_singleton]
    simpa [a003557] using ha
  · exact count h

