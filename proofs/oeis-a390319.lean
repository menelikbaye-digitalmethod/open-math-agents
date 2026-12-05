import OMAStatements.S_oeis_a390319

/-!
Fraction-collision classification for OEIS A390319.
After Lien-Hung Su, *Fraction Collisions, Divisibility, and Prime-Power Formulas
for Integer Triple Counts*, Theorem 3.1 and Corollary 3.2.
https://doi.org/10.5281/zenodo.23283015
-/

namespace FractionCollisions

open Finset
open OMA.S_oeis_a390319

/-- The values of the rational fractions that occur at least twice. -/
def repeats (k : ℕ) : Finset ℚ :=
  (((Icc 1 k).image (fr k)).filter
    (fun v => 1 < ((Icc 1 k).filter (fun m => fr k m = v)).card))

theorem mem_repeats_iff {k : ℕ} {v : ℚ} :
    v ∈ repeats k ↔ ∃ m n : ℕ,
      m ∈ Icc 1 k ∧ n ∈ Icc 1 k ∧ m ≠ n ∧ fr k m = v ∧ fr k n = v := by
  rw [repeats, mem_filter, one_lt_card_iff]
  constructor
  · rintro ⟨_, m, n, hm, hn, hne⟩
    exact ⟨m, n, (mem_filter.mp hm).1, (mem_filter.mp hn).1, hne,
      (mem_filter.mp hm).2, (mem_filter.mp hn).2⟩
  · rintro ⟨m, n, hm, hn, hne, em, en⟩
    exact ⟨mem_image.mpr ⟨m, hm, em⟩, m, n, mem_filter.mpr ⟨hm, em⟩,
      mem_filter.mpr ⟨hn, en⟩, hne⟩

private theorem cancel_fr_factor (u s d : ℕ) (hd : 0 < d) :
    (((u * d) % (s * d) : ℕ) : ℚ) / ((s * d : ℕ) : ℚ) =
      ((u % s : ℕ) : ℚ) / (s : ℚ) := by
  rw [Nat.mul_mod_mul_right]
  push_cast
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hd.ne')

theorem repeats_mono_dvd {a b : ℕ} (h : a ∣ b) (hb : 0 < b) :
    repeats a ⊆ repeats b := by
  obtain ⟨c, rfl⟩ := h
  have ha : 0 < a := Nat.pos_of_ne_zero (fun ha => by simp [ha] at hb)
  have hc : 0 < c := Nat.pos_of_ne_zero (fun hc => by simp [hc] at hb)
  intro v hv
  obtain ⟨m, n, hm, hn, hne, em, en⟩ := mem_repeats_iff.mp hv
  obtain ⟨hm₁, hm₂⟩ := mem_Icc.mp hm
  obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
  refine mem_repeats_iff.mpr ⟨m*c, n*c, mem_Icc.mpr ⟨Nat.mul_pos hm₁ hc,
    Nat.mul_le_mul_right c hm₂⟩, mem_Icc.mpr ⟨Nat.mul_pos hn₁ hc,
    Nat.mul_le_mul_right c hn₂⟩, fun he => hne (Nat.mul_right_cancel hc he), ?_, ?_⟩
  · rw [fr, ← mul_assoc, cancel_fr_factor _ _ _ hc]
    exact em
  · rw [fr, ← mul_assoc, cancel_fr_factor _ _ _ hc]
    exact en

theorem coincident_mono_dvd {a b : ℕ} (h : a ∣ b) (hb : 0 < b) :
    coincident a ≤ coincident b := card_le_card (repeats_mono_dvd h hb)

theorem pair_witness {k s u v : ℕ} (hk : 0 < k) (hs : 0 < s) (huv : u ≠ v)
    (hu : u ∣ 2*k) (hv : v ∣ 2*k) (hus : 2*s ≤ u) (hvs : 2*s ≤ v)
    (hmod : u ≡ v [MOD s]) : ((u % s : ℕ) : ℚ) / (s : ℚ) ∈ repeats k := by
  obtain ⟨d, hd⟩ := hu
  obtain ⟨e, he⟩ := hv
  have hdpos : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hd; omega)
  have hepos : 0 < e := Nat.pos_of_ne_zero (fun h => by simp [h] at he; omega)
  have hde : d ≠ e := by
    rintro rfl
    exact huv (Nat.mul_right_cancel hdpos (hd.symm.trans he))
  have hsd : s*d ≤ k := by
    have h := Nat.mul_le_mul_right d hus
    rw [mul_assoc, ← hd] at h
    omega
  have hse : s*e ≤ k := by
    have h := Nat.mul_le_mul_right e hvs
    rw [mul_assoc, ← he] at h
    omega
  refine mem_repeats_iff.mpr ⟨s*d, s*e, mem_Icc.mpr ⟨Nat.mul_pos hs hdpos, hsd⟩,
    mem_Icc.mpr ⟨Nat.mul_pos hs hepos, hse⟩,
    fun h => hde (Nat.mul_left_cancel hs h), ?_, ?_⟩
  · rw [fr, hd, cancel_fr_factor _ _ _ hdpos]
  · rw [fr, he, cancel_fr_factor _ _ _ hepos, hmod]

theorem zero_mem_repeats {k : ℕ} (hk : 2 ≤ k) : (0 : ℚ) ∈ repeats k := by
  refine mem_repeats_iff.mpr ⟨1, 2, mem_Icc.mpr ⟨le_rfl, by omega⟩,
    mem_Icc.mpr ⟨by decide, hk⟩, by decide, by simp [fr, Nat.mod_one], ?_⟩
  simp [fr, Nat.mul_comm 2 k]

/-- Recover the reduced denominator and divisor attached to one occurrence. -/
theorem divisor_of_occurrence {k m : ℕ} {z : ℚ}
    (hm : m ∈ Icc 1 k) (hz : fr k m = z) :
    ∃ u d : ℕ, u*d = 2*k ∧ z.den*d = m ∧ 0 < d ∧ 2*z.den ≤ u ∧
      u % z.den = z.num.natAbs := by
  obtain ⟨hmp, hmk⟩ := mem_Icc.mp hm
  have mz : (m : ℤ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hre : z = Rat.divInt (((2*k)%m : ℕ) : ℤ) (m : ℤ) := by
    rw [← hz, fr, Rat.divInt_eq_div]
    push_cast
    rfl
  obtain ⟨c, hcnum, hcden⟩ := Rat.num_den_mk mz hre
  have hcpos : 0 < c := by
    by_contra! hc
    have hnonpos := mul_nonpos_of_nonpos_of_nonneg hc (by positivity : (0 : ℤ) ≤ z.den)
    omega
  have hz0 : 0 ≤ z := by rw [← hz, fr]; positivity
  have hn0 : 0 ≤ z.num := Rat.num_nonneg.mpr hz0
  have habs : (z.num.natAbs : ℤ) = z.num := Int.natAbs_of_nonneg hn0
  let d := c.toNat
  have hdc : (d : ℤ) = c := Int.toNat_of_nonneg hcpos.le
  have hdpos : 0 < d := by omega
  have hdmZ : (m : ℤ) = (d : ℤ) * (z.den : ℤ) := by rw [hdc]; exact hcden
  have hdrZ : ((2*k)%m : ℕ) = (d : ℤ) * (z.num.natAbs : ℤ) := by rw [hdc, habs]; exact hcnum
  have hdm : m = d * z.den := by exact_mod_cast hdmZ
  have hdr : (2*k)%m = d*z.num.natAbs := by exact_mod_cast hdrZ
  have hr : z.num.natAbs < z.den := by
    have hmod := Nat.mod_lt (2*k) hmp
    rw [hdr, hdm] at hmod
    by_contra! hn
    exact (not_le_of_gt hmod) (Nat.mul_le_mul_left d hn)
  let u := z.den * ((2*k)/m) + z.num.natAbs
  have hprod : u*d = 2*k := by
    calc
      u*d = ((2*k)/m)*(d*z.den) + d*z.num.natAbs := by dsimp [u]; ring
      _ = 2*k := by rw [← hdm, ← hdr, mul_comm ((2*k)/m) m, Nat.div_add_mod]
  have hq : 2 ≤ (2*k)/m := (Nat.le_div_iff_mul_le hmp).2 (Nat.mul_le_mul_left 2 hmk)
  refine ⟨u, d, hprod, by rw [mul_comm, ← hdm], hdpos, ?_, ?_⟩
  · dsimp [u]
    have hh := Nat.mul_le_mul_left z.den hq
    rw [mul_comm z.den 2] at hh
    exact hh.trans (Nat.le_add_right _ _)
  · simp [u, Nat.mod_eq_of_lt hr]

theorem divisor_pair_of_repeat {k : ℕ} {z : ℚ} (hz : z ∈ repeats k) :
    ∃ u v : ℕ, u < v ∧ u ∣ 2*k ∧ v ∣ 2*k ∧ 2*z.den ≤ u ∧
      u % z.den = z.num.natAbs ∧ v % z.den = z.num.natAbs := by
  obtain ⟨m, n, hm, hn, hmn, hz₁, hz₂⟩ := mem_repeats_iff.mp hz
  obtain ⟨u, d, hdu, hdm, hdp, hbu, hru⟩ := divisor_of_occurrence hm hz₁
  obtain ⟨v, e, hev, hen, hep, hbv, hrv⟩ := divisor_of_occurrence hn hz₂
  have huv : u ≠ v := by
    rintro rfl
    have hp : 0 < u := by have := z.den_pos; omega
    have hde := Nat.mul_left_cancel hp (hdu.trans hev.symm)
    exact hmn (hdm.symm.trans (by rw [hde, hen]))
  rcases lt_or_gt_of_ne huv with hlt | hlt
  · exact ⟨u, v, hlt, ⟨d,hdu.symm⟩, ⟨e,hev.symm⟩, hbu, hru, hrv⟩
  · exact ⟨v, u, hlt, ⟨e,hev.symm⟩, ⟨d,hdu.symm⟩, hbv, hrv, hru⟩

end FractionCollisions

namespace FractionCollisions

open Finset
open OMA.S_oeis_a390319

private def indices (k : ℕ) := List.Ico 1 (k+1)

private def values (k : ℕ) := (indices k).map (fr k)

def listCount (k : ℕ) := ((values k).dedup).countP (fun q => 1 < (values k).count q)

theorem count_eq_list (k : ℕ) : coincident k = listCount k := by
  have hindices : (indices k).toFinset = Icc 1 k := by
    ext m
    simp [indices]
  have hvals : (values k).dedup.toFinset = (Icc 1 k).image (fr k) := by
    ext z
    simp [values, ← hindices]
  have hocc (z : ℚ) :
      1 < ((Icc 1 k).filter (fun m => fr k m = z)).card ↔
      1 < (values k).count z := by
    rw [← hindices]
    have hnodup : (indices k).Nodup := List.Ico.nodup _ _
    rw [hnodup.card_eq_countP]
    simp [values, List.count, List.countP_map, Function.comp_def, Bool.beq_eq_decide_eq]
  unfold coincident listCount
  rw [← hvals, ← List.Nodup.card_eq_countP (List.nodup_dedup (values k))]
  congr 1
  ext z
  simp only [mem_filter, hocc]

end FractionCollisions

namespace FractionCollisions

open Finset
open OMA.S_oeis_a390319

def val (u s : ℕ) : ℚ := ((u % s : ℕ) : ℚ) / (s : ℚ)

theorem coprime_mod_right {u s : ℕ} (h : u.Coprime s) : (u % s).Coprime s := by
  unfold Nat.Coprime at *
  rw [← Nat.gcd_rec]
  rwa [Nat.gcd_comm]

theorem coprime_of_mod_right {u s : ℕ} (h : (u % s).Coprime s) : u.Coprime s := by
  unfold Nat.Coprime at *
  rw [Nat.gcd_comm, Nat.gcd_rec]
  exact h

theorem val_den {u s : ℕ} (hs : 0 < s) (hcop : u.Coprime s) :
    (val u s).den = s := by
  have hh := Rat.den_div_eq_of_coprime (a := (u % s : ℕ)) (b := (s : ℤ))
    (by exact_mod_cast hs) (by simpa only [Int.natAbs_natCast] using coprime_mod_right hcop)
  have hh' : ((val u s).den : ℤ) = (s : ℤ) := by simpa only [val, Int.cast_natCast] using hh
  exact Int.ofNat.inj hh'

theorem val_ne_zero {u s : ℕ} (hs : 1 < s) (hcop : u.Coprime s) :
    val u s ≠ 0 := by
  intro he
  have hh := val_den (by omega) hcop
  rw [he, Rat.den_zero] at hh
  omega

theorem le_card_of_vals {k : ℕ} (hk : 2 ≤ k)
    (f : Fin 5 → ℚ) (hmem : ∀ i, f i ∈ repeats k) (hzero : ∀ i, f i ≠ 0)
    (huniq : Function.Injective f) : 6 ≤ coincident k := by
  have hf : ∀ x ∈ (univ : Finset (Fin 5)), f x ∈ (repeats k).erase 0 :=
    fun x _ => mem_erase.mpr ⟨hzero x, hmem x⟩
  have h := card_le_card_of_injOn f hf huniq.injOn
  rw [card_erase_of_mem (zero_mem_repeats hk)] at h
  rw [card_univ, Fintype.card_fin] at h
  change 6 ≤ (repeats k).card
  omega

private def tab : ℕ → Fin 5 → ℕ × ℕ × ℕ
  | 5 => ![(1,5,2),(1,10,3),(2,5,3),(1,5,4),(1,10,9)]
  | 6 => ![(1,3,2),(1,4,3),(1,6,5),(2,12,5),(1,12,11)]
  | 7 => ![(1,7,2),(1,7,3),(2,14,3),(1,7,6),(2,7,5)]
  | 8 => ![(1,4,3),(2,8,3),(1,16,5),(1,8,7),(2,16,7)]
  | 9 => ![(1,3,2),(1,6,5),(3,18,5),(1,9,4),(1,9,8)]
  | _ => fun _ => (0,0,0)

private abbrev d (a : ℕ) (i : Fin 5) := (tab a i).1
private abbrev D (a : ℕ) (i : Fin 5) := (tab a i).2.1
private abbrev s (a : ℕ) (i : Fin 5) := (tab a i).2.2

set_option maxRecDepth 4096 in
private theorem table_check :
    ∀ a : Fin 10, 5 ≤ a.val →
      (∀ i : Fin 5, 0 < d a i ∧ d a i < D a i ∧ d a i ∣ (2*a.val) ∧
        D a i ∣ (2*a.val) ∧ 1 < s a i ∧ 2*s a i ≤ 22 ∧
        (d a i).Coprime (s a i) ∧ d a i % s a i = D a i % s a i) ∧
      ∀ i j : Fin 5, i ≠ j →
        s a i ≠ s a j ∨ d a i % s a i ≠ d a j % s a j := by
  decide +kernel

theorem scaled_five_or_more (p a : ℕ) (hp : p.Prime) (hp23 : 23 ≤ p)
    (ha : 5 ≤ a) (ha' : a ≤ 9) : 6 ≤ coincident (a*p) := by
  let A : Fin 10 := ⟨a, by omega⟩
  obtain ⟨htable, huniq⟩ := table_check A ha
  dsimp only [A] at htable huniq
  have hk : 2 ≤ a*p := by nlinarith
  have hpc (i : Fin 5) : p.Coprime (s a i) := by
    obtain ⟨_, _, _, _, hs, hsl, _, _⟩ := htable i
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hcop (i : Fin 5) : (p*d a i).Coprime (s a i) :=
    (hpc i).mul_left (htable i).2.2.2.2.2.2.1
  refine le_card_of_vals hk (fun i => val (p*d a i) (s a i)) ?_ ?_ ?_
  · intro i
    obtain ⟨hdpos, hdD, hdiv, hdiv', hs, hsl, _, hmod⟩ := htable i
    have hdPow : p ≤ p*d a i := by
      simpa using Nat.mul_le_mul_left p (show 1 ≤ d a i by omega)
    have hlt : p*d a i < p*D a i := Nat.mul_lt_mul_of_pos_left hdD hp.pos
    have hDvd : p*d a i ∣ 2*(a*p) := by
      convert Nat.mul_dvd_mul_left p hdiv using 1 <;> ring
    have hDvd' : p*D a i ∣ 2*(a*p) := by
      convert Nat.mul_dvd_mul_left p hdiv' using 1 <;> ring
    have hma : p*d a i ≡ p*D a i [MOD s a i] :=
      Nat.ModEq.mul_left p (show d a i ≡ D a i [MOD s a i] from hmod)
    exact pair_witness (by omega : 0 < a*p) (by omega : 0 < s a i) hlt.ne hDvd hDvd'
      (by omega) (by omega) hma
  · intro i
    exact val_ne_zero (htable i).2.2.2.2.1 (hcop i)
  · intro i j he
    by_contra! hn
    have hsi := (htable i).2.2.2.2.1
    have hsj := (htable j).2.2.2.2.1
    have hseq : s a i = s a j := by
      have hd := congrArg Rat.den he
      rw [val_den (by omega) (hcop i), val_den (by omega) (hcop j)] at hd
      exact hd
    have herr := (huniq i j hn).resolve_left (fun h => h hseq)
    have hmod : p*d a i ≡ p*d a j [MOD s a i] := by
      change val (p*d a i) (s a i) = val (p*d a j) (s a j) at he
      unfold val at he
      rw [← hseq] at he
      have hh := (div_left_inj' (show (s a i : ℚ) ≠ 0 by positivity)).mp he
      exact_mod_cast hh
    have hdiv := Nat.ModEq.cancel_left_of_coprime (hpc i).symm hmod
    unfold Nat.ModEq at hdiv
    rw [← hseq] at herr
    exact herr hdiv

end FractionCollisions

namespace FractionCollisions

open Finset
open OMA.S_oeis_a390319

private def permitted (a p : ℕ) : Finset ℚ :=
  match a with
  | 1 => {0}
  | 2 => {0,val p 3}
  | 3 => {0,1/2,val p 5}
  | 4 => {0,1/3,2/3,val p 7}
  | _ => ∅

private theorem split_divisor (p a u : ℕ) (hp : p.Prime) (hu : u ∣ 2*(a*p)) :
    u ∣ 2*a ∨ ∃ d, d ∣ 2*a ∧ u = p*d := by
  have hh : u ∣ p*(2*a) := by convert hu using 1 <;> ring
  by_cases h : p ∣ u
  · right
    obtain ⟨d, hd⟩ := h
    exact ⟨d, Nat.dvd_of_mul_dvd_mul_left hp.pos (hd ▸ hh), hd⟩
  · exact Or.inl (((hp.coprime_iff_not_dvd.mpr h).symm.dvd_mul_left).mp hh)

set_option maxRecDepth 4096 in
private theorem small_options :
    ∀ t : Fin 5 × Fin 9 × Fin 5, 0 < t.1.val → t.2.1.val ∣ 2*t.1.val →
      1 < t.2.2.val → 2*t.2.2.val ≤ t.2.1.val → t.2.1.val.Coprime t.2.2.val →
        t.1.val = 4 ∧ t.2.1.val = 8 ∧ t.2.2.val = 3 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
private theorem large_options :
    ∀ a : Fin 5, 0 < a.val → ∀ d D : Fin 9, 0 < d.val → d.val < D.val →
      d.val ∣ 2*a.val → D.val ∣ 2*a.val → ∀ s : Fin 9, 1 < s.val →
      d.val.Coprime s.val → s.val ∣ D.val - d.val →
        (a.val = 2 ∧ d.val = 1 ∧ s.val = 3) ∨
        (a.val = 3 ∧ d.val = 1 ∧ (s.val = 2 ∨ s.val = 5)) ∨
        (a.val = 4 ∧ (s.val = 3 ∨ (d.val = 1 ∧ s.val = 7))) := by
  decide +kernel

private theorem ratio_eq_num_den (z : ℚ) (h : 0 ≤ z) :
    ((z.num.natAbs : ℕ) : ℚ) / (z.den : ℚ) = z := by
  have hcast : (z.num.natAbs : ℤ) = z.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h)
  calc
    ((z.num.natAbs : ℕ) : ℚ) / (z.den : ℚ) =
        Rat.divInt (z.num.natAbs : ℤ) (z.den : ℤ) := by simp [Rat.divInt_eq_div]
    _ = z := by rw [hcast, Rat.num_divInt_den]

theorem upper_scaled (p a : ℕ) (hp : p.Prime) (hp23 : 23 ≤ p)
    (hapos : 0 < a) (ha : a ≤ 4) : coincident (a*p) ≤ 4 := by
  classical
  have hpermcard : (permitted a p).card ≤ 4 := by
    interval_cases a
    · exact (card_singleton (0 : ℚ)).le.trans (by decide)
    · exact (card_insert_le 0 {val p 3}).trans (by simp)
    · exact (card_insert_le 0 {1/2,val p 5}).trans
        (Nat.add_le_add_right ((card_insert_le (1/2) {val p 5}).trans (by simp)) _)
    · exact (card_insert_le 0 {1/3,2/3,val p 7}).trans
        (Nat.add_le_add_right ((card_insert_le (1/3) {2/3,val p 7}).trans
          (Nat.add_le_add_right ((card_insert_le (2/3) {val p 7}).trans (by simp)) _)) _)
  refine (card_le_card (show repeats (a*p) ⊆ permitted a p from ?_)).trans hpermcard
  intro z hz
  by_cases hz0 : z = 0
  · subst z
    interval_cases a <;> simp [permitted]
  have hzne : z ≠ 0 := hz0
  have hnonneg : 0 ≤ z := by
    obtain ⟨m, _, _, _, _, he, _⟩ := mem_repeats_iff.mp hz
    rw [← he, fr]
    positivity
  have hnum : z.num.natAbs ≠ 0 := by
    intro hh
    have hb := ratio_eq_num_den z hnonneg
    rw [hh] at hb
    exact hzne (by simpa using hb.symm)
  obtain ⟨u,v,huv,hu,hv,hbound,hure,hvre⟩ := divisor_pair_of_repeat hz
  have hsd : 1 < z.den := by
    by_contra! hs
    have hs' : z.den = 1 := by have := z.den_pos; omega
    exact hnum (by simpa [hs', Nat.mod_one] using hure.symm)
  have hcop : u.Coprime z.den :=
    coprime_of_mod_right (by rw [hure]; exact z.reduced)
  have hzval : val u z.den = z := by
    rw [val, hure, ratio_eq_num_den z hnonneg]
  have hsmall {d : ℕ} (hd : d ∣ 2*a) : d ≤ 8 :=
    (Nat.le_of_dvd (by omega) hd).trans (by omega)
  rcases split_divisor p a u hp hu with hdu | ⟨d,hd,heu⟩
  · have hu8 := hsmall hdu
    have hs5 : z.den < 5 := by omega
    have hop := small_options (⟨a,by omega⟩, ⟨u,by omega⟩, ⟨z.den,hs5⟩) hapos hdu hsd hbound hcop
    change a = 4 ∧ u = 8 ∧ z.den = 3 at hop
    obtain ⟨ha4, hu8', hs3⟩ := hop
    have hv : z = (2/3 : ℚ) := by
      rw [← hzval, hu8', hs3]
      norm_num [val]
    subst z
    simp [permitted, ha4]
  · have hd8 := hsmall hd
    have hdpos : 0 < d := by
      have hdp := Nat.pos_of_dvd_of_pos hd (by omega : 0 < 2*a)
      exact hdp
    have hup : p ≤ u := by
      rw [heu]
      simpa using Nat.mul_le_mul_left p (show 1 ≤ d by omega)
    rcases split_divisor p a v hp hv with hdv | ⟨D,hD,hev⟩
    · have := hsmall hdv
      omega
    have hD8 := hsmall hD
    have hlt : d < D := by
      rw [heu, hev] at huv
      exact lt_of_not_ge (fun h => (not_le_of_gt huv) (Nat.mul_le_mul_left p h))
    have hmod : p*d ≡ p*D [MOD z.den] := by
      change (p*d) % z.den = (p*D) % z.den
      rw [← heu, ← hev, hure, hvre]
    have hcp : p.Coprime z.den := by
      rw [heu] at hcop
      exact hcop.coprime_mul_right
    have hcd : d.Coprime z.den := by
      rw [heu] at hcop
      exact hcop.coprime_mul_left
    have hsdiv := (Nat.modEq_iff_dvd' hlt.le).mp
      (Nat.ModEq.cancel_left_of_coprime hcp.symm hmod)
    have hs9 : z.den < 9 := (Nat.le_of_dvd (by omega) hsdiv).trans_lt (by omega)
    have hop := large_options
      ⟨a,by omega⟩ hapos ⟨d,by omega⟩ ⟨D,by omega⟩ hdpos hlt hd hD
      ⟨z.den,hs9⟩ hsd hcd hsdiv
    change (a = 2 ∧ d = 1 ∧ z.den = 3) ∨
      (a = 3 ∧ d = 1 ∧ (z.den = 2 ∨ z.den = 5)) ∨
      (a = 4 ∧ (z.den = 3 ∨ (d = 1 ∧ z.den = 7))) at hop
    obtain h2 | h3 | h4 := hop
    · obtain ⟨ha2,hd1,hs3⟩ := h2
      rw [← hzval, heu, hd1, hs3, mul_one]
      simp [permitted, ha2]
    · obtain ⟨ha3,hd1,hs⟩ := h3
      rw [← hzval, heu, hd1, mul_one]
      rcases hs with hs2 | hs5
      · have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
        rw [hs2]
        simp [permitted, ha3, val, hpodd]
      · rw [hs5]
        simp [permitted, ha3]
    · obtain ⟨ha4,hs | ⟨hd1,hs⟩⟩ := h4
      · have hu3 : u%3 = 1 ∨ u%3 = 2 := by
          have hpos : u%3 ≠ 0 := by rw [← hs, hure]; exact hnum
          omega
        rw [← hzval, hs]
        rcases hu3 with hu3 | hu3 <;> simp [permitted, ha4, val, hu3]
      · rw [← hzval, heu, hd1, hs, mul_one]
        simp [permitted, ha4]

end FractionCollisions

namespace FractionCollisions

open Finset
open OMA.S_oeis_a390319

private def pair_u (p : ℕ) : Fin 5 → ℕ := ![p,p,2*p,p,2*p]
private def pair_v (p q : ℕ) : Fin 5 → ℕ :=
  ![p*q, if q%3=1 then p*q else 2*(p*q),
    if q%3=1 then 2*(p*q) else p*q, p*q, p*q]
private def pair_s (q : ℕ) : Fin 5 → ℕ := ![2,3,3,(q-1)/2,q-2]

theorem prime_product_lower (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hq11 : 11 ≤ q) (hqp : q ≤ p) : 6 ≤ coincident (p*q) := by
  have hp11 : 11 ≤ p := hq11.trans hqp
  have hp2 : p%2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hq2 : q%2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have hqC3 : q.Coprime 3 :=
    hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hq03 : q % 3 ≠ 0 := by
    intro he
    have hd := Nat.dvd_of_mod_eq_zero he
    have hh := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
    omega
  have hq3 : q%3=1 ∨ q%3=2 := by omega
  have hhk : 2 ≤ p*q := by nlinarith
  have hpC (s : ℕ) (hs : 0 < s) (hsp : s < p) : p.Coprime s :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hs hsp)
  have h2qs : (2 : ℕ).Coprime (q-2) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hs : ∀ i, 1 < pair_s q i := by
    intro i
    fin_cases i <;> simp [pair_s] <;> omega
  have hC : ∀ i, (pair_u p i).Coprime (pair_s q i) := by
    intro i
    fin_cases i <;> simp [pair_u, pair_s]
    · exact Nat.odd_iff.mpr hp2
    · exact hpC 3 (by omega) (by omega)
    · exact (by decide : (2:ℕ).Coprime 3).mul_left (hpC 3 (by omega) (by omega))
    · exact hpC ((q-1)/2) (by omega) (by omega)
    · exact h2qs.mul_left (hpC (q-2) (by omega) (by omega))
  have hlarge : 2*p < p*q := by
    simpa only [mul_comm p 2] using Nat.mul_lt_mul_of_pos_left (by omega : 2 < q) hp.pos
  have hlt : ∀ i, pair_u p i < pair_v p q i := by
    intro i
    fin_cases i <;> simp [pair_u, pair_v] <;>
      (try split_ifs) <;> omega
  have hD₁ : p ∣ 2*(p*q) := ⟨2*q, by ring⟩
  have hD₂ : 2*p ∣ 2*(p*q) := ⟨q, by ring⟩
  have hU : ∀ i, pair_u p i ∣ 2*(p*q) := by
    intro i
    fin_cases i <;> simp [pair_u, hD₁, hD₂]
  have hV : ∀ i, pair_v p q i ∣ 2*(p*q) := by
    intro i
    fin_cases i <;> simp [pair_v] <;>
      (try split_ifs) <;> first | exact dvd_rfl | exact dvd_mul_left (p*q) 2
  have hUbound : ∀ i, 2*pair_s q i ≤ pair_u p i := by
    intro i
    fin_cases i <;> simp [pair_u, pair_s] <;> omega
  have hmod : ∀ i, pair_u p i ≡ pair_v p q i [MOD pair_s q i] := by
    intro i
    fin_cases i <;> simp [pair_u, pair_v, pair_s]
    · simpa using (Nat.ModEq.mul_left p (show 1 ≡ q [MOD 2] from by simpa [Nat.ModEq] using hq2.symm))
    · split_ifs with h
      · simpa using (Nat.ModEq.mul_left p (show 1 ≡ q [MOD 3] from by simpa [Nat.ModEq] using h.symm))
      · have hnext : 1 ≡ 2*q [MOD 3] := by change 1 = (2*q)%3; omega
        simpa [mul_comm 2, mul_left_comm, mul_assoc] using Nat.ModEq.mul_left p hnext
    · split_ifs with h
      · have hnext : 2 ≡ 2*q [MOD 3] := by change 2 = (2*q)%3; omega
        simpa [mul_comm 2, mul_left_comm, mul_assoc] using Nat.ModEq.mul_left p hnext
      · have hnext : 2 ≡ q [MOD 3] := by change 2 = q%3; omega
        simpa [mul_comm 2] using Nat.ModEq.mul_left p hnext
    · have hnext : 1 ≡ q [MOD (q-1)/2] := by
        rw [Nat.modEq_iff_dvd' (by omega : 1 ≤ q)]
        exact ⟨2, by omega⟩
      simpa using Nat.ModEq.mul_left p hnext
    · have hnext : 2 ≡ q [MOD q-2] := by
        rw [Nat.modEq_iff_dvd' (by omega : 2 ≤ q)]
      simpa [mul_comm 2] using Nat.ModEq.mul_left p hnext
  let f : Fin 5 → ℚ := fun i => val (pair_u p i) (pair_s q i)
  have hf (i : Fin 5) : f i ∈ repeats (p*q) :=
    pair_witness (by omega) (by have := hs i; omega) (hlt i).ne (hU i) (hV i)
      (hUbound i) ((hUbound i).trans (hlt i).le) (hmod i)
  have hz (i : Fin 5) : f i ≠ 0 := val_ne_zero (hs i) (hC i)
  have hd (i : Fin 5) : (f i).den = pair_s q i := val_den (by have := hs i; omega) (hC i)
  have hneq : f (1 : Fin 5) ≠ f (2 : Fin 5) := by
    intro he
    have h : val p 3 = val (2*p) 3 := by simpa [f, pair_u, pair_s] using he
    unfold val at h
    have hh := (div_left_inj' (by norm_num : (3:ℚ) ≠ 0)).mp h
    have hm : p*1 ≡ p*2 [MOD 3] := by
      simpa [Nat.ModEq, mul_comm p 2] using (show p%3=(2*p)%3 by exact_mod_cast hh)
    have heq : 1 ≡ 2 [MOD 3] :=
      Nat.ModEq.cancel_left_of_coprime (hpC 3 (by omega) (by omega)).symm hm
    exact (by decide : ¬(1 ≡ 2 [MOD 3])) heq
  have hi : Function.Injective f := by
    intro i j h
    have hden := congrArg Rat.den h
    rw [hd i,hd j] at hden
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (hneq h).elim
      | exact (hneq h.symm).elim
      | simp [pair_s] at hden <;> omega
  exact le_card_of_vals hhk f hf hz hi

end FractionCollisions

namespace FractionCollisions

open OMA.S_oeis_a390319 Finset

def smallGood : Finset ℕ :=
  {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,30,32,
   33,34,35,36,38,39,40,42,44,45,48,49,50,51,52,54,55,56,57,60,63,64,65,66,68,70,75,76,
   80,81,85,102}

def barriers : Finset ℕ :=
  {72,77,78,84,88,90,91,95,96,98,99,100,104,105,108,110,112,114,117,119,120,121,125,
   126,128,130,132,133,135,136,140,143,147,150,152,153,160,162,165,169,170,171,175,187,
   189,195,204,209,221,225,243,245,247,255,275,289,323,325,343,361,425}

def primesSmall : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem transitions :
    ∀ s ∈ smallGood, ∀ p ∈ primesSmall, s*p ∈ smallGood ∨ ∃ b ∈ barriers, b ∣ s*p := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem good_list :
    ∀ s ∈ smallGood, listCount s = 5 ↔ s ∈ known := by
  intro s hs
  simp only [smallGood, mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem good_exact (s : ℕ) (hs : s ∈ smallGood) :
    coincident s = 5 ↔ s ∈ known := by
  rw [count_eq_list]
  exact good_list s hs

private def barrierPairs : ℕ → Fin 6 → ℕ × ℕ
  | 72 => ![(1,2),(5,30),(7,56),(10,60),(14,63),(15,40)]
  | 77 => ![(1,2),(3,21),(4,28),(5,55),(6,33),(10,35)]
  | 78 => ![(1,2),(5,30),(8,24),(9,36),(10,60),(15,65)]
  | 84 => ![(1,2),(5,30),(9,36),(10,35),(15,40),(16,48)]
  | 88 => ![(1,2),(3,12),(5,55),(6,24),(7,56),(28,77)]
  | 90 => ![(1,2),(8,24),(14,63),(16,80),(21,70),(35,84)]
  | 91 => ![(1,2),(3,21),(4,28),(6,42),(10,35),(12,84)]
  | 95 => ![(1,2),(3,30),(4,20),(6,15),(8,40),(9,90)]
  | 96 => ![(1,2),(5,30),(7,56),(9,36),(10,60),(15,40)]
  | 98 => ![(1,2),(3,12),(6,42),(8,56),(10,35),(20,70)]
  | 99 => ![(1,2),(4,12),(5,30),(8,72),(14,63),(15,90)]
  | 100 => ![(1,2),(3,12),(6,15),(7,56),(9,90),(16,80)]
  | 104 => ![(1,2),(3,12),(5,80),(6,24),(7,56),(40,65)]
  | 105 => ![(1,2),(4,12),(8,40),(9,63),(18,45),(24,56)]
  | 108 => ![(1,2),(5,30),(7,56),(10,60),(14,63),(15,40)]
  | 110 => ![(1,2),(3,12),(6,15),(8,40),(9,90),(16,80)]
  | 112 => ![(1,2),(3,12),(5,80),(6,24),(10,35),(20,70)]
  | 114 => ![(1,2),(5,30),(8,24),(9,36),(10,60),(20,95)]
  | 117 => ![(1,2),(4,12),(5,30),(8,72),(14,63),(15,65)]
  | 119 => ![(1,2),(3,21),(4,28),(6,42),(10,35),(12,84)]
  | 120 => ![(1,2),(7,56),(9,36),(14,112),(18,45),(21,70)]
  | 121 => ![(1,2),(3,66),(4,44),(5,55),(6,33),(10,110)]
  | 125 => ![(1,2),(3,30),(4,20),(6,15),(8,40),(9,90)]
  | 126 => ![(1,2),(5,30),(8,24),(10,35),(15,90),(20,45)]
  | 128 => ![(1,2),(3,12),(5,80),(6,24),(7,56),(14,112)]
  | 130 => ![(1,2),(3,12),(6,15),(8,40),(9,90),(16,80)]
  | 132 => ![(1,2),(5,30),(7,56),(9,36),(10,60),(15,40)]
  | 133 => ![(1,2),(3,21),(4,28),(6,42),(10,35),(12,84)]
  | 135 => ![(1,2),(4,12),(7,105),(8,40),(14,63),(21,70)]
  | 136 => ![(1,2),(3,12),(5,80),(6,24),(7,56),(10,85)]
  | 140 => ![(1,2),(3,12),(6,15),(9,90),(16,80),(45,126)]
  | 143 => ![(1,2),(3,39),(4,44),(5,55),(6,33),(8,104)]
  | 147 => ![(1,2),(4,12),(5,30),(9,63),(10,35),(18,126)]
  | 150 => ![(1,2),(7,105),(8,24),(9,36),(11,132),(16,80)]
  | 152 => ![(1,2),(3,12),(5,80),(6,24),(7,56),(14,112)]
  | 153 => ![(1,2),(4,12),(5,30),(8,72),(10,85),(14,63)]
  | 160 => ![(1,2),(3,12),(6,15),(7,56),(9,90),(14,112)]
  | 162 => ![(1,2),(5,30),(8,24),(10,60),(11,132),(14,63)]
  | 165 => ![(1,2),(4,12),(7,105),(8,40),(9,90),(18,45)]
  | 169 => ![(1,2),(3,39),(4,52),(5,130),(6,78),(8,104)]
  | 170 => ![(1,2),(3,12),(6,15),(8,40),(9,90),(16,80)]
  | 171 => ![(1,2),(4,12),(5,30),(8,72),(14,63),(15,90)]
  | 175 => ![(1,2),(3,21),(4,20),(6,15),(8,40),(9,90)]
  | 187 => ![(1,2),(3,66),(4,44),(5,55),(6,33),(7,154)]
  | 189 => ![(1,2),(4,12),(5,30),(8,72),(10,35),(13,182)]
  | 195 => ![(1,2),(4,12),(7,105),(8,40),(9,90),(18,45)]
  | 204 => ![(1,2),(5,30),(7,56),(9,36),(10,60),(11,132)]
  | 209 => ![(1,2),(3,57),(4,44),(5,55),(6,33),(7,154)]
  | 221 => ![(1,2),(3,39),(4,52),(5,130),(6,51),(8,104)]
  | 225 => ![(1,2),(4,12),(7,105),(8,40),(14,63),(16,144)]
  | 243 => ![(1,2),(4,12),(5,30),(8,72),(10,135),(14,63)]
  | 245 => ![(1,2),(3,21),(4,20),(6,15),(8,40),(9,90)]
  | 247 => ![(1,2),(3,39),(4,52),(5,130),(6,78),(8,104)]
  | 255 => ![(1,2),(4,12),(7,105),(8,40),(9,90),(14,210)]
  | 275 => ![(1,2),(3,30),(4,20),(6,15),(7,154),(8,40)]
  | 289 => ![(1,2),(3,102),(4,68),(6,51),(8,136),(10,85)]
  | 323 => ![(1,2),(3,57),(4,68),(6,51),(8,136),(9,171)]
  | 325 => ![(1,2),(3,30),(4,20),(6,15),(8,40),(9,90)]
  | 343 => ![(1,2),(3,21),(4,28),(6,42),(10,35),(12,84)]
  | 361 => ![(1,2),(3,57),(4,76),(6,114),(9,171),(12,228)]
  | 425 => ![(1,2),(3,30),(4,20),(6,15),(7,350),(8,40)]
  | _ => fun _ => (0,0)

private def leftIndex (b : ℕ) (i : Fin 6) := (barrierPairs b i).1
private def rightIndex (b : ℕ) (i : Fin 6) := (barrierPairs b i).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem barrier_check (b : ℕ) (hb : b ∈ barriers) :
    (∀ i : Fin 6, 1 ≤ leftIndex b i ∧ leftIndex b i ≤ b ∧
      1 ≤ rightIndex b i ∧ rightIndex b i ≤ b ∧ leftIndex b i ≠ rightIndex b i ∧
      fr b (leftIndex b i) = fr b (rightIndex b i)) ∧
    (∀ i j : Fin 6, i ≠ j → fr b (leftIndex b i) ≠ fr b (leftIndex b j)) := by
  simp only [barriers, mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem bad_exact (b : ℕ) (hb : b ∈ barriers) : 6 ≤ coincident b := by
  obtain ⟨hw, hne⟩ := barrier_check b hb
  let f (i : Fin 6) := fr b (leftIndex b i)
  have hmem : ∀ i ∈ (univ : Finset (Fin 6)), f i ∈ repeats b := by
    intro i _
    obtain ⟨hm₁, hm₂, hn₁, hn₂, hmne, hval⟩ := hw i
    exact mem_repeats_iff.mpr ⟨leftIndex b i, rightIndex b i, mem_Icc.mpr ⟨hm₁, hm₂⟩,
      mem_Icc.mpr ⟨hn₁, hn₂⟩, hmne, rfl, hval.symm⟩
  have hinj : Function.Injective f := fun i j h => by by_contra! hij; exact hne i j hij h
  have h := card_le_card_of_injOn f hmem hinj.injOn
  simpa only [card_univ, Fintype.card_fin, repeats, coincident] using h

set_option maxRecDepth 4096 in
theorem smooth_low_in_table (n : ℕ) (hpos : 0 < n)
    (hpr : ∀ p : ℕ, p.Prime → p ∣ n → p ∈ primesSmall)
    (hfive : coincident n ≤ 5) : n ∈ smallGood := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n
      decide
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
    have hpmem := hpr p hp hpn
    obtain ⟨m, hm⟩ := hpn
    have hmpos : 0 < m := by
      by_contra! hh
      have h0 : m = 0 := by omega
      simp [h0] at hm
      omega
    have hmn : m < n := by
      rw [hm]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hmpos
    have hmdiv : m ∣ n := ⟨p, by simpa only [mul_comm m p] using hm⟩
    have hmem := ih m hmn hmpos (fun p' hp' hpm => hpr p' hp' (hpm.trans hmdiv))
      ((coincident_mono_dvd hmdiv hpos).trans hfive)
    rcases transitions m hmem p hpmem with hin | ⟨b, hb, hbm⟩
    · simpa only [hm, mul_comm p m] using hin
    · have hbdiv : b ∣ n := by simpa only [hm, mul_comm p m] using hbm
      have hbound := (bad_exact b hb).trans (coincident_mono_dvd hbdiv hpos)
      omega

set_option maxRecDepth 4096 in
theorem smooth_five (n : ℕ) (hpos : 0 < n)
    (hpr : ∀ p : ℕ, p.Prime → p ∣ n → p ∈ primesSmall) :
    coincident n = 5 ↔ n ∈ known := by
  have hknown : known ⊆ smallGood := by decide
  constructor
  · intro h
    exact (good_exact n (smooth_low_in_table n hpos hpr h.le)).mp h
  · intro h
    exact (good_exact n (hknown h)).mpr h

end FractionCollisions

namespace FractionCollisions

open OMA.S_oeis_a390319 Finset

private theorem primes_under_23 :
    ∀ p : Fin 23, p.val.Prime → p.val ∈ primesSmall := by decide +kernel

private theorem primes_under_11 :
    ∀ p : Fin 11, p.val.Prime → p.val = 2 ∨ p.val = 3 ∨ p.val = 5 ∨ p.val = 7 := by
  decide +kernel

private theorem known_smooth :
    ∀ n ∈ known, ∀ p ∈ n.primeFactors, p ∈ primesSmall := by decide +kernel

private theorem two_three_classification (n : ℕ) (hpos : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p = 2 ∨ p = 3) :
    n ≤ 4 ∨ 6 ∣ n ∨ 8 ∣ n ∨ 9 ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 4
    · exact Or.inl hn
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hp23 := h p hp hpn
    obtain ⟨m,hm⟩ := hpn
    have hmpos : 0 < m := by
      by_contra! hz
      have he : m = 0 := by omega
      simp [he] at hm
      omega
    have hlt : m < n := by rw [hm]; simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hmpos
    have hmn : m ∣ n := ⟨p, by simpa only [mul_comm m p] using hm⟩
    rcases ih m hlt hmpos (fun q hq hqm => h q hq (hqm.trans hmn)) with he | hs
    · rw [hm]
      rcases hp23 with rfl | rfl <;>
        interval_cases m <;> decide
    · rcases hs with hd | hd | hd
      · exact Or.inr (Or.inl (hd.trans hmn))
      · exact Or.inr (Or.inr (Or.inl (hd.trans hmn)))
      · exact Or.inr (Or.inr (Or.inr (hd.trans hmn)))

theorem no_five_if_big (n : ℕ) (hn : 0 < n) (hbig : ∃ p, p ∈ n.primeFactors ∧ 23 ≤ p) :
    coincident n ≠ 5 := by
  intro heq
  obtain ⟨q,hq,hq23⟩ := hbig
  obtain ⟨p,hpmem,hmax⟩ := Finset.exists_max_image n.primeFactors id ⟨q,hq⟩
  have hp23 : 23 ≤ p := hq23.trans (hmax q hq)
  obtain ⟨hp,hpn,_⟩ := Nat.mem_primeFactors.mp hpmem
  obtain ⟨a,ha⟩ := hpn
  have hapos : 0 < a := by
    by_contra! hz
    have he : a = 0 := by omega
    simp [he] at ha
    omega
  have haDiv : a ∣ n := ⟨p, by simpa only [mul_comm a p] using ha⟩
  have hbadscale (b : ℕ) (hb5 : 5 ≤ b) (hb9 : b ≤ 9) : ¬ b ∣ a := by
    intro hba
    have hd : b*p ∣ n := by
      rw [ha, mul_comm p a]
      exact Nat.mul_dvd_mul_right hba p
    have := (scaled_five_or_more p b hp hp23 hb5 hb9).trans (coincident_mono_dvd hd hn)
    omega
  have hpr (r : ℕ) (hr : r.Prime) (hrd : r ∣ a) : r = 2 ∨ r = 3 := by
    have hrl : r < 11 := by
      by_contra! hr11
      have hrp : r ≤ p := hmax r (Nat.mem_primeFactors.mpr ⟨hr, hrd.trans haDiv, hn.ne'⟩)
      have hrd' : p*r ∣ n := by
        rw [ha]
        exact Nat.mul_dvd_mul_left p hrd
      have := (prime_product_lower p r hp hr hr11 hrp).trans (coincident_mono_dvd hrd' hn)
      omega
    rcases primes_under_11 ⟨r, hrl⟩ hr with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hbadscale 5 (by decide) (by decide) (h ▸ hrd))
    · exact False.elim (hbadscale 7 (by decide) (by decide) (h ▸ hrd))
  rcases two_three_classification a hapos hpr with hsmall | h6 | h8 | h9
  · have hl := upper_scaled p a hp hp23 hapos hsmall
    rw [ha, mul_comm p a] at heq
    omega
  · exact hbadscale 6 (by decide) (by decide) h6
  · exact hbadscale 8 (by decide) (by decide) h8
  · exact hbadscale 9 (by decide) (by decide) h9

theorem exact_five (n : ℕ) : coincident n = 5 ↔ n ∈ known := by
  by_cases hzero : n = 0
  · subst n
    rw [count_eq_list]
    decide +kernel
  have hn : 0 < n := Nat.pos_of_ne_zero hzero
  constructor
  · intro heq
    have hnobig : ¬ ∃ p, p ∈ n.primeFactors ∧ 23 ≤ p :=
      fun hb => no_five_if_big n hn hb heq
    apply (smooth_five n hn (fun p hp hpd => ?_)).mp heq
    have hplt : p < 23 := by
      by_contra! hpge
      exact hnobig ⟨p, Nat.mem_primeFactors.mpr ⟨hp,hpd,hzero⟩, hpge⟩
    exact primes_under_23 ⟨p,hplt⟩ hp
  · intro h
    exact (smooth_five n hn (fun p hp hpd => known_smooth n h p
      (Nat.mem_primeFactors.mpr ⟨hp,hpd,hzero⟩))).mpr h

end FractionCollisions

theorem OMA.solution : type_of% @OMA.S_oeis_a390319.main := FractionCollisions.exact_five
