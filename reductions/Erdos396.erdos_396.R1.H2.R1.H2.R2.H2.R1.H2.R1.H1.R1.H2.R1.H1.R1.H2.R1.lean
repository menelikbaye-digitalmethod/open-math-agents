import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-!
Credit: @dotneet
The three-prime product bound is from PR #77794.

The first two prime divisors of the first shift and the first prime of the
second shift give a canonical modular-inverse coordinate. Count the triples
whose coordinate lands in the prescribed window, then estimate survival of
the remaining fifteen divisor conditions inside that window.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
open Finset
open scoped Classical

private lemma inverse_dvd {a r : ℕ} (hr : r.Prime) (ha : ¬ r ∣ a) :
    r ∣ a * (-((a : ZMod r)⁻¹)).val + 1 := by
  let : Fact r.Prime := ⟨hr⟩
  have h : (a : ZMod r) ≠ 0 := fun h => ha ((ZMod.natCast_eq_zero_iff ..).mp h)
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  rw [ZMod.natCast_zmod_val]
  simp [h]

private lemma inverse_recovery {a r u : ℕ} (hr : r.Prime) (ha : ¬ r ∣ a)
    (hu : u < r) (hd : r ∣ a*u + 1) :
    u = (-((a : ZMod r)⁻¹)).val := by
  let : Fact r.Prime := ⟨hr⟩
  have h : (a : ZMod r) ≠ 0 := fun h => ha ((ZMod.natCast_eq_zero_iff ..).mp h)
  have hzero := (ZMod.natCast_eq_zero_iff ..).mpr hd
  push_cast at hzero
  have he : (u : ZMod r) = -(a : ZMod r)⁻¹ := by
    apply mul_left_cancel₀ h
    rw [mul_neg, mul_inv_cancel₀ h]
    linear_combination hzero
  simpa [ZMod.val_natCast_of_lt hu] using congrArg ZMod.val he

private lemma cube_bound {t p q r : ℕ} (ht : 2 ≤ t)
    (hp : 2*t^2 ≤ p) (hq : 2*t^2 ≤ q) (hr : 2*t^2 ≤ r) :
    2*t^6 + 9 < p*q*r := by
  have ht' := Nat.pow_le_pow_left ht 6
  norm_num at ht'
  calc
    2*t^6+9 < (2*t^2)*(2*t^2)*(2*t^2) := by nlinarith only [ht']
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hp hq) hr

private lemma rigid {t n p q p' j k : ℕ} (ht : 2 ≤ t) (hn : 0 < n)
    (hn' : n ≤ 2*t^6+9) (hjk : j ≠ k)
    (hp : p ∈ (Ioc (2*t^2) (t^3)).filter (fun z => z.Prime ∧ z%37=j))
    (hq : q ∈ (Ioc (2*t^2) (t^3)).filter (fun z => z.Prime ∧ z%37=k))
    (hp' : p' ∈ (Ioc (2*t^2) (t^3)).filter (fun z => z.Prime ∧ z%37=j))
    (hd : p ∣ n) (he : q ∣ n) (hf : p' ∣ n) : p = p' := by
  simp only [mem_filter, mem_Ioc] at hp hq hp'
  by_contra h
  have h1 : p ≠ q := by rintro rfl; exact hjk (hp.2.2.symm.trans hq.2.2)
  have h2 : q ≠ p' := by rintro rfl; exact hjk (hp'.2.2.symm.trans hq.2.2)
  have hu := OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.prod_three_primes_le_of_dvd hn hp.2.1 hq.2.1 hp'.2.1 h1 h h2 hd he hf
  have hl := cube_bound ht hp.1.1.le hq.1.1.le hp'.1.1.le
  omega

/-- Density of prime triples landing in the dyadic modular-inverse window. -/
def H1 : Prop := ∃ A T : ℕ, ∀ t ≥ T,
  let P := fun j : ℕ => (Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p % 37 = j)
  let V := fun w : ℕ × ℕ × ℕ => w.1 * w.2.1 * (-((w.1 * w.2.1 : ℕ) : ZMod w.2.2)⁻¹).val
  let C := (P 19 ×ˢ (P 20 ×ˢ P 21)).filter (fun w => V w ∈ Ioc (t^6) (2*t^6))
  t^6 ≤ A*C.card

/-- Conditional survival of the fourth through eighteenth divisor conditions. -/
def H2 : Prop := ∃ B T : ℕ, ∀ t ≥ T,
  let P := fun j : ℕ => (Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p % 37 = j)
  let V := fun w : ℕ × ℕ × ℕ => w.1 * w.2.1 * (-((w.1 * w.2.1 : ℕ) : ZMod w.2.2)⁻¹).val
  let C := (P 19 ×ˢ (P 20 ×ˢ P 21)).filter (fun w => V w ∈ Ioc (t^6) (2*t^6))
  let G := C.filter (fun w => (∃ s ∈ P 22, s ∣ V w + 1) ∧
    ∀ i ∈ Ico 2 9, ∀ b ∈ range 2, ∃ s ∈ P (2*i+b+19), s ∣ V w+i)
  C.card ≤ B*G.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  rintro ⟨A, T, hA⟩ ⟨B, U, hB⟩
  refine ⟨A*B, max 2 (max T U), ?_⟩
  intro t ht
  have ht2 : 2 ≤ t := by omega
  let P := fun j : ℕ => (Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p % 37 = j)
  let V := fun w : ℕ × ℕ × ℕ => w.1 * w.2.1 * (-((w.1 * w.2.1 : ℕ) : ZMod w.2.2)⁻¹).val
  let C := (P 19 ×ˢ (P 20 ×ˢ P 21)).filter (fun w => V w ∈ Ioc (t^6) (2*t^6))
  let G := C.filter (fun w => (∃ s ∈ P 22, s ∣ V w + 1) ∧
    ∀ i ∈ Ico 2 9, ∀ b ∈ range 2, ∃ s ∈ P (2*i+b+19), s ∣ V w+i)
  let D := (Ico (t^6) (2*t^6)).filter fun m => ∀ i ∈ range 9, ∀ b ∈ range 2,
    ∃ s ∈ P (2*i+b+19), s ∣ m+1+i
  have hinv {p q r : ℕ} (hp : p ∈ P 19) (hq : q ∈ P 20) (hr : r ∈ P 21) :
      ¬r ∣ p*q := by
    simp only [P, mem_filter] at hp hq hr
    intro h
    rcases hr.2.1.dvd_mul.mp h with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hr.2.1 hp.2.1).mp h
      subst p; omega
    · have he := (Nat.prime_dvd_prime_iff_eq hr.2.1 hq.2.1).mp h
      subst q; omega
  have hinfo {w : ℕ × ℕ × ℕ} (hw : w ∈ G) :
      (w.1 ∈ P 19 ∧ w.2.1 ∈ P 20 ∧ w.2.2 ∈ P 21) ∧
      (t^6 < V w ∧ V w ≤ 2*t^6) ∧
      (w.1 ∣ V w ∧ w.2.1 ∣ V w ∧ w.2.2 ∣ V w+1) ∧
      (∃ s ∈ P 22, s ∣ V w+1) ∧
      ∀ i ∈ Ico 2 9, ∀ b ∈ range 2, ∃ s ∈ P (2*i+b+19), s ∣ V w+i := by
    obtain ⟨hC, hrem⟩ := mem_filter.mp hw
    obtain ⟨htup, hwin⟩ := mem_filter.mp hC
    obtain ⟨hp, hqr⟩ := mem_product.mp htup
    obtain ⟨hq, hr⟩ := mem_product.mp hqr
    refine ⟨⟨hp,hq,hr⟩, mem_Ioc.mp hwin, ⟨?_, ?_, ?_⟩, hrem⟩
    · exact dvd_trans (dvd_mul_right ..) (dvd_mul_right ..)
    · exact dvd_trans (dvd_mul_left ..) (dvd_mul_right ..)
    · exact inverse_dvd (mem_filter.mp hr).2.1 (hinv hp hq hr)
  have hmap {w : ℕ × ℕ × ℕ} (hw : w ∈ G) : V w - 1 ∈ D := by
    obtain ⟨hp, hwin, hd, hs, hrest⟩ := hinfo hw
    have he : V w - 1 + 1 = V w := by omega
    apply mem_filter.mpr
    refine ⟨mem_Ico.mpr ⟨by omega,by omega⟩, ?_⟩
    intro i hi b hb
    rw [he]
    by_cases hi0 : i = 0
    · subst i
      rcases (show b=0 ∨ b=1 by have := mem_range.mp hb; omega) with rfl | rfl
      · exact ⟨w.1,hp.1,by simpa using hd.1⟩
      · exact ⟨w.2.1,hp.2.1,by simpa using hd.2.1⟩
    by_cases hi1 : i = 1
    · subst i
      rcases (show b=0 ∨ b=1 by have := mem_range.mp hb; omega) with rfl | rfl
      · exact ⟨w.2.2,hp.2.2,hd.2.2⟩
      · exact hs
    exact hrest i (mem_Ico.mpr ⟨by omega, mem_range.mp hi⟩) b hb
  have hinj {w x : ℕ × ℕ × ℕ} (hw : w ∈ G) (hx : x ∈ G)
      (h : V w-1 = V x-1) : w = x := by
    obtain ⟨wp, ww, wd, ⟨s, hsp, hsd⟩, _⟩ := hinfo hw
    obtain ⟨xp, xw, xd, _⟩ := hinfo hx
    have same : V x = V w := by omega
    rw [same] at xd
    have ep := rigid ht2 (n := V w) (by omega) (by omega) (by decide : 19 ≠ 20)
      wp.1 wp.2.1 xp.1 wd.1 wd.2.1 xd.1
    have eq' := rigid ht2 (n := V w) (by omega) (by omega) (by decide : 20 ≠ 19)
      wp.2.1 wp.1 xp.2.1 wd.2.1 wd.1 xd.2.1
    have er := rigid ht2 (n := V w+1) (by omega) (by omega) (by decide : 21 ≠ 22)
      wp.2.2 hsp xp.2.2 wd.2.2 hsd xd.2.2
    exact Prod.ext ep (Prod.ext eq' er)
  have hsurj {m : ℕ} (hm : m ∈ D) : ∃ w ∈ G, V w-1 = m := by
    obtain ⟨hwin, hrow⟩ := mem_filter.mp hm
    obtain ⟨p, hp, hdp⟩ := hrow 0 (by decide) 0 (by decide)
    obtain ⟨q, hq, hdq⟩ := hrow 0 (by decide) 1 (by decide)
    obtain ⟨r, hr, hdr⟩ := hrow 1 (by decide) 0 (by decide)
    obtain ⟨s, hs, hds⟩ := hrow 1 (by decide) 1 (by decide)
    change p ∈ P 19 at hp
    change q ∈ P 20 at hq
    change r ∈ P 21 at hr
    change s ∈ P 22 at hs
    have hpp := (mem_filter.mp hp).2
    have hqq := (mem_filter.mp hq).2
    have hrr := (mem_filter.mp hr).2
    have hd : p*q ∣ m+1 := by
      apply (Nat.coprime_primes hpp.1 hqq.1).mpr (by rintro rfl; omega) |>.mul_dvd_of_dvd_of_dvd
      · simpa using hdp
      · simpa using hdq
    obtain ⟨u, hu⟩ := hd
    have hwin' := mem_Ico.mp hwin
    have hlt : u < r := by
      by_contra! hle
      have hu' := Nat.mul_le_mul_left (p*q) hle
      have hbig := cube_bound ht2 (mem_Ioc.mp (mem_filter.mp hp).1).1.le
        (mem_Ioc.mp (mem_filter.mp hq).1).1.le (mem_Ioc.mp (mem_filter.mp hr).1).1.le
      omega
    have hy : V (p,q,r) = m+1 := by
      have hrec := inverse_recovery hrr.1 (hinv hp hq hr) hlt (by simpa [← hu] using hdr)
      change p*q * _ = m+1
      rw [← hrec, ← hu]
    refine ⟨(p,q,r), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp,mem_product.mpr ⟨hq,hr⟩⟩,
      mem_Ioc.mpr ⟨by omega, by omega⟩⟩, ⟨⟨s,hs,by simpa [hy] using hds⟩, ?_⟩⟩, by omega⟩
    intro i hi b hb
    simpa [hy] using hrow i (mem_range.mpr (mem_Ico.mp hi).2) b hb
  have hc : G.card = D.card := Finset.card_bij' (fun w _ => V w-1)
    (fun m hm => (hsurj hm).choose) (fun _ hw => hmap hw)
    (fun m hm => (hsurj hm).choose_spec.1)
    (fun w hw => hinj (hsurj (hmap hw)).choose_spec.1 hw (hsurj (hmap hw)).choose_spec.2)
    (fun m hm => (hsurj hm).choose_spec.2)
  have h1 : t^6 ≤ A*C.card := hA t (by omega)
  have h2 : C.card ≤ B*G.card := hB t (by omega)
  change t^6 ≤ (A*B)*D.card
  calc
    _ ≤ A * C.card := h1
    _ ≤ A * (B * G.card) := Nat.mul_le_mul_left _ h2
    _ = _ := by rw [hc, Nat.mul_assoc]

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
