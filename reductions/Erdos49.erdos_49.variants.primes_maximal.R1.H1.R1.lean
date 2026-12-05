import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R1

/-! Reduction of the composite totient-chain bound to counting records among
powers of two times an odd prime, with or without prescribed other composites. -/
namespace OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H1_R1

private theorem two_mul_totient_pow_two_mul {k p : ℕ}
    (hk : 0 < k) (hp : p.Prime) (hodd : Odd p) :
    2 * (2 ^ k * p).totient = 2 ^ k * (p - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hc := (Nat.coprime_pow_left_iff (by omega : 0 < k.succ) 2 p).2 hodd.coprime_two_left
  rw [Nat.totient_mul hc, Nat.totient_prime_pow_succ Nat.prime_two, Nat.totient_prime hp]
  simp only [Nat.reduceSub, mul_one, pow_succ']
  ac_rfl

private theorem two_mul_totient_add_pow_eq {k p : ℕ}
    (hk : 0 < k) (hp : p.Prime) (hodd : Odd p) :
    2 * (2 ^ k * p).totient + 2 ^ k = 2 ^ k * p := by
  rw [two_mul_totient_pow_two_mul hk hp hodd, ← mul_add_one,
    Nat.sub_add_cancel ((by decide : 1 ≤ 2).trans hp.two_le)]

private theorem multiple_gap {a b d : ℕ} (ha : d ∣ a) (hb : d ∣ b)
    (hlt : a < b) : a + d ≤ b := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  have hij := Nat.lt_of_mul_lt_mul_left hlt
  rw [← mul_add_one]
  exact Nat.mul_le_mul_left _ hij

/-- The later conflicting elements of any given dyadic prime are ordered by
conflict. This includes pairs with equal totient. -/
private theorem dyadic_conflict_successors {m x y : ℕ}
    (hm : ∃ k, 0 < k ∧ ∃ p, p.Prime ∧ Odd p ∧ m = 2 ^ k * p) (hx : ∃ k, 0 < k ∧ ∃ p, p.Prime ∧ Odd p ∧ x = 2 ^ k * p)
    (hy : ∃ k, 0 < k ∧ ∃ p, p.Prime ∧ Odd p ∧ y = 2 ^ k * p) (hmx : m < x) (hxy : x < y)
    (hφx : x.totient ≤ m.totient) (hφy : y.totient ≤ m.totient) :
    y.totient ≤ x.totient := by
  obtain ⟨k, hk, p, hp, hpodd, rfl⟩ := hm
  obtain ⟨l, hl, q, hq, hqodd, rfl⟩ := hx
  obtain ⟨r, hr, s, hs, hsodd, rfl⟩ := hy
  have hmEq := two_mul_totient_add_pow_eq hk hp hpodd
  have hxEq := two_mul_totient_add_pow_eq hl hq hqodd
  have hyEq := two_mul_totient_add_pow_eq hr hs hsodd
  have hmPos : 0 < (2 : ℕ) ^ k := by positivity
  have hym : 2 ^ r * (s - 1) < 2 ^ k * p := by
    rw [← two_mul_totient_pow_two_mul hr hs hsodd]
    omega
  have hlr : l < r := by
    by_contra! hrl
    have hgap := multiple_gap
      ((pow_dvd_pow (2 : ℕ) hrl).trans (dvd_mul_right (2 ^ l) q))
      (dvd_mul_right (2 ^ r) s) hxy
    omega
  have hgap := multiple_gap
    ((pow_dvd_pow (2 : ℕ) hlr.le).trans (dvd_mul_right (2 ^ r) (s - 1)))
    (dvd_mul_right (2 ^ l) q) (hym.trans hmx)
  rw [← two_mul_totient_pow_two_mul hr hs hsodd] at hgap
  omega


private theorem exists_record_predecessor {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) :
    ∃ y ∈ S.filter (fun y => ∀ z ∈ S, z < y → z.totient < y.totient),
      y ≤ x ∧ x.totient ≤ y.totient := by
  let P := S.filter fun y => y ≤ x ∧ x.totient ≤ y.totient
  have hxP : x ∈ P := Finset.mem_filter.mpr ⟨hx, le_rfl, le_rfl⟩
  let y := P.min' ⟨x, hxP⟩
  obtain ⟨hyS, hyx, hφ⟩ := Finset.mem_filter.mp (Finset.min'_mem P ⟨x, hxP⟩)
  refine ⟨y, Finset.mem_filter.mpr ⟨hyS, ?_⟩, hyx, hφ⟩
  intro z hz hzy
  by_contra! hzφ
  have hzP : z ∈ P := Finset.mem_filter.mpr ⟨hz, hzy.le.trans hyx, hφ.trans hzφ⟩
  exact hzy.not_ge (Finset.min'_le P z hzP)

private theorem card_le_records {S A : Finset ℕ}
    (hS : ∀ x ∈ S, ∃ k, 0 < k ∧ ∃ p, p.Prime ∧ Odd p ∧ x = 2 ^ k * p)
    (hA : A ⊆ S) (hmono : StrictMonoOn Nat.totient (A : Set ℕ)) :
    A.card ≤ (S.filter fun x => ∀ y ∈ S, y < x → y.totient < x.totient).card := by
  classical
  have hex (x : ℕ) (hx : x ∈ A) := exists_record_predecessor (hA hx)
  let f (x : ℕ) := if h : x ∈ A then Classical.choose (hex x h) else 0
  have hf (x : ℕ) (hx : x ∈ A) :
      f x ∈ S.filter (fun y => ∀ z ∈ S, z < y → z.totient < y.totient) ∧
        f x ≤ x ∧ x.totient ≤ (f x).totient := by
    simpa only [f, dif_pos hx] using Classical.choose_spec (hex x hx)
  apply Finset.card_le_card_of_injOn f (fun x hx => (hf x hx).1)
  have no_lt (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A) (hxy : x < y) (heq : f x = f y) :
      False := by
    obtain ⟨hfx, hfxle, hφx⟩ := hf x hx
    have hφy := (hf y hy).2.2
    rw [← heq] at hφy
    have hφ : y.totient ≤ x.totient := by
      rcases hfxle.lt_or_eq with hlt | heq'
      · exact dyadic_conflict_successors (hS _ (Finset.mem_filter.mp hfx).1)
          (hS x (hA hx)) (hS y (hA hy)) hlt hxy hφx hφy
      · simpa only [heq'] using hφy
    exact (hmono hx hy hxy).not_ge hφ
  intro x hx y hy heq
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact (no_lt x y hx hy hxy heq).elim
  · rfl
  · exact (no_lt y x hy hx hyx heq.symm).elim

private theorem from_composite_bound
    (h : ∀ N ≥ 2, ∀ S : Finset ℕ, S ⊆ Finset.Icc 3 N →
      (∀ n ∈ S, ¬ n.Prime) → StrictMonoOn Nat.totient (S : Set ℕ) →
      S.card + 1 ≤ Nat.primeCounting N) :
    OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1.H1 := by
  intro N hN A hA hsmall hmono
  let S := A.filter (3 ≤ ·)
  have hsub : S ⊆ A := Finset.filter_subset _ _
  have hbound := h N hN S (by
    intro n hn
    obtain ⟨hnA, hl⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr ⟨hl, (Finset.mem_Icc.mp (hA hnA)).2⟩)
    (by
      intro n hn hp
      have hl := (Finset.mem_filter.mp hn).2
      have hu := hsmall n (hsub hn) hp
      omega)
    (hmono.mono hsub)
  have hpartition := Finset.card_sdiff_add_card_eq_card hsub
  have hone : (A \ S).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have small (z : ℕ) (hz : z ∈ A \ S) : (z = 1 ∨ z = 2) ∧ z ∈ A := by
      obtain ⟨hzA, hzS⟩ := Finset.mem_sdiff.mp hz
      have hl := (Finset.mem_Icc.mp (hA hzA)).1
      exact ⟨by
        have hu : ¬ 3 ≤ z := fun hh => hzS (Finset.mem_filter.mpr ⟨hzA, hh⟩)
        omega, hzA⟩
    obtain ⟨hx12, hxA⟩ := small x hx
    obtain ⟨hy12, hyA⟩ := small y hy
    have hnot : ¬ (1 ∈ A ∧ 2 ∈ A) := by
      rintro ⟨h1, h2⟩
      have ht := hmono h1 h2 (show 1 < 2 by decide)
      simp [Nat.totient_one, Nat.totient_two] at ht
    rcases hx12 with rfl | rfl <;> rcases hy12 with rfl | rfl
    · rfl
    · exact (hnot ⟨hxA, hyA⟩).elim
    · exact (hnot ⟨hyA, hxA⟩).elim
    · rfl
  omega


-- Bound the maximum for chains whose composite terms all have the form 2^k * p.
def H1 : Prop :=
  ∀ N ≥ 2,
    let D := ((Finset.Icc 1 N).sigma fun k => (N / 2 ^ k).primesLE.erase 2).image
      (fun a => 2 ^ a.1 * a.2)
    (D.filter fun x => ∀ y ∈ D, y < x → y.totient < x.totient).card + 1 ≤ Nat.primeCounting N

-- For a nonempty chain of the other composites, charge its terms and the
-- records among its compatible terms of the form 2^k * p.
def H2 : Prop :=
  ∀ N ≥ 2,
    let D := ((Finset.Icc 1 N).sigma fun k => (N / 2 ^ k).primesLE.erase 2).image
      (fun a => 2 ^ a.1 * a.2)
    ∀ E : Finset ℕ, E.Nonempty → E ⊆ Finset.Icc 3 N \ D →
      (∀ n ∈ E, ¬ n.Prime) → StrictMonoOn Nat.totient (E : Set ℕ) →
      let C := D.filter (fun x => ∀ y ∈ E,
        (x < y → x.totient < y.totient) ∧ (y < x → y.totient < x.totient))
      E.card + (C.filter fun x => ∀ y ∈ C, y < x → y.totient < x.totient).card + 1 ≤
        Nat.primeCounting N

theorem main : H1 → H2 → OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1.H1 := by
  intro h₁ h₂
  apply from_composite_bound
  intro N hN S hS hcomp hmono
  let D := ((Finset.Icc 1 N).sigma fun k => (N / 2 ^ k).primesLE.erase 2).image
    (fun a => 2 ^ a.1 * a.2)
  have hD (x : ℕ) (hx : x ∈ D) :
      ∃ k, 0 < k ∧ ∃ p, p.Prime ∧ Odd p ∧ x = 2 ^ k * p := by
    obtain ⟨⟨k, p⟩, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hk, hp⟩ := Finset.mem_sigma.mp ha
    have hp' := Finset.mem_erase.mp hp
    have hprime := (Nat.mem_primesLE.mp hp'.2).2
    exact ⟨k, (Finset.mem_Icc.mp hk).1, p, hprime, hprime.odd_of_ne_two hp'.1, rfl⟩
  let E := S \ D
  have hES : E ⊆ S := Finset.sdiff_subset
  by_cases hE : E.Nonempty
  · let C := D.filter (fun x => ∀ y ∈ E,
        (x < y → x.totient < y.totient) ∧ (y < x → y.totient < x.totient))
    have hEsub : E ⊆ Finset.Icc 3 N \ D := by
      intro n hn
      exact Finset.mem_sdiff.mpr ⟨hS (hES hn), (Finset.mem_sdiff.mp hn).2⟩
    have hC : S \ E ⊆ C := by
      intro x hx
      obtain ⟨hxS, hxE⟩ := Finset.mem_sdiff.mp hx
      have hxD : x ∈ D := by
        by_contra! hnD
        exact hxE (Finset.mem_sdiff.mpr ⟨hxS, hnD⟩)
      exact Finset.mem_filter.mpr ⟨hxD, fun y hy =>
        ⟨hmono hxS (hES hy), hmono (hES hy) hxS⟩⟩
    have hcap : (S \ E).card ≤ (C.filter fun x => ∀ y ∈ C, y < x → y.totient < x.totient).card :=
      card_le_records (S := C) (fun x hx => hD x (Finset.mem_filter.mp hx).1) hC
        (hmono.mono Finset.sdiff_subset)
    have hbudget := h₂ N hN E hE hEsub (fun n hn => hcomp n (hES hn)) (hmono.mono hES)
    change E.card + (C.filter fun x => ∀ y ∈ C, y < x → y.totient < x.totient).card + 1 ≤
      Nat.primeCounting N at hbudget
    have hpartition := Finset.card_sdiff_add_card_eq_card hES
    omega
  · have hSD : S ⊆ D := by
      intro x hx
      by_contra! hnD
      exact hE ⟨x, Finset.mem_sdiff.mpr ⟨hx, hnD⟩⟩
    have hcap := card_le_records hD hSD hmono
    exact (Nat.add_le_add_right hcap 1).trans (h₁ N hN)

end OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H1_R1
