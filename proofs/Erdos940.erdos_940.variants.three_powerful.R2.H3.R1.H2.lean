import OMAReductions.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1

/-!
Proof of Erdos940.erdos_940.variants.three_powerful.R2.H3.R1.H2.
-/

namespace Erdos940H2
section AnkenySec

/-
Legendre–Gauss three squares, sufficiency. The squarefree reduction, auxiliary primes, and Minkowski argument are from Kenta Kitamura, KitaKen1/lean-eval-conway-schneeberger-fifteen, Submission/ConwayFifteen.lean at commit 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c. Copyright 2026 Kenta Kitamura. Used under the Apache License, Version 2.0. The source project includes benchmark scaffolding copyright 2026 Lean FRO, LLC under the same license. This extraction uses only the proof and adds the natural-number and zero cases.
-/
open Matrix
namespace ThreeSquares

def IsSum3Sq (n : ℤ) : Prop := ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n

theorem IsSum3Sq.mul_sq {n : ℤ} (k : ℤ) (h : IsSum3Sq n) :
    IsSum3Sq (k ^ 2 * n) := by
  obtain ⟨x, y, z, hxyz⟩ := h
  exact ⟨k * x, k * y, k * z, by linear_combination (k ^ 2) * hxyz⟩

private lemma odd_sq_mod8 {k : ℕ} (hk : ¬ 2 ∣ k) : k ^ 2 % 8 = 1 := by
  obtain ⟨j, hj⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, j * (j + 1) = 2 * t := (Nat.even_mul_succ_self j).exists_two_nsmul _
  have : k ^ 2 = 8 * t + 1 := by subst hj; ring_nf; nlinarith [ht]
  omega

theorem isSum3Sq_of_core
    (core : ∀ m : ℕ, Squarefree m →
      (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) →
      IsSum3Sq (m : ℤ)) :
    ∀ n : ℕ, 0 < n → (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) →
      IsSum3Sq (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn hform
    by_cases h4 : 4 ∣ n
    · obtain ⟨m, rfl⟩ := h4
      have hm : IsSum3Sq (m : ℤ) :=
        IH m (by omega) (by omega)
          (fun a b hab => hform (a + 1) b (by rw [hab]; ring))
      obtain ⟨x, y, z, hxyz⟩ := hm
      exact ⟨2 * x, 2 * y, 2 * z, by push_cast; linear_combination (4 : ℤ) * hxyz⟩
    · by_cases h8 : n % 8 = 7
      · exact absurd (by omega : n = 4 ^ 0 * (8 * (n / 8) + 7))
          (hform 0 (n / 8))
      · -- strip the square part
        obtain ⟨m, k, hmk, hsf⟩ := Nat.sq_mul_squarefree n
        have hk2 : ¬ 2 ∣ k := by
          intro ⟨j, hj⟩
          exact h4 ⟨j ^ 2 * m, by subst hj; rw [← hmk]; ring⟩
        have hkodd : k ^ 2 % 8 = 1 := odd_sq_mod8 hk2
        have hmmod : m % 8 = n % 8 := by
          have h1 : n % 8 = k ^ 2 % 8 * (m % 8) % 8 := by
            rw [← Nat.mul_mod, hmk]
          rw [hkodd, one_mul] at h1
          omega
        have hcore : IsSum3Sq (m : ℤ) := by
          refine core m hsf ?_
          have hmod4 : ¬ n % 4 = 0 := fun hc => h4 (Nat.dvd_of_mod_eq_zero hc)
          omega
        have := hcore.mul_sq (k : ℤ)
        rwa [show ((k : ℤ)) ^ 2 * (m : ℤ) = ((n : ℕ) : ℤ) by
          rw [← hmk]; push_cast; ring] at this
end ThreeSquares
namespace Dirichlet

open Finset Function

end Dirichlet

namespace Ankeny

def formR (m c b t x y z : ℤ) : ℤ := t * (c * x + b * y) + m * z

def formPsi (c b h' x y : ℤ) : ℤ := c * x ^ 2 + 2 * b * x * y + h' * y ^ 2

def formQ (m c b h' t x y z : ℤ) : ℤ :=
  formR m c b t x y z ^ 2 + formPsi c b h' x y

theorem c_mul_formPsi {m c b h' : ℤ} (hch : c * h' = b ^ 2 + m) (x y : ℤ) :
    c * formPsi c b h' x y = (c * x + b * y) ^ 2 + m * y ^ 2 := by
  unfold formPsi
  linear_combination y ^ 2 * hch

theorem formPsi_nonneg {m c b h' : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) (x y : ℤ) : 0 ≤ formPsi c b h' x y := by
  have h := c_mul_formPsi hch x y
  nlinarith [sq_nonneg (c * x + b * y), sq_nonneg y]

theorem formPsi_pos {m c b h' : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < formPsi c b h' x y := by
  have h := c_mul_formPsi hch x y
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := by
      rcases hxy with h' | h'
      · exact h'
      · exact absurd rfl h'
    have hcx : c * x ≠ 0 := mul_ne_zero hc.ne' hx
    have h2 : 0 < (c * x) ^ 2 := by
      rcases lt_or_gt_of_ne hcx with h' | h' <;> nlinarith
    nlinarith [h]
  · have hy2 : 0 < y ^ 2 := by
      rcases lt_or_gt_of_ne hy with h' | h' <;> nlinarith
    nlinarith [h, sq_nonneg (c * x + b * y), mul_pos hm hy2]

theorem formQ_pos {m c b h' t : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) {x y z : ℤ}
    (hxyz : ¬(x = 0 ∧ y = 0 ∧ z = 0)) :
    0 < formQ m c b h' t x y z := by
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy
    have hz : z ≠ 0 := fun hz => hxyz ⟨rfl, rfl, hz⟩
    have hQ : formQ m c b h' t 0 0 z = (m * z) ^ 2 := by
      unfold formQ formR formPsi
      ring
    rw [hQ]
    have hmz : m * z ≠ 0 := mul_ne_zero hm.ne' hz
    rcases lt_or_gt_of_ne hmz with h' | h' <;> nlinarith
  · have hxy' : x ≠ 0 ∨ y ≠ 0 := by tauto
    have h1 := formPsi_pos hc hm hch hxy'
    have h2 := sq_nonneg (formR m c b t x y z)
    unfold formQ
    linarith

theorem m_dvd_formQ {m c b h' t : ℤ} (hch : c * h' = b ^ 2 + m)
    (hmt : m ∣ c * t ^ 2 + 1) (hcm : IsCoprime c m) (x y z : ℤ) :
    m ∣ formQ m c b h' t x y z := by
  obtain ⟨k, hk⟩ := hmt
  have hdvd : m ∣ c * formQ m c b h' t x y z := by
    refine ⟨k * (c * x + b * y) ^ 2 + 2 * c * t * (c * x + b * y) * z
      + c * m * z ^ 2 + y ^ 2, ?_⟩
    unfold formQ formR formPsi
    linear_combination ((c * x + b * y) ^ 2) * hk + y ^ 2 * hch
  exact hcm.symm.dvd_of_dvd_mul_left hdvd

theorem eq_of_dvd_of_lt_two_mul {m v : ℤ} (hm : 0 < m) (hv : m ∣ v)
    (h0 : 0 < v) (h2 : v < 2 * m) : v = m := by
  obtain ⟨k, rfl⟩ := hv
  have h1 : 1 ≤ k := by nlinarith
  have hk2 : k < 2 := by nlinarith
  have hk : k = 1 := by omega
  rw [hk, mul_one]

theorem formQ_eq_m {m c b h' t : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) (hmt : m ∣ c * t ^ 2 + 1) (hcm : IsCoprime c m)
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : formQ m c b h' t x y z < 2 * m) :
    formQ m c b h' t x y z = m :=
  eq_of_dvd_of_lt_two_mul hm (m_dvd_formQ hch hmt hcm x y z)
    (formQ_pos hc hm hch hne) hlt

theorem even_padicValNat_of_not_isSquare {p m : ℕ} [hp : Fact p.Prime]
    (hns : ¬ IsSquare (-(m : ZMod p))) :
    ∀ N a b : ℕ, N = a ^ 2 + m * b ^ 2 → N ≠ 0 → Even (padicValNat p N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro a b hN hN0
    by_cases hpN : p ∣ N
    · have hpb : p ∣ b := by
        by_contra hpb
        apply hns
        have hb0 : (b : ZMod p) ≠ 0 := fun hb0 =>
          hpb ((CharP.cast_eq_zero_iff (ZMod p) p b).mp hb0)
        have hzero : ((a : ZMod p)) ^ 2 + (m : ZMod p) * ((b : ZMod p)) ^ 2 = 0 := by
          have h1 : ((N : ℕ) : ZMod p) = 0 := (CharP.cast_eq_zero_iff _ p N).mpr hpN
          rw [hN] at h1
          push_cast at h1
          exact h1
        refine ⟨(a : ZMod p) * ((b : ZMod p))⁻¹, ?_⟩
        field_simp
        linear_combination -hzero
      have hpa : p ∣ a := by
        have hmb : p ∣ m * b ^ 2 := Dvd.dvd.mul_left (dvd_pow hpb two_ne_zero) m
        have ha2 : p ∣ a ^ 2 := by
          have hsub := Nat.dvd_sub hpN hmb
          have heq : N - m * b ^ 2 = a ^ 2 := by omega
          rwa [heq] at hsub
        exact hp.out.dvd_of_dvd_pow ha2
      obtain ⟨a', rfl⟩ := hpa
      obtain ⟨b', rfl⟩ := hpb
      have hNfac : N = p ^ 2 * (a' ^ 2 + m * b' ^ 2) := by rw [hN]; ring
      have hN'0 : a' ^ 2 + m * b' ^ 2 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hNfac
        exact hN0 hNfac
      have hplt : 2 ≤ p := hp.out.two_le
      have hlt : a' ^ 2 + m * b' ^ 2 < N := by
        have h1 : 0 < a' ^ 2 + m * b' ^ 2 := Nat.pos_of_ne_zero hN'0
        have hp4 : 4 ≤ p ^ 2 := by nlinarith
        nlinarith [hNfac, h1, hp4]
      have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.out.pos.ne'
      have hval : padicValNat p N
          = 2 + padicValNat p (a' ^ 2 + m * b' ^ 2) := by
        rw [hNfac, padicValNat.mul hp2 hN'0, padicValNat.prime_pow]
      rw [hval]
      exact Even.add ⟨1, rfl⟩ (IH _ hlt a' b' rfl hN'0)
    · rw [padicValNat.eq_zero_of_not_dvd hpN]
      exact Even.zero

theorem core_of_minkowski_point
    {m : ℕ} (hm : 0 < m) (hsf : Squarefree m)
    {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    {δ c b h' t : ℤ} (hδ : δ = 1 ∨ δ = 2) (hcδ : c = δ * q)
    (hch : c * h' = b ^ 2 + (m : ℤ))
    (hmt : (m : ℤ) ∣ c * t ^ 2 + 1)
    (hcm : IsCoprime c (m : ℤ))
    (hC1 : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ 2 → IsSquare ((-c : ℤ) : ZMod p))
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : formQ (m : ℤ) c b h' t x y z < 2 * m) :
    ThreeSquares.IsSum3Sq (m : ℤ) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.pos
  have hc : 0 < c := by
    rcases hδ with h1 | h1 <;> rw [hcδ, h1] <;> linarith
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hQm := formQ_eq_m hc hmZ hch hmt hcm hne hlt
  have hcpsi := c_mul_formPsi hch x y
  have hv0 : 0 ≤ formPsi c b h' x y := formPsi_nonneg hc hmZ hch x y
  set v : ℤ := formPsi c b h' x y with hvd
  set R₁ : ℤ := formR (m : ℤ) c b t x y z with hRd
  have hv : R₁ ^ 2 + v = (m : ℤ) := by rw [hRd, hvd]; exact hQm
  have hVv : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg hv0
  have h2sq : ∃ X Y : ℕ, v.toNat = X ^ 2 + Y ^ 2 := by
    rw [Nat.eq_sq_add_sq_iff]
    intro p hpmem hp43
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    have : Fact p.Prime := ⟨hpp⟩
    have hpV : p ∣ v.toNat := Nat.dvd_of_mem_primeFactors hpmem
    have hV0 : v.toNat ≠ 0 := (Nat.mem_primeFactors.mp hpmem).2.2
    have hp2 : p ≠ 2 := by omega
    have hpq : p ≠ q := by intro h; rw [h] at hp43; omega
    have hppZ : Prime ((p : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hpp
    have hpvZ : ((p : ℕ) : ℤ) ∣ v := by
      have h := Int.natCast_dvd_natCast.mpr hpV
      rwa [hVv] at h
    have hpc : ¬ ((p : ℕ) : ℤ) ∣ c := by
      rw [hcδ]
      intro hdvd
      rcases hppZ.dvd_mul.mp hdvd with hdδ | hdq
      · rcases hδ with h1 | h1 <;> rw [h1] at hdδ
        · exact hppZ.not_isUnit (isUnit_of_dvd_one hdδ)
        · have h2' : p ∣ 2 := by exact_mod_cast hdδ
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h2')
      · have hq' : p ∣ q := by exact_mod_cast hdq
        exact hpq ((Nat.prime_dvd_prime_iff_eq hpp hq).mp hq')
    have hpcZ : ((c : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      exact hpc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
    by_cases hpm : p ∣ m
    · -- impossible branch
      exfalso
      have hpmZ : ((p : ℕ) : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hpm
      have hpR : ((p : ℕ) : ℤ) ∣ R₁ := by
        refine hppZ.dvd_of_dvd_pow (n := 2) ?_
        have hRe : R₁ ^ 2 = (m : ℤ) - v := by rw [← hv]; ring
        rw [hRe]
        exact dvd_sub hpmZ hpvZ
      have hpA : ((p : ℕ) : ℤ) ∣ (c * x + b * y) := by
        refine hppZ.dvd_of_dvd_pow (n := 2) ?_
        have hAe : (c * x + b * y) ^ 2 = c * v - (m : ℤ) * y ^ 2 := by
          rw [hvd, hcpsi]; ring
        rw [hAe]
        exact dvd_sub (Dvd.dvd.mul_left hpvZ c) (Dvd.dvd.mul_right hpmZ (y ^ 2))
      obtain ⟨m₁, hm₁⟩ := hpm
      have hpm₁ : ¬ p ∣ m₁ := by
        rintro ⟨k, hk⟩
        have hu := Nat.isUnit_iff.mp (hsf p ⟨k, by rw [hm₁, hk]; ring⟩)
        have h2le := hpp.two_le
        omega
      obtain ⟨R', hR'⟩ := hpR
      obtain ⟨A', hA'⟩ := hpA
      have hmZcast : (m : ℤ) = ((p : ℕ) : ℤ) * ((m₁ : ℕ) : ℤ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hm₁
      have hpne : ((p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
      have hcancel : (c - y ^ 2) * ((m₁ : ℕ) : ℤ)
          = ((p : ℕ) : ℤ) * (c * R' ^ 2 + A' ^ 2) := by
        refine mul_left_cancel₀ hpne ?_
        linear_combination (-c) * hv + hcpsi + (c * (R₁ + ((p : ℕ) : ℤ) * R')) * hR'
          + ((c * x + b * y) + ((p : ℕ) : ℤ) * A') * hA'
          + (-(c - y ^ 2)) * hmZcast
      have hdvd2 : ((p : ℕ) : ℤ) ∣ (c - y ^ 2) := by
        rcases hppZ.dvd_mul.mp ⟨c * R' ^ 2 + A' ^ 2, hcancel⟩ with h | h
        · exact h
        · exact absurd (Int.natCast_dvd_natCast.mp h) hpm₁
      have hsqc : IsSquare ((c : ℤ) : ZMod p) := by
        have h0 : ((c - y ^ 2 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd2
        push_cast at h0
        exact ⟨((y : ℤ) : ZMod p), by linear_combination h0⟩
      have hsqnc : IsSquare ((-c : ℤ) : ZMod p) := hC1 p hpp ⟨m₁, hm₁⟩ hp2
      have hsqneg : IsSquare (-1 : ZMod p) := by
        have hmul := hsqnc.mul hsqc.inv
        have he : ((-c : ℤ) : ZMod p) * ((c : ℤ) : ZMod p)⁻¹ = -1 := by
          push_cast
          field_simp
        rwa [he] at hmul
      rw [ZMod.exists_sq_eq_neg_one_iff] at hsqneg
      exact hsqneg hp43
    · -- descent branch
      have hmp0 : ((m : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        exact hpm ((CharP.cast_eq_zero_iff (ZMod p) p m).mp h0)
      have hnsm : ¬ IsSquare (-((m : ℕ)) : ZMod p) := by
        intro hsq
        have hsqm : IsSquare ((m : ℕ) : ZMod p) := by
          have hveq : ((v : ℤ) : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpvZ
          have hcast := congrArg (fun w : ℤ => (w : ZMod p)) hv
          push_cast at hcast
          rw [hveq] at hcast  -- placeholder; fixed below if needed
          exact ⟨((R₁ : ℤ) : ZMod p), by linear_combination -hcast⟩
        have hone : IsSquare (-1 : ZMod p) := by
          have hmul := hsq.mul hsqm.inv
          have he : (-((m : ℕ)) : ZMod p) * ((m : ℕ) : ZMod p)⁻¹ = -1 := by
            field_simp
          rwa [he] at hmul
        rw [ZMod.exists_sq_eq_neg_one_iff] at hone
        exact hone hp43
      -- ℕ-side equation `c·v = A² + m·y²`
      have hcN : ((c.natAbs : ℕ) : ℤ) = c := Int.natAbs_of_nonneg hc.le
      have hEqN : c.natAbs * v.toNat
          = (c * x + b * y).natAbs ^ 2 + m * y.natAbs ^ 2 := by
        have hcast : ((c.natAbs * v.toNat : ℕ) : ℤ)
            = (((c * x + b * y).natAbs ^ 2 + m * y.natAbs ^ 2 : ℕ) : ℤ) := by
          push_cast
          rw [abs_of_nonneg hc.le, sq_abs, sq_abs, hVv]
          linarith [hcpsi]
        exact_mod_cast hcast
      have hcabs0 : c.natAbs ≠ 0 := by
        intro h0
        rw [Int.natAbs_eq_zero] at h0
        exact hc.ne' h0
      have hprod0 : c.natAbs * v.toNat ≠ 0 := Nat.mul_ne_zero hcabs0 hV0
      have heven := even_padicValNat_of_not_isSquare hnsm
        (c.natAbs * v.toNat) (c * x + b * y).natAbs y.natAbs hEqN hprod0
      have hpcabs : ¬ p ∣ c.natAbs := by
        intro hdvd
        exact hpc (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd))
      rw [padicValNat.mul hcabs0 hV0,
        padicValNat.eq_zero_of_not_dvd hpcabs, zero_add] at heven
      exact heven
  obtain ⟨X, Y, hXY⟩ := h2sq
  refine ⟨R₁, X, Y, ?_⟩
  have hvXY : v = (X : ℤ) ^ 2 + (Y : ℤ) ^ 2 := by
    rw [← hVv]
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hXY
  linarith [hv, hvXY]

theorem exists_prime_delta (m₀ : ℕ) (hm₀ : 0 < m₀) (hodd : ¬ 2 ∣ m₀)
    (δ : ℕ) (hδ : δ = 1 ∨ δ = 2) (r : ℕ) (hr : r = 1 ∨ r = 5) (N₀ : ℕ) :
    ∃ q : ℕ, q.Prime ∧ N₀ < q ∧ q % 8 = r ∧ (m₀ : ℤ) ∣ (δ : ℤ) * q + 1 := by
  have : NeZero m₀ := ⟨hm₀.ne'⟩
  have : NeZero (8 * m₀) := ⟨by positivity⟩
  have h8m : Nat.Coprime 8 m₀ := by
    have h2 : Nat.Coprime 2 m₀ := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have h8 := h2.pow_left 3
    norm_num at h8
    exact h8
  have hδu : IsUnit ((δ : ℕ) : ZMod m₀) := by
    rcases hδ with h1 | h1 <;> subst h1
    · simp
    · rw [Nat.cast_ofNat]
      refine (ZMod.isUnit_iff_coprime 2 m₀).mpr ?_
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
  have hru : IsUnit ((r : ℕ) : ZMod 8) := by
    rcases hr with h1 | h1 <;> subst h1
    · simp
    · exact ⟨⟨5, 5, by decide, by decide⟩, by rfl⟩
  set w : ZMod m₀ := -(((δ : ℕ) : ZMod m₀))⁻¹ with hw
  have hwu : IsUnit w := by
    rw [hw]
    have hmul : (-((((δ : ℕ) : ZMod m₀)))⁻¹) * (-(((δ : ℕ) : ZMod m₀))) = 1 := by
      rw [neg_mul_neg, mul_comm]
      exact ZMod.mul_inv_of_unit _ hδu
    exact ⟨⟨_, _, hmul, by rwa [mul_comm] at hmul⟩, rfl⟩
  set e2 := ZMod.chineseRemainder h8m with he2
  set α : ZMod (8 * m₀) := e2.symm (((r : ℕ) : ZMod 8), w) with hα
  have hunitα : IsUnit α := by
    refine IsUnit.map e2.symm ?_
    rw [Prod.isUnit_iff]
    exact ⟨hru, hwu⟩
  obtain ⟨q, hqgt, hqp, hqeq⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunitα N₀
  have hsplit : ((q : ZMod 8), (q : ZMod m₀)) = (((r : ℕ) : ZMod 8), w) := by
    have h1 : e2 ((q : ℕ) : ZMod (8 * m₀)) = (((r : ℕ) : ZMod 8), w) := by
      rw [hqeq, hα, RingEquiv.apply_symm_apply]
    rw [map_natCast] at h1
    rw [← h1, Prod.ext_iff]
    exact ⟨(Prod.fst_natCast q).symm, (Prod.snd_natCast q).symm⟩
  have hq8 : q % 8 = r := by
    have h1 : (q : ZMod 8) = ((r : ℕ) : ZMod 8) := (Prod.mk.injEq _ _ _ _).mp hsplit |>.1
    have h2 : q % 8 = r % 8 := (ZMod.natCast_eq_natCast_iff' q r 8).mp h1
    rcases hr with h3 | h3 <;> omega
  have hqm₀ : (m₀ : ℤ) ∣ (δ : ℤ) * q + 1 := by
    have h1 : (q : ZMod m₀) = w := (Prod.mk.injEq _ _ _ _).mp hsplit |>.2
    have h2 : (((δ : ℤ) * q + 1 : ℤ) : ZMod m₀) = 0 := by
      push_cast
      rw [h1, hw]
      have := ZMod.mul_inv_of_unit _ hδu
      ring_nf
      ring_nf at this
      linear_combination -this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m₀).mp h2
  exact ⟨q, hqp, hqgt, hq8, hqm₀⟩

open scoped NumberTheorySymbols in

theorem jacobi_chain_odd {m : ℕ} (hm2 : m % 2 = 1)
    {δ q : ℕ} (hq4 : q % 4 = 1) (hqodd : q % 2 = 1)
    (hδcase : (δ = 1 ∧ m % 4 = 1) ∨ (δ = 2 ∧ m % 8 = 3))
    (hres : (m : ℤ) ∣ (δ : ℤ) * q + 1) :
    J((-(m : ℤ)) | q) = 1 := by
  have hoddm : Odd m := Nat.odd_iff.mpr hm2
  have hoddq : Odd q := Nat.odd_iff.mpr hqodd
  have h1 : J((-(m : ℤ)) | q) = J((-1 : ℤ) | q) * J(((m : ℕ) : ℤ) | q) := by
    rw [← jacobiSym.mul_left]
    congr 1
    ring
  have h2 : J((-1 : ℤ) | q) = 1 := by
    rw [jacobiSym.at_neg_one hoddq, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hqodd, hq4]
  have h3 : J(((m : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | m) :=
    (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hoddm).symm
  have hδm : Int.gcd ((δ : ℕ) : ℤ) m = 1 := by
    rcases hδcase with ⟨h6, _⟩ | ⟨h6, _⟩ <;> subst h6
    · simp
    · have hcop : Nat.Coprime 2 m :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      simpa [Int.gcd] using hcop
  have h4 : J(((δ : ℕ) : ℤ) | m) * J(((q : ℕ) : ℤ) | m) = J((-1 : ℤ) | m) := by
    rw [← jacobiSym.mul_left]
    refine jacobiSym.mod_left' ?_
    have hmodeq : (((δ : ℕ) : ℤ) * ((q : ℕ) : ℤ)) ≡ (-1 : ℤ) [ZMOD (m : ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show (((δ : ℕ) : ℤ) * ((q : ℕ) : ℤ)) - (-1) = (δ : ℤ) * q + 1 by ring]
        exact hres))
    exact hmodeq
  have hsq := jacobiSym.sq_one hδm
  have h5 : J(((q : ℕ) : ℤ) | m)
      = J(((δ : ℕ) : ℤ) | m) * J((-1 : ℤ) | m) := by
    calc J(((q : ℕ) : ℤ) | m)
        = J(((δ : ℕ) : ℤ) | m) ^ 2 * J(((q : ℕ) : ℤ) | m) := by rw [hsq, one_mul]
      _ = J(((δ : ℕ) : ℤ) | m)
          * (J(((δ : ℕ) : ℤ) | m) * J(((q : ℕ) : ℤ) | m)) := by ring
      _ = J(((δ : ℕ) : ℤ) | m) * J((-1 : ℤ) | m) := by rw [h4]
  rcases hδcase with ⟨h6, hm4⟩ | ⟨h6, hm8⟩ <;> subst h6
  · have e1 : J(((1 : ℕ) : ℤ) | m) = 1 := by
      norm_num [jacobiSym.one_left]
    have e2 : J((-1 : ℤ) | m) = 1 := by
      rw [jacobiSym.at_neg_one hoddm, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm2, hm4]
    rw [h1, h2, h3, h5, e1, e2]
    norm_num
  · have hm4 : m % 4 = 3 := by omega
    have e1 : J(((2 : ℕ) : ℤ) | m) = -1 := by
      rw [show ((2 : ℕ) : ℤ) = (2 : ℤ) by norm_num,
        jacobiSym.at_two hoddm, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hm2, hm8]
    have e2 : J((-1 : ℤ) | m) = -1 := by
      rw [jacobiSym.at_neg_one hoddm, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm2, hm4]
    rw [h1, h2, h3, h5, e1, e2]
    norm_num

open scoped NumberTheorySymbols in

theorem jacobi_chain_even {m₀ : ℕ} (hm₀2 : m₀ % 2 = 1)
    {q : ℕ} (hqodd : q % 2 = 1) (hq4 : q % 4 = 1)
    (hcase : (m₀ % 4 = 1 ∧ q % 8 = 1) ∨ (m₀ % 4 = 3 ∧ q % 8 = 5))
    (hres : (m₀ : ℤ) ∣ (q : ℤ) + 1) :
    J((-((2 * m₀ : ℕ) : ℤ)) | q) = 1 := by
  have hoddm : Odd m₀ := Nat.odd_iff.mpr hm₀2
  have hoddq : Odd q := Nat.odd_iff.mpr hqodd
  have h1 : J((-((2 * m₀ : ℕ) : ℤ)) | q)
      = J((-1 : ℤ) | q) * (J((2 : ℤ) | q) * J(((m₀ : ℕ) : ℤ) | q)) := by
    rw [← jacobiSym.mul_left, ← jacobiSym.mul_left]
    congr 1
    push_cast
    ring
  have h2 : J((-1 : ℤ) | q) = 1 := by
    rw [jacobiSym.at_neg_one hoddq, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hqodd, hq4]
  have h3 : J(((m₀ : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | m₀) :=
    (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hoddm).symm
  have h4 : J(((q : ℕ) : ℤ) | m₀) = J((-1 : ℤ) | m₀) := by
    refine jacobiSym.mod_left' ?_
    have hmodeq : (((q : ℕ) : ℤ)) ≡ (-1 : ℤ) [ZMOD (m₀ : ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show (((q : ℕ) : ℤ)) - (-1) = (q : ℤ) + 1 by ring]
        exact hres))
    exact hmodeq
  rcases hcase with ⟨hm4, hq8⟩ | ⟨hm4, hq8⟩
  · have e1 : J((2 : ℤ) | q) = 1 := by
      rw [jacobiSym.at_two hoddq, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hqodd, hq8]
    have e2 : J((-1 : ℤ) | m₀) = 1 := by
      rw [jacobiSym.at_neg_one hoddm, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm₀2, hm4]
    rw [h1, h2, h3, h4, e1, e2]
    norm_num
  · have e1 : J((2 : ℤ) | q) = -1 := by
      rw [jacobiSym.at_two hoddq, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hqodd, hq8]
    have e2 : J((-1 : ℤ) | m₀) = -1 := by
      rw [jacobiSym.at_neg_one hoddm, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm₀2, hm4]
    rw [h1, h2, h3, h4, e1, e2]
    norm_num

theorem exists_b_h' {m q : ℕ} [Fact q.Prime] (hqodd : q % 2 = 1)
    {δ : ℕ} (hδ : δ = 1 ∨ δ = 2) (hmδ : δ = 2 → m % 2 = 1)
    (hsq : IsSquare (-((m : ℕ) : ZMod q))) :
    ∃ b h' : ℤ, ((δ : ℤ) * q) * h' = b ^ 2 + (m : ℤ) := by
  obtain ⟨r, hr⟩ := hsq
  have hb₀ : (q : ℤ) ∣ ((r.val : ℤ)) ^ 2 + m := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    push_cast at hr ⊢
    rw [ZMod.natCast_rightInverse r]
    linear_combination -hr
  rcases hδ with h1 | h1 <;> subst h1
  · obtain ⟨h', hh'⟩ := hb₀
    refine ⟨(r.val : ℤ), h', ?_⟩
    push_cast
    linarith [hh']
  · have hm2 := hmδ rfl
    set b : ℤ := if 2 ∣ (r.val : ℤ) then (r.val : ℤ) + q else (r.val : ℤ) with hb
    have hqb : (q : ℤ) ∣ b ^ 2 + m := by
      rw [hb]
      split_ifs with h
      · have hexp : ((r.val : ℤ) + q) ^ 2 + m
            = ((r.val : ℤ) ^ 2 + m) + (q : ℤ) * (2 * r.val + q) := by ring
        rw [hexp]
        exact dvd_add hb₀ (Dvd.intro _ rfl)
      · exact hb₀
    have hbodd : ¬ (2 : ℤ) ∣ b := by
      rw [hb]
      split_ifs with h
      · intro h2
        omega
      · exact h
    have h2b : (2 : ℤ) ∣ b ^ 2 + m := by
      obtain ⟨k, hk⟩ : ∃ k, b = 2 * k + 1 := ⟨(b - 1) / 2, by omega⟩
      obtain ⟨j, hj⟩ : ∃ j, (m : ℤ) = 2 * j + 1 := ⟨((m : ℤ) - 1) / 2, by omega⟩
      exact ⟨2 * k ^ 2 + 2 * k + j + 1, by rw [hk, hj]; ring⟩
    have hcop : IsCoprime (2 : ℤ) (q : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hc : Nat.Coprime 2 q :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      simpa [Int.gcd] using hc
    obtain ⟨h', hh'⟩ := hcop.mul_dvd h2b hqb
    refine ⟨b, h', ?_⟩
    push_cast
    linarith [hh']

theorem exists_ankeny_data {m : ℕ} (hm : 0 < m)
    (hmod : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) :
    ∃ (q : ℕ) (δ c b h' t : ℤ),
      q.Prime ∧ q % 4 = 1 ∧ (δ = 1 ∨ δ = 2) ∧ c = δ * q ∧
      c * h' = b ^ 2 + (m : ℤ) ∧ ((m : ℤ) ∣ c * t ^ 2 + 1) ∧
      IsCoprime c (m : ℤ) ∧
      (∀ p : ℕ, p.Prime → p ∣ m → p ≠ 2 → IsSquare ((-c : ℤ) : ZMod p)) := by
  by_cases hpar : m % 2 = 1
  · -- odd case
    set δN : ℕ := if m % 8 = 3 then 2 else 1 with hδN
    have hδN12 : δN = 1 ∨ δN = 2 := by rw [hδN]; split_ifs <;> simp
    obtain ⟨q, hqp, hqgt, hq8, hres⟩ :=
      exists_prime_delta m hm (by omega) δN hδN12 1 (Or.inl rfl) m
    have : Fact q.Prime := ⟨hqp⟩
    have hq4 : q % 4 = 1 := by omega
    have hqodd : q % 2 = 1 := by omega
    have hδcase : (δN = 1 ∧ m % 4 = 1) ∨ (δN = 2 ∧ m % 8 = 3) := by
      rw [hδN]
      split_ifs with h
      · exact Or.inr ⟨rfl, h⟩
      · exact Or.inl ⟨rfl, by omega⟩
    have hJ := jacobi_chain_odd hpar hq4 hqodd hδcase hres
    have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
      have hs := ZMod.isSquare_of_jacobiSym_eq_one hJ
      push_cast at hs
      exact hs
    obtain ⟨b, h', hch⟩ := exists_b_h' hqodd hδN12 (fun _ => hpar) hsq
    have hqm : Nat.Coprime q m := by
      have hd1 : (Nat.gcd q m : ℤ) ∣ (δN : ℤ) * q + 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q m)) hres
      have hd2 : (Nat.gcd q m : ℤ) ∣ (δN : ℤ) * q :=
        Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q m)) _
      have hd3 : (Nat.gcd q m : ℤ) ∣ 1 := by
        have hsub := dvd_sub hd1 hd2
        simpa using hsub
      have hd4 : (Nat.gcd q m : ℤ) = 1 :=
        Int.eq_one_of_dvd_one (by positivity) hd3
      exact_mod_cast hd4
    have hδm : Nat.Coprime δN m := by
      rcases hδN12 with h1 | h1 <;> rw [h1]
      · exact Nat.coprime_one_left m
      · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    have hcm : IsCoprime ((δN : ℤ) * q) ((m : ℕ) : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hcast : ((δN : ℤ) * q) = (((δN * q : ℕ)) : ℤ) := by push_cast; ring
      rw [hcast, Int.gcd_natCast_natCast]
      exact Nat.Coprime.mul_left hδm hqm
    refine ⟨q, (δN : ℤ), (δN : ℤ) * q, b, h', 1, hqp, hq4, ?_, rfl, hch, ?_, hcm, ?_⟩
    · rcases hδN12 with h1 | h1
      · exact Or.inl (by rw [h1]; norm_num)
      · exact Or.inr (by rw [h1]; norm_num)
    · rw [one_pow, mul_one]
      exact hres
    · intro p hpp hpm hp2
      have hpd : ((p : ℕ) : ℤ) ∣ (δN : ℤ) * q + 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hpm) hres
      have h0 : (((δN : ℤ) * q + 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
      refine ⟨1, ?_⟩
      push_cast at h0 ⊢
      linear_combination -h0
  · -- even case
    have hm₀odd : (m / 2) % 2 = 1 := by omega
    have hm₀pos : 0 < m / 2 := by omega
    have hm2 : m = 2 * (m / 2) := by omega
    set r : ℕ := if m % 8 = 2 then 1 else 5 with hrdef
    have hr15 : r = 1 ∨ r = 5 := by rw [hrdef]; split_ifs <;> simp
    obtain ⟨q, hqp, hqgt, hq8, hres⟩ :=
      exists_prime_delta (m / 2) hm₀pos (by omega) 1 (Or.inl rfl) r hr15 m
    have : Fact q.Prime := ⟨hqp⟩
    have hq4 : q % 4 = 1 := by rcases hr15 with h | h <;> omega
    have hqodd : q % 2 = 1 := by rcases hr15 with h | h <;> omega
    have hres' : ((m / 2 : ℕ) : ℤ) ∣ (q : ℤ) + 1 := by
      have hres2 := hres
      rw [Nat.cast_one, one_mul] at hres2
      exact hres2
    have hcase : ((m / 2) % 4 = 1 ∧ q % 8 = 1) ∨ ((m / 2) % 4 = 3 ∧ q % 8 = 5) := by
      rw [hrdef] at hq8
      split_ifs at hq8 with h
      · exact Or.inl ⟨by omega, hq8⟩
      · exact Or.inr ⟨by omega, hq8⟩
    have hJ := jacobi_chain_even hm₀odd hqodd hq4 hcase hres'
    have hJm : jacobiSym (-(m : ℤ)) q = 1 := by
      have hmcast : ((m : ℕ) : ℤ) = ((2 * (m / 2) : ℕ) : ℤ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hm2
      rw [hmcast]
      exact hJ
    have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
      have hs := ZMod.isSquare_of_jacobiSym_eq_one hJm
      push_cast at hs
      exact hs
    obtain ⟨b, h', hch⟩ :=
      exists_b_h' hqodd (Or.inl rfl) (fun h => absurd h (by norm_num)) hsq
    have hmdvd : (m : ℤ) ∣ (q : ℤ) + 1 := by
      have h2d : (2 : ℤ) ∣ (q : ℤ) + 1 := by omega
      have hcop2 : IsCoprime (2 : ℤ) ((m / 2 : ℕ) : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one,
          show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, Int.gcd_natCast_natCast]
        exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      have hmul := hcop2.mul_dvd h2d hres'
      have hmcast : ((m : ℕ) : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) := by
        push_cast
        omega
      rw [hmcast]
      exact hmul
    have hqm : Nat.Coprime q m := by
      have hd1 : (Nat.gcd q m : ℤ) ∣ (q : ℤ) + 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q m)) hmdvd
      have hd2 : (Nat.gcd q m : ℤ) ∣ (q : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q m)
      have hd3 : (Nat.gcd q m : ℤ) ∣ 1 := by
        have hsub := dvd_sub hd1 hd2
        simpa using hsub
      have hd4 : (Nat.gcd q m : ℤ) = 1 :=
        Int.eq_one_of_dvd_one (by positivity) hd3
      exact_mod_cast hd4
    have hcm : IsCoprime ((1 : ℤ) * q) ((m : ℕ) : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, one_mul, Int.gcd_natCast_natCast]
      exact hqm
    refine ⟨q, 1, (1 : ℤ) * q, b, h', 1, hqp, hq4, Or.inl rfl, rfl, ?_, ?_, hcm, ?_⟩
    · have hch2 := hch
      rw [Nat.cast_one] at hch2
      exact hch2
    · rw [one_pow, mul_one, one_mul]
      exact hmdvd
    · intro p hpp hpm hp2
      have hpm₀ : p ∣ m / 2 := by
        rcases (Nat.Prime.dvd_mul hpp).mp (hm2 ▸ hpm) with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h) hp2
        · exact h
      have hpd : ((p : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hpm₀) hres'
      have h0 : (((q : ℤ) + 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
      refine ⟨1, ?_⟩
      push_cast at h0 ⊢
      linear_combination -h0

def MinkowskiPoint : Prop :=
  ∀ m c b h' t : ℤ, 0 < m → 0 < c → c * h' = b ^ 2 + m →
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧ formQ m c b h' t x y z < 2 * m

theorem isSum3Sq_of_minkowskiPoint (W3 : MinkowskiPoint) :
    ∀ n : ℕ, 0 < n → (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) →
      ThreeSquares.IsSum3Sq (n : ℤ) := by
  refine ThreeSquares.isSum3Sq_of_core ?_
  intro m hsf hmod
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
  obtain ⟨q, δ, c, b, h', t, hqp, hq4, hδ, hcδ, hch, hmt, hcm, hC1⟩ :=
    exists_ankeny_data hm hmod
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hqp.pos
  have hc : 0 < c := by
    rcases hδ with h1 | h1 <;> rw [hcδ, h1] <;> linarith
  obtain ⟨x, y, z, hne, hlt⟩ :=
    W3 ((m : ℕ) : ℤ) c b h' t (by exact_mod_cast hm) hc hch
  exact core_of_minkowski_point hm hsf hqp hq4 hδ hcδ hch hmt hcm hC1 hne hlt
end Ankeny

open Matrix
namespace Ankeny


private lemma gamma_five_half : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
  rw [Real.Gamma_add_one (by norm_num), show ((3 : ℝ) / 2) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

private lemma sqrt_pi_pos : 0 < Real.sqrt Real.pi :=
  Real.sqrt_pos.mpr Real.pi_pos

private lemma volume_const_gt {m : ℝ} (hm : 0 < m) :
    8 * (m * Real.sqrt m)
      < Real.sqrt (2 * m) ^ 3
        * (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1)) := by
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsπ := sqrt_pi_pos
  have h2m : Real.sqrt (2 * m) = Real.sqrt 2 * Real.sqrt m :=
    Real.sqrt_mul (by norm_num) m
  have hmm : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm.le
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hππ : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hπ3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hs21 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hgam : Real.sqrt Real.pi ^ 3 / (3 / 4 * Real.sqrt Real.pi)
      = 4 / 3 * Real.pi := by
    rw [div_eq_iff (by positivity)]
    linear_combination Real.sqrt Real.pi * hππ
  have hcube : (Real.sqrt 2 * Real.sqrt m) ^ 3
      = 2 * Real.sqrt 2 * (m * Real.sqrt m) := by
    linear_combination (Real.sqrt 2 * Real.sqrt m ^ 3) * h22
      + (2 * Real.sqrt 2 * Real.sqrt m) * hmm
  rw [gamma_five_half, h2m, hgam, hcube,
    show 2 * Real.sqrt 2 * (m * Real.sqrt m) * (4 / 3 * Real.pi)
      = 2 * Real.sqrt 2 * (4 / 3 * Real.pi) * (m * Real.sqrt m) by ring]
  refine mul_lt_mul_of_pos_right ?_ (mul_pos hm hsm)
  nlinarith [hπ3, hs21, hs2]

private noncomputable def matM (m c b t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![t * c, t * b, m;
     Real.sqrt c, b / Real.sqrt c, 0;
     0, Real.sqrt (m / c), 0]

private lemma matM_entries (m c b t : ℝ) (w : Fin 3 → ℝ) :
    (matM m c b t).mulVec w 0 = t * c * w 0 + t * b * w 1 + m * w 2
    ∧ (matM m c b t).mulVec w 1
        = Real.sqrt c * w 0 + b / Real.sqrt c * w 1
    ∧ (matM m c b t).mulVec w 2 = Real.sqrt (m / c) * w 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [matM, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma matM_det {m c b t : ℝ} (hc : 0 < c) :
    (matM m c b t).det = m * Real.sqrt m := by
  have h1 : Real.sqrt c * Real.sqrt (m / c) = Real.sqrt m := by
    rw [← Real.sqrt_mul hc.le, mul_div_cancel₀ _ hc.ne']
  rw [matM, Matrix.det_fin_three]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_fin_const,
    Matrix.cons_val_fin_one, Matrix.of_apply]
  linear_combination m * h1

private lemma matM_normsq {m c b h' t : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hch : c * h' = b ^ 2 + m) (w : Fin 3 → ℝ) :
    ((matM m c b t).mulVec w 0) ^ 2 + ((matM m c b t).mulVec w 1) ^ 2
      + ((matM m c b t).mulVec w 2) ^ 2
      = (t * (c * w 0 + b * w 1) + m * w 2) ^ 2
        + (c * w 0 ^ 2 + 2 * b * w 0 * w 1 + h' * w 1 ^ 2) := by
  obtain ⟨e0, e1, e2⟩ := matM_entries m c b t w
  rw [e0, e1, e2]
  set sc : ℝ := Real.sqrt c with hscdef
  set u : ℝ := Real.sqrt (m / c) with hudef
  have hscpos : 0 < sc := Real.sqrt_pos.mpr hc
  have hscne : sc ≠ 0 := hscpos.ne'
  have hsc : sc * sc = c := Real.mul_self_sqrt hc.le
  have hu : u * u * c = m := by
    rw [hudef, Real.mul_self_sqrt (by positivity)]
    exact div_mul_cancel₀ m hc.ne'
  have hbs : b / sc = b * sc / c := by
    rw [div_eq_div_iff hscne hc.ne']
    linear_combination (-b) * hsc
  rw [hbs]
  field_simp
  ring_nf
  linear_combination (w 1 ^ 2 * c) * hu + ((c * w 0 + b * w 1) ^ 2) * hsc
    + (-(c * w 1 ^ 2)) * hch

open MeasureTheory in

private theorem exists_int_point {m c b h' t : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hch : c * h' = b ^ 2 + m) :
    ∃ n : Fin 3 → ℤ, ¬(n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0) ∧
      (t * (c * (n 0 : ℝ) + b * (n 1 : ℝ)) + m * (n 2 : ℝ)) ^ 2
        + (c * (n 0 : ℝ) ^ 2 + 2 * b * (n 0 : ℝ) * (n 1 : ℝ)
            + h' * (n 1 : ℝ) ^ 2) < 2 * m := by
  classical
  have hsqm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have h2m : (0 : ℝ) < 2 * m := by linarith
  have hrpos : (0 : ℝ) < Real.sqrt (2 * m) := Real.sqrt_pos.mpr h2m
  have hdet : LinearMap.det (Matrix.toLin' (matM m c b t)) = m * Real.sqrt m := by
    rw [LinearMap.det_toLin']
    exact matM_det hc
  have hdetpos : (0 : ℝ) < m * Real.sqrt m := mul_pos hm hsqm
  have hdetne : LinearMap.det (Matrix.toLin' (matM m c b t)) ≠ 0 := by
    rw [hdet]
    exact hdetpos.ne'
  have hs₀ball : {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2 * m}
      = (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
          Metric.ball 0 (Real.sqrt (2 * m)) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    rw [EuclideanSpace.norm_eq]
    have hcoords : ∀ i : Fin 3,
        ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3)) i‖ = |v i| := fun i => rfl
    simp only [hcoords, Fin.sum_univ_three, sq_abs]
    rw [Real.sqrt_lt_sqrt_iff (by positivity)]
  have hs₀vol : volume {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2 * m}
      = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt (2 * m))) := by
    rw [hs₀ball]
    exact (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      measurableSet_ball.nullMeasurableSet
  have hs₀conv : Convex ℝ {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2 * m} := by
    rw [hs₀ball]
    exact Convex.linear_preimage
      (f := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap)
      (convex_ball 0 _)
  set S : Set (Fin 3 → ℝ) :=
    ⇑(Matrix.toLin' (matM m c b t)) ⁻¹'
      {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2 * m} with hSdef
  have hSconv : Convex ℝ S :=
    Convex.linear_preimage hs₀conv (Matrix.toLin' (matM m c b t))
  have hSsymm : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    simp only [hSdef, Set.mem_preimage, map_neg, Set.mem_ofPred_eq, Pi.neg_apply,
      neg_sq] at hx ⊢
    exact hx
  have hSvol : volume S
      = ENNReal.ofReal ((m * Real.sqrt m)⁻¹)
        * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt (2 * m))) := by
    rw [hSdef, Measure.addHaar_preimage_linearMap volume hdetne, hdet,
      hs₀vol, abs_of_pos (inv_pos.mpr hdetpos)]
  have hfund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) volume
  have hvolF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have hone : (Matrix.of ⇑(Pi.basisFun ℝ (Fin 3)))
        = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j
      simp [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [hone, Matrix.det_one]
    simp
  have hballvol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3))
        (Real.sqrt (2 * m)))
      = ENNReal.ofReal (Real.sqrt (2 * m) ^ 3
          * (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1))) := by
    rw [EuclideanSpace.volume_ball]
    rw [← ENNReal.ofReal_pow hrpos.le, ← ENNReal.ofReal_mul (by positivity)]
    norm_num [Fintype.card_fin]
  have hineq : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3)))
      * 2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume S := by
    rw [hvolF, one_mul, hSvol, hballvol, ← ENNReal.ofReal_mul (by positivity)]
    have hrank : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by
      simp
    rw [hrank, show ((2 : ENNReal) ^ 3) = ENNReal.ofReal 8 by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ENNReal.ofReal_pow (by norm_num)]
      norm_num]
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have hkey := volume_const_gt hm
    rw [lt_inv_mul_iff₀ hdetpos]
    linarith
  have : Countable
      ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))).toAddSubgroup :=
    (inferInstance :
      Countable ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))))
  obtain ⟨x, hx0, hxS⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hfund hSsymm hSconv hineq
  have hxmem : (x : Fin 3 → ℝ)
      ∈ Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3))) := by
    have := x.2
    rwa [Submodule.mem_toAddSubgroup] at this
  obtain ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hxmem
  have hxfun : ∀ j, (x : Fin 3 → ℝ) j = (n j : ℝ) := by
    intro j
    rw [← hn]
    simp [Pi.basisFun_apply, Pi.single_apply, zsmul_eq_mul]
  refine ⟨n, ?_, ?_⟩
  · rintro ⟨h0, h1, h2⟩
    apply hx0
    have hcoe : (x : Fin 3 → ℝ) = 0 := by
      funext j
      rw [hxfun j]
      fin_cases j <;> simp [h0, h1, h2]
    exact (ZeroMemClass.coe_eq_zero).mp hcoe
  · have hxS' := hxS
    rw [hSdef, Set.mem_preimage, Matrix.toLin'_apply, Set.mem_ofPred_eq] at hxS'
    rw [matM_normsq hm hc hch] at hxS'
    rw [hxfun 0, hxfun 1, hxfun 2] at hxS'
    exact hxS'

theorem minkowskiPoint_holds : MinkowskiPoint := by
  intro m c b h' t hm hc hch
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hchR : (c : ℝ) * (h' : ℝ) = (b : ℝ) ^ 2 + (m : ℝ) := by exact_mod_cast hch
  obtain ⟨n, hn0, hnlt⟩ := exists_int_point (t := (t : ℝ)) hmR hcR hchR
  refine ⟨n 0, n 1, n 2, hn0, ?_⟩
  have hcast : ((formQ m c b h' t (n 0) (n 1) (n 2) : ℤ) : ℝ)
      < (((2 : ℤ) * m : ℤ) : ℝ) := by
    unfold formQ formR formPsi
    push_cast
    ring_nf
    ring_nf at hnlt
    linarith
  exact_mod_cast hcast

theorem sum_three_squares (n : ℕ) (hn : 0 < n)
    (hform : ∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) :=
  isSum3Sq_of_minkowskiPoint minkowskiPoint_holds n hn hform
end Ankeny
end AnkenySec


section Quaternions
open scoped Quaternion

def qCastAux {r : ℕ} (q : Quaternion ℤ) : Quaternion (ZMod r) :=
  ⟨q.re, q.imI, q.imJ, q.imK⟩

def qCast {r : ℕ} : Quaternion ℤ →+* Quaternion (ZMod r) where
  toFun := qCastAux
  map_one' := by
    apply Quaternion.ext
    · exact Int.cast_one
    · exact Int.cast_zero
    · exact Int.cast_zero
    · exact Int.cast_zero
  map_mul' a b := by
    apply Quaternion.ext
    · rw [Quaternion.re_mul]
      change ((a * b).re : ZMod r) =
        (a.re : ZMod r) * b.re - (a.imI : ZMod r) * b.imI -
        (a.imJ : ZMod r) * b.imJ - (a.imK : ZMod r) * b.imK
      rw [Quaternion.re_mul]; push_cast; ring
    · rw [Quaternion.imI_mul]
      change ((a * b).imI : ZMod r) =
        (a.re : ZMod r) * b.imI + (a.imI : ZMod r) * b.re +
        (a.imJ : ZMod r) * b.imK - (a.imK : ZMod r) * b.imJ
      rw [Quaternion.imI_mul]; push_cast; ring
    · rw [Quaternion.imJ_mul]
      change ((a * b).imJ : ZMod r) =
        (a.re : ZMod r) * b.imJ - (a.imI : ZMod r) * b.imK +
        (a.imJ : ZMod r) * b.re + (a.imK : ZMod r) * b.imI
      rw [Quaternion.imJ_mul]; push_cast; ring
    · rw [Quaternion.imK_mul]
      change ((a * b).imK : ZMod r) =
        (a.re : ZMod r) * b.imK + (a.imI : ZMod r) * b.imJ -
        (a.imJ : ZMod r) * b.imI + (a.imK : ZMod r) * b.re
      rw [Quaternion.imK_mul]; push_cast; ring
  map_zero' := by
    apply Quaternion.ext <;> exact Int.cast_zero
  map_add' a b := by
    apply Quaternion.ext <;> exact Int.cast_add _ _

@[simp] lemma qCast_re {r : ℕ} (q : Quaternion ℤ) : (qCast (r := r) q).re = q.re := rfl
@[simp] lemma qCast_imI {r : ℕ} (q : Quaternion ℤ) : (qCast (r := r) q).imI = q.imI := rfl
@[simp] lemma qCast_imJ {r : ℕ} (q : Quaternion ℤ) : (qCast (r := r) q).imJ = q.imJ := rfl
@[simp] lemma qCast_imK {r : ℕ} (q : Quaternion ℤ) : (qCast (r := r) q).imK = q.imK := rfl

lemma qCast_star {r : ℕ} (q : Quaternion ℤ) : qCast (r := r) (star q) = star (qCast q) := by
  apply Quaternion.ext <;> simp

lemma normSq_qCast {r : ℕ} (q : Quaternion ℤ) :
    Quaternion.normSq (qCast (r := r) q) = ((Quaternion.normSq q : ℤ) : ZMod r) := by
  simp only [Quaternion.normSq_def', qCast_re, qCast_imI, qCast_imJ, qCast_imK]
  push_cast
  ring

def toMat {r : ℕ} (ir : ZMod r) (hir : ir ^ 2 = -1) :
    Quaternion (ZMod r) →+* Matrix (Fin 2) (Fin 2) (ZMod r) where
  toFun q := !![q.re + q.imI * ir, q.imJ + q.imK * ir;
                 -q.imJ + q.imK * ir, q.re - q.imI * ir]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    have hir1 : ir ^ 2 + 1 = 0 := by rw [hir]; ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Quaternion.re_mul, Quaternion.imI_mul,
        Quaternion.imJ_mul, Quaternion.imK_mul]
    · linear_combination -(a.imI * b.imI + a.imK * b.imK) * hir1
    · linear_combination -(a.imI * b.imK - a.imK * b.imI) * hir1
    · linear_combination -(a.imK * b.imI - a.imI * b.imK) * hir1
    · linear_combination -(a.imK * b.imK + a.imI * b.imI) * hir1
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' a b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

lemma toMat_injective {r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (ir : ZMod r) (hir : ir ^ 2 = -1) :
    Function.Injective (toMat ir hir) := by
  have h2 : (2 : ZMod r) ≠ 0 := by
    intro h
    have hd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h
    have hprime : r.Prime := Fact.out
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp hd)
  have hir0 : ir ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hir
    exact zero_ne_one (by simpa using hir.symm : (0 : ZMod r) = 1)
  intro a b hab
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod r) => M 0 0) hab
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod r) => M 0 1) hab
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod r) => M 1 0) hab
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod r) => M 1 1) hab
  simp [toMat] at h00 h01 h10 h11
  have hre : 2 * (a.re - b.re) = 0 := by linear_combination h00 + h11
  have himI : 2 * ir * (a.imI - b.imI) = 0 := by linear_combination h00 - h11
  have himJ : 2 * (a.imJ - b.imJ) = 0 := by linear_combination h01 - h10
  have himK : 2 * ir * (a.imK - b.imK) = 0 := by linear_combination h01 + h10
  have h2ir : 2 * ir ≠ 0 := mul_ne_zero h2 hir0
  apply Quaternion.ext
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hre).resolve_left h2)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp himI).resolve_left h2ir)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp himJ).resolve_left h2)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp himK).resolve_left h2ir)

lemma trace_toMat {r : ℕ} (ir : ZMod r) (hir : ir ^ 2 = -1) (q : Quaternion (ZMod r)) :
    Matrix.trace (toMat ir hir q) = 2 * q.re := by
  simp [Matrix.trace, Fin.sum_univ_two, toMat]
  ring

lemma det_toMat {r : ℕ} (ir : ZMod r) (hir : ir ^ 2 = -1) (q : Quaternion (ZMod r)) :
    (toMat ir hir q).det = Quaternion.normSq q := by
  have hir1 : ir ^ 2 + 1 = 0 := by rw [hir]; ring
  rw [Matrix.det_fin_two]
  simp [toMat, Quaternion.normSq_def']
  linear_combination -(q.imI ^ 2 + q.imK ^ 2) * hir1

lemma commute_im_iff {r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (a b : Quaternion (ZMod r)) :
    a * b = b * a ↔
      a.imI * b.imJ = a.imJ * b.imI ∧
      a.imJ * b.imK = a.imK * b.imJ ∧
      a.imK * b.imI = a.imI * b.imK := by
  have h2 : (2 : ZMod r) ≠ 0 := by
    intro h
    have hd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h
    have hprime : r.Prime := Fact.out
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp hd)
  constructor
  · intro h
    have hi := congrArg QuaternionAlgebra.imI h
    have hj := congrArg QuaternionAlgebra.imJ h
    have hk := congrArg QuaternionAlgebra.imK h
    simp only [Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at hi hj hk
    have h1 : 2 * (a.imJ * b.imK - a.imK * b.imJ) = 0 := by linear_combination hi
    have h2' : 2 * (a.imK * b.imI - a.imI * b.imK) = 0 := by linear_combination hj
    have h3 : 2 * (a.imI * b.imJ - a.imJ * b.imI) = 0 := by linear_combination hk
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left h2),
           sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left h2),
           sub_eq_zero.mp ((mul_eq_zero.mp h2').resolve_left h2)⟩
  · rintro ⟨h1, h2', h3⟩
    apply Quaternion.ext <;>
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    · ring
    · linear_combination 2 * h2'
    · linear_combination 2 * h3
    · linear_combination 2 * h1

lemma im_proportional_of_commute {F : Type*} [CommRing F] {a b : Quaternion F}
    (h1 : a.imI * b.imJ = a.imJ * b.imI)
    (h2 : a.imJ * b.imK = a.imK * b.imJ)
    (h3 : a.imK * b.imI = a.imI * b.imK) :
    let s₀ := a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2
    let d := a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK
    s₀ * b.imI = d * a.imI ∧ s₀ * b.imJ = d * a.imJ ∧ s₀ * b.imK = d * a.imK := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -a.imJ * h1 + a.imK * h3
  · linear_combination a.imI * h1 - a.imK * h2
  · linear_combination a.imJ * h2 - a.imI * h3

end Quaternions

section SL2Card

noncomputable def sl2Equiv (r : ℕ) [Fact r.Prime] :
    Matrix.SpecialLinearGroup (Fin 2) (ZMod r) ≃
      {v : ZMod r × ZMod r // v ≠ (0, 0)} × ZMod r where
  toFun A :=
    (⟨(A 0 0, A 1 0), by
      intro h
      have hdet := A.det_coe
      rw [Matrix.det_fin_two] at hdet
      simp only [Prod.ext_iff] at h
      rw [h.1, h.2] at hdet
      simp at hdet⟩,
     if A 0 0 = 0 then A 1 1 else A 0 1)
  invFun p :=
    let a := p.1.1.1
    let c := p.1.1.2
    let t := p.2
    if ha : a = 0 then
      have hc : c ≠ 0 := by
        intro hc0
        exact p.1.2 (Prod.ext ha hc0)
      ⟨!![0, -c⁻¹; c, t], by
        rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        rw [zero_mul, zero_sub, neg_mul, neg_neg, inv_mul_cancel₀ hc]⟩
    else
      ⟨!![a, t; c, (1 + t * c) * a⁻¹], by
        rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        field_simp
        ring⟩
  left_inv A := by
    apply Matrix.SpecialLinearGroup.ext
    have hdet := A.det_coe
    rw [Matrix.det_fin_two] at hdet
    by_cases ha : A 0 0 = 0
    · have hc : A 1 0 ≠ 0 := by
        intro hc0
        rw [ha, hc0] at hdet
        simp at hdet
      have h01 : A 0 1 = -(A 1 0)⁻¹ := by
        rw [ha, zero_mul, zero_sub] at hdet
        have h1 : A 0 1 * A 1 0 = -1 := by linear_combination -hdet
        field_simp
        linear_combination h1
      intro i j
      simp only [ha, ↓reduceDIte]
      fin_cases i <;> fin_cases j <;> simp [ha, h01]
    · have h11 : A 1 1 = (1 + A 0 1 * A 1 0) * (A 0 0)⁻¹ := by
        field_simp
        linear_combination hdet
      intro i j
      simp only [ha, ↓reduceDIte]
      fin_cases i <;> fin_cases j <;> simp [h11]
  right_inv p := by
    rcases p with ⟨⟨⟨a, c⟩, hne⟩, t⟩
    by_cases ha : a = 0
    · simp [ha]
    · simp [ha]

lemma card_sl2 (r : ℕ) [Fact r.Prime] :
    Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) = (r ^ 2 - 1) * r := by
  rw [Fintype.card_congr (sl2Equiv r), Fintype.card_prod, ZMod.card]
  have hc : Fintype.card {v : ZMod r × ZMod r // v ≠ (0, 0)} = r ^ 2 - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, ZMod.card, ← sq]
    have h1 : Fintype.card {v : ZMod r × ZMod r // v = (0, 0)} = 1 :=
      Fintype.card_unique
    rw [h1]
  rw [hc]

lemma not_five_dvd_card_sl2 {r : ℕ} [Fact r.Prime] (hr40 : r % 40 = 13) :
    ¬ 5 ∣ Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) := by
  rw [card_sl2 r]
  have hr1 : 1 ≤ r := by omega
  have hr5 : r % 5 = 3 := by omega
  have hr2 : 1 ≤ r ^ 2 := Nat.one_le_pow 2 r hr1
  intro h
  have hmod : ((r ^ 2 - 1) * r) % 5 = 0 := Nat.mod_eq_zero_of_dvd h
  have hsq : r ^ 2 % 5 = 4 := by
    rw [Nat.pow_mod, hr5]
  have hsub : (r ^ 2 - 1) % 5 = 3 := by
    have : r ^ 2 = 5 * (r ^ 2 / 5) + 4 := by omega
    omega
  rw [Nat.mul_mod, hsub, hr5] at hmod
  norm_num at hmod

end SL2Card

section GroupSL2

open scoped Quaternion

lemma neg_one_ne_one_zmod {r : ℕ} (hr5 : 5 ≤ r) : (-1 : ZMod r) ≠ 1 := by
  intro h
  have h2 : (2 : ZMod r) = 0 := by linear_combination -h
  have hd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h2
  have hle : r ≤ 2 := Nat.le_of_dvd (by decide) hd
  omega

lemma two_ne_zero_zmod {r : ℕ} (hr5 : 5 ≤ r) : (2 : ZMod r) ≠ 0 := by
  intro h
  have hd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h
  have hle : r ≤ 2 := Nat.le_of_dvd (by decide) hd
  omega

lemma cayley_hamilton_sl2 {r : ℕ} (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
    let M : Matrix (Fin 2) (Fin 2) (ZMod r) := A
    M ^ 2 - Matrix.trace M • (M : Matrix (Fin 2) (Fin 2) (ZMod r)) + 1 = 0 := by
  intro M
  have hdet : M.det = 1 := A.det_coe
  rw [Matrix.det_fin_two] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M, sq, Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two]
  · linear_combination -hdet
  · ring
  · ring
  · linear_combination -hdet

lemma orderOf_eq_prime_of_trace_two {r : ℕ} [Fact r.Prime] (hr5 : 5 ≤ r)
    (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) (hAne : A ≠ 1)
    (htr : Matrix.trace (A : Matrix (Fin 2) (Fin 2) (ZMod r)) = 2) :
    orderOf A = r := by
  let M : Matrix (Fin 2) (Fin 2) (ZMod r) := A
  let N : Matrix (Fin 2) (Fin 2) (ZMod r) := M - 1
  have hN2 : N ^ 2 = 0 := by
    have hch := cayley_hamilton_sl2 A
    change M ^ 2 - Matrix.trace M • M + 1 = 0 at hch
    rw [htr] at hch
    calc N ^ 2 = M ^ 2 - (2 : ZMod r) • M + 1 := by
          simp only [N, sq, sub_mul, mul_sub, one_mul, mul_one, two_smul]
          abel
      _ = 0 := hch
  have hNk : ∀ k ≥ 2, N ^ k = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pow_add, hN2, mul_zero]
  have hMr : M ^ r = 1 := by
    have hM : M = 1 + N := by simp [N]
    rw [hM, (Commute.one_left N).add_pow]
    have hprime : r.Prime := Fact.out
    have hsplit : Finset.sum (Finset.range (r + 1))
        (fun m => (1 : Matrix (Fin 2) (Fin 2) (ZMod r)) ^ m * N ^ (r - m) *
          (r.choose m : Matrix (Fin 2) (Fin 2) (ZMod r))) =
        (1 : Matrix (Fin 2) (Fin 2) (ZMod r)) ^ r * N ^ 0 *
          (r.choose r : Matrix (Fin 2) (Fin 2) (ZMod r)) +
        (1 : Matrix (Fin 2) (Fin 2) (ZMod r)) ^ (r - 1) * N ^ 1 *
          (r.choose (r - 1) : Matrix (Fin 2) (Fin 2) (ZMod r)) +
        Finset.sum (Finset.range (r - 1))
          (fun m => (1 : Matrix (Fin 2) (Fin 2) (ZMod r)) ^ m * N ^ (r - m) *
            (r.choose m : Matrix (Fin 2) (Fin 2) (ZMod r))) := by
      have hr1 : 1 ≤ r := hprime.one_le
      have hsum_split : ∀ (n : ℕ) (hn : 1 ≤ n) (f : ℕ → Matrix (Fin 2) (Fin 2) (ZMod r)),
          Finset.sum (Finset.range n) f = Finset.sum (Finset.range (n - 1)) f + f (n - 1) := by
        intro n hn f
        cases n with
        | zero => omega
        | succ k => simp [Finset.sum_range_succ]
      rw [Finset.sum_range_succ, hsum_split r hr1]
      simp only [Nat.sub_self, Nat.sub_sub_self hr1]
      abel
    have hrest : Finset.sum (Finset.range (r - 1))
        (fun m => (1 : Matrix (Fin 2) (Fin 2) (ZMod r)) ^ m * N ^ (r - m) *
          (r.choose m : Matrix (Fin 2) (Fin 2) (ZMod r))) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hlt : m < r - 1 := Finset.mem_range.mp hm
      have hge2 : 2 ≤ r - m := by omega
      rw [hNk (r - m) hge2, mul_zero, zero_mul]
    have hchoose : (r.choose (r - 1) : Matrix (Fin 2) (Fin 2) (ZMod r)) = 0 := by
      rw [Nat.choose_symm hprime.one_le, Nat.choose_one_right]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hsplit, hrest, hchoose, add_zero]
    simp
  have hAr : A ^ r = 1 := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    have hcoe : ((A ^ r : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
        Matrix (Fin 2) (Fin 2) (ZMod r)) = M ^ r := by simp [M]
    rw [hcoe, hMr]
    rfl
  have hdvd : orderOf A ∣ r := orderOf_dvd_of_pow_eq_one hAr
  have hprime : r.Prime := Fact.out
  rcases hprime.eq_one_or_self_of_dvd _ hdvd with h1 | hself
  · exact absurd (orderOf_eq_one_iff.mp h1) hAne
  · exact hself

lemma trace_ne_pm_two_of_not_dvd {r : ℕ} [Fact r.Prime] (hr5 : 5 ≤ r)
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod r))) [Fintype H]
    (hn1 : (-1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) ∈ H)
    (hndvd : ¬ r ∣ Fintype.card H)
    (X : H) (hX1 : (X : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) ≠ 1)
    (hXn1 : (X : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) ≠ -1) :
    Matrix.trace ((X : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
      Matrix (Fin 2) (Fin 2) (ZMod r)) ≠ 2 ∧
    Matrix.trace ((X : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
      Matrix (Fin 2) (Fin 2) (ZMod r)) ≠ -2 := by
  constructor
  · intro htr
    have hord : orderOf (X : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) = r :=
      orderOf_eq_prime_of_trace_two hr5 X.1 hX1 htr
    have hordH : orderOf X = r := by simpa [Subgroup.orderOf_coe] using hord
    apply hndvd
    exact Nat.dvd_trans (dvd_of_eq hordH.symm) orderOf_dvd_card
  · intro htr
    let nX : H := ⟨-X.1, by simpa only [neg_one_mul] using H.mul_mem hn1 X.2⟩
    have hnX1 : (nX : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) ≠ 1 := by
      intro h
      apply hXn1
      exact neg_eq_iff_eq_neg.mp (by simpa [nX] using h)
    have hntr : Matrix.trace ((nX : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
        Matrix (Fin 2) (Fin 2) (ZMod r)) = 2 := by
      change Matrix.trace (-((X : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
        Matrix (Fin 2) (Fin 2) (ZMod r))) = 2
      rw [Matrix.trace_neg, htr, neg_neg]
    have hord : orderOf (nX : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) = r :=
      orderOf_eq_prime_of_trace_two hr5 nX.1 hnX1 hntr
    have hordH : orderOf nX = r := by simpa [Subgroup.orderOf_coe] using hord
    apply hndvd
    exact Nat.dvd_trans (dvd_of_eq hordH.symm) orderOf_dvd_card

noncomputable def fromMat {r : ℕ} (ir : ZMod r) (M : Matrix (Fin 2) (Fin 2) (ZMod r)) :
    Quaternion (ZMod r) :=
  ⟨(M 0 0 + M 1 1) * (2 : ZMod r)⁻¹,
   (M 0 0 - M 1 1) * (2 * ir)⁻¹,
   (M 0 1 - M 1 0) * (2 : ZMod r)⁻¹,
   (M 0 1 + M 1 0) * (2 * ir)⁻¹⟩

lemma ir_ne_zero {r : ℕ} [Fact r.Prime] (ir : ZMod r) (hir : ir ^ 2 = -1) : ir ≠ 0 := by
  intro h
  rw [h, zero_pow two_ne_zero] at hir
  exact zero_ne_one (by simpa using hir.symm : (0 : ZMod r) = 1)

lemma toMat_fromMat {r : ℕ} [Fact r.Prime] (hr5 : 5 ≤ r) {ir : ZMod r} (hir : ir ^ 2 = -1)
    (M : Matrix (Fin 2) (Fin 2) (ZMod r)) :
    toMat ir hir (fromMat ir M) = M := by
  have h2 : (2 : ZMod r) ≠ 0 := two_ne_zero_zmod hr5
  have hir0 : ir ≠ 0 := ir_ne_zero ir hir
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp [toMat, fromMat]
      field_simp
      ring

lemma fromMat_toMat {r : ℕ} [Fact r.Prime] (hr5 : 5 ≤ r) {ir : ZMod r} (hir : ir ^ 2 = -1)
    (q : Quaternion (ZMod r)) :
    fromMat ir (toMat ir hir q) = q := by
  apply toMat_injective (by omega) ir hir
  rw [toMat_fromMat hr5 hir]

lemma fromMat_mul {r : ℕ} [Fact r.Prime] (hr5 : 5 ≤ r) {ir : ZMod r} (hir : ir ^ 2 = -1)
    (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod r)) :
    fromMat ir (M₁ * M₂) = fromMat ir M₁ * fromMat ir M₂ := by
  apply toMat_injective (by omega) ir hir
  rw [RingHom.map_mul, toMat_fromMat hr5 hir, toMat_fromMat hr5 hir, toMat_fromMat hr5 hir]

lemma fromMat_one {r : ℕ} [Fact r.Prime] (hr5 : 5 ≤ r) {ir : ZMod r} (hir : ir ^ 2 = -1) :
    fromMat ir (1 : Matrix (Fin 2) (Fin 2) (ZMod r)) = 1 := by
  apply toMat_injective (by omega) ir hir
  rw [RingHom.map_one, toMat_fromMat hr5 hir]

lemma fromMat_neg {r : ℕ} [Fact r.Prime] (hr5 : 5 ≤ r) {ir : ZMod r} (hir : ir ^ 2 = -1)
    (M : Matrix (Fin 2) (Fin 2) (ZMod r)) :
    fromMat ir (-M) = -fromMat ir M := by
  apply toMat_injective (by omega) ir hir
  rw [map_neg, toMat_fromMat hr5 hir, toMat_fromMat hr5 hir]

lemma normSq_fromMat_sl2 {r : ℕ} [Fact r.Prime] (hr5 : 5 ≤ r) {ir : ZMod r} (hir : ir ^ 2 = -1)
    (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
    Quaternion.normSq (fromMat ir (A : Matrix (Fin 2) (Fin 2) (ZMod r))) = 1 := by
  rw [← det_toMat ir hir, toMat_fromMat hr5 hir]
  exact A.det_coe

lemma trace_fromMat {r : ℕ} [Fact r.Prime] (hr5 : 5 ≤ r) {ir : ZMod r} (hir : ir ^ 2 = -1)
    (M : Matrix (Fin 2) (Fin 2) (ZMod r)) :
    Matrix.trace M = 2 * (fromMat ir M).re := by
  rw [← trace_toMat ir hir (fromMat ir M), toMat_fromMat hr5 hir]

lemma im_normSq_ne_zero_of_trace {r : ℕ} [Fact r.Prime] (hr5 : 5 ≤ r) {ir : ZMod r}
    (hir : ir ^ 2 = -1) (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod r))
    (htr2 : Matrix.trace (A : Matrix (Fin 2) (Fin 2) (ZMod r)) ≠ 2)
    (htrn2 : Matrix.trace (A : Matrix (Fin 2) (Fin 2) (ZMod r)) ≠ -2) :
    let q := fromMat ir (A : Matrix (Fin 2) (Fin 2) (ZMod r))
    q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 ≠ 0 := by
  intro q hs0
  have hns : Quaternion.normSq q = 1 := normSq_fromMat_sl2 hr5 hir A
  rw [Quaternion.normSq_def'] at hns
  have hre2 : q.re ^ 2 = 1 := by linear_combination hns - hs0
  rcases sq_eq_one_iff.mp hre2 with h1 | hn1
  · apply htr2
    rw [trace_fromMat hr5 hir]
    change 2 * q.re = 2
    rw [h1, mul_one]
  · apply htrn2
    rw [trace_fromMat hr5 hir]
    change 2 * q.re = -2
    rw [hn1]
    ring

lemma sq_eq_one_sl2_iff {r : ℕ} [Fact r.Prime] (hr5 : 5 ≤ r) {ir : ZMod r} (hir : ir ^ 2 = -1)
    (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) (hA : A ^ 2 = 1) :
    A = 1 ∨ A = -1 := by
  let q := fromMat ir (A : Matrix (Fin 2) (Fin 2) (ZMod r))
  have hns : Quaternion.normSq q = 1 := normSq_fromMat_sl2 hr5 hir A
  rw [Quaternion.normSq_def'] at hns
  have hq2 : q ^ 2 = 1 := by
    change fromMat ir (A : Matrix (Fin 2) (Fin 2) (ZMod r)) ^ 2 = 1
    rw [sq, ← fromMat_mul hr5 hir]
    have hM : (A : Matrix (Fin 2) (Fin 2) (ZMod r)) * A = 1 := by
      have : ((A ^ 2 : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
          Matrix (Fin 2) (Fin 2) (ZMod r)) = 1 := by rw [hA]; rfl
      simpa [sq] using this
    rw [hM, fromMat_one hr5 hir]
  have hre : q.re ^ 2 - (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) = 1 := by
    have := congrArg QuaternionAlgebra.re hq2
    simp only [sq, Quaternion.re_mul] at this
    change q.re * q.re - q.imI * q.imI - q.imJ * q.imJ - q.imK * q.imK = 1 at this
    linear_combination this
  have h2re : 2 * q.re ^ 2 = 2 := by linear_combination hns + hre
  have h2 : (2 : ZMod r) ≠ 0 := two_ne_zero_zmod hr5
  have hre2 : q.re ^ 2 = 1 := by
    have : 2 * (q.re ^ 2 - 1) = 0 := by linear_combination h2re
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2)
  have hre0 : q.re ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hre2
    exact zero_ne_one hre2
  have himI : q.imI = 0 := by
    have h0 := congrArg QuaternionAlgebra.imI hq2
    simp only [sq, Quaternion.imI_mul] at h0
    have hmul : 2 * q.re * q.imI = 0 := by
      change q.re * q.imI + q.imI * q.re + q.imJ * q.imK - q.imK * q.imJ = 0 at h0
      linear_combination h0
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero h2 hre0)
  have himJ : q.imJ = 0 := by
    have h0 := congrArg QuaternionAlgebra.imJ hq2
    simp only [sq, Quaternion.imJ_mul] at h0
    have hmul : 2 * q.re * q.imJ = 0 := by
      change q.re * q.imJ - q.imI * q.imK + q.imJ * q.re + q.imK * q.imI = 0 at h0
      linear_combination h0
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero h2 hre0)
  have himK : q.imK = 0 := by
    have h0 := congrArg QuaternionAlgebra.imK hq2
    simp only [sq, Quaternion.imK_mul] at h0
    have hmul : 2 * q.re * q.imK = 0 := by
      change q.re * q.imK + q.imI * q.imJ - q.imJ * q.imI + q.imK * q.re = 0 at h0
      linear_combination h0
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero h2 hre0)
  rcases sq_eq_one_iff.mp hre2 with h1 | hn1
  · left
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    have hq : q = 1 := by apply Quaternion.ext <;> simp [h1, himI, himJ, himK]
    have hM := congrArg (toMat ir hir) hq
    rw [toMat_fromMat hr5 hir, RingHom.map_one] at hM
    exact congrFun (congrFun hM i) j
  · right
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    have hq : q = -1 := by apply Quaternion.ext <;> simp [hn1, himI, himJ, himK]
    have hM := congrArg (toMat ir hir) hq
    rw [toMat_fromMat hr5 hir, map_neg, RingHom.map_one] at hM
    exact congrFun (congrFun hM i) j

lemma centralizer_eq_of_commute {r : ℕ} [Fact r.Prime] (hr5 : 5 ≤ r) {ir : ZMod r}
    (hir : ir ^ 2 = -1)
    {H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod r))}
    {X Y : H}
    (htrX2 : Matrix.trace (X.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) ≠ 2)
    (htrXn2 : Matrix.trace (X.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) ≠ -2)
    (htrY2 : Matrix.trace (Y.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) ≠ 2)
    (htrYn2 : Matrix.trace (Y.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) ≠ -2)
    (hcomm : X * Y = Y * X) :
    Subgroup.centralizer ({X} : Set H) = Subgroup.centralizer ({Y} : Set H) := by
  let qX := fromMat ir (X.1 : Matrix (Fin 2) (Fin 2) (ZMod r))
  let qY := fromMat ir (Y.1 : Matrix (Fin 2) (Fin 2) (ZMod r))
  have hsX : qX.imI ^ 2 + qX.imJ ^ 2 + qX.imK ^ 2 ≠ 0 :=
    im_normSq_ne_zero_of_trace hr5 hir X.1 htrX2 htrXn2
  have hsY : qY.imI ^ 2 + qY.imJ ^ 2 + qY.imK ^ 2 ≠ 0 :=
    im_normSq_ne_zero_of_trace hr5 hir Y.1 htrY2 htrYn2
  have hqcomm : qX * qY = qY * qX := by
    have hM : (X.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * Y.1 = Y.1 * X.1 := by
      have := congrArg (fun g : H => (g.1 : Matrix (Fin 2) (Fin 2) (ZMod r))) hcomm
      simpa using this
    calc qX * qY = fromMat ir ((X.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * Y.1) :=
          (fromMat_mul hr5 hir _ _).symm
      _ = fromMat ir ((Y.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * X.1) := by rw [hM]
      _ = qY * qX := fromMat_mul hr5 hir _ _
  obtain ⟨hc1, hc2, hc3⟩ := (commute_im_iff (by omega) qX qY).mp hqcomm
  obtain ⟨hp1, hp2, hp3⟩ := im_proportional_of_commute hc1 hc2 hc3
  have hc1' : qY.imI * qX.imJ = qY.imJ * qX.imI := by linear_combination -hc1
  have hc2' : qY.imJ * qX.imK = qY.imK * qX.imJ := by linear_combination -hc2
  have hc3' : qY.imK * qX.imI = qY.imI * qX.imK := by linear_combination -hc3
  obtain ⟨hp1', hp2', hp3'⟩ := im_proportional_of_commute hc1' hc2' hc3'
  let d : ZMod r := qX.imI * qY.imI + qX.imJ * qY.imJ + qX.imK * qY.imK
  have hd0 : d ≠ 0 := by
    intro hd
    have hi : (qX.imI ^ 2 + qX.imJ ^ 2 + qX.imK ^ 2) * qY.imI = 0 := by
      change _ = d * qX.imI at hp1
      rw [hp1, hd, zero_mul]
    have hj : (qX.imI ^ 2 + qX.imJ ^ 2 + qX.imK ^ 2) * qY.imJ = 0 := by
      change _ = d * qX.imJ at hp2
      rw [hp2, hd, zero_mul]
    have hk : (qX.imI ^ 2 + qX.imJ ^ 2 + qX.imK ^ 2) * qY.imK = 0 := by
      change _ = d * qX.imK at hp3
      rw [hp3, hd, zero_mul]
    have hYi : qY.imI = 0 := (mul_eq_zero.mp hi).resolve_left hsX
    have hYj : qY.imJ = 0 := (mul_eq_zero.mp hj).resolve_left hsX
    have hYk : qY.imK = 0 := (mul_eq_zero.mp hk).resolve_left hsX
    apply hsY
    rw [hYi, hYj, hYk]
    ring
  have h_imp : ∀ A B : H,
      let qA := fromMat ir (A.1 : Matrix (Fin 2) (Fin 2) (ZMod r))
      let qB := fromMat ir (B.1 : Matrix (Fin 2) (Fin 2) (ZMod r))
      (qA.imI ^ 2 + qA.imJ ^ 2 + qA.imK ^ 2) ≠ 0 →
      ∀ (sA μ : ZMod r), sA ≠ 0 → μ ≠ 0 →
        sA * qB.imI = μ * qA.imI → sA * qB.imJ = μ * qA.imJ → sA * qB.imK = μ * qA.imK →
        ∀ Z ∈ Subgroup.centralizer ({A} : Set H), Z ∈ Subgroup.centralizer ({B} : Set H) := by
    intro A B qA qB _ sA μ hsA _ hI hJ hK Z hZ
    rw [Subgroup.mem_centralizer_singleton_iff] at hZ ⊢
    let qZ := fromMat ir (Z.1 : Matrix (Fin 2) (Fin 2) (ZMod r))
    have hZcomm : qZ * qA = qA * qZ := by
      have hM : (Z.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * A.1 = A.1 * Z.1 := by
        have := congrArg (fun g : H => (g.1 : Matrix (Fin 2) (Fin 2) (ZMod r))) hZ
        simpa using this
      calc qZ * qA = fromMat ir ((Z.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * A.1) :=
            (fromMat_mul hr5 hir _ _).symm
        _ = fromMat ir ((A.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * Z.1) := by rw [hM]
        _ = qA * qZ := fromMat_mul hr5 hir _ _
    obtain ⟨hz1, hz2, hz3⟩ := (commute_im_iff (by omega) qZ qA).mp hZcomm
    have hZB : qZ * qB = qB * qZ := by
      rw [commute_im_iff (by omega)]
      have hcI : qZ.imI * qB.imJ = qZ.imJ * qB.imI := by
        have hmul : sA * (qZ.imI * qB.imJ - qZ.imJ * qB.imI) = 0 := by
          linear_combination qZ.imI * hJ - qZ.imJ * hI + μ * hz1
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hsA)
      have hcJ : qZ.imJ * qB.imK = qZ.imK * qB.imJ := by
        have hmul : sA * (qZ.imJ * qB.imK - qZ.imK * qB.imJ) = 0 := by
          linear_combination qZ.imJ * hK - qZ.imK * hJ + μ * hz2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hsA)
      have hcK : qZ.imK * qB.imI = qZ.imI * qB.imK := by
        have hmul : sA * (qZ.imK * qB.imI - qZ.imI * qB.imK) = 0 := by
          linear_combination qZ.imK * hI - qZ.imI * hK + μ * hz3
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hsA)
      exact ⟨hcI, hcJ, hcK⟩
    apply Subtype.ext
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    have hM : (Z.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * B.1 = B.1 * Z.1 := by
      have hM' := congrArg (toMat ir hir) hZB
      rw [RingHom.map_mul, RingHom.map_mul, toMat_fromMat hr5 hir, toMat_fromMat hr5 hir] at hM'
      exact hM'
    exact congrFun (congrFun hM i) j
  apply le_antisymm
  · exact h_imp X Y hsX (qX.imI ^ 2 + qX.imJ ^ 2 + qX.imK ^ 2) d hsX hd0 hp1 hp2 hp3
  · refine h_imp Y X hsY (qY.imI ^ 2 + qY.imJ ^ 2 + qY.imK ^ 2) d hsY hd0 ?_ ?_ ?_
    · change (qY.imI ^ 2 + qY.imJ ^ 2 + qY.imK ^ 2) * qX.imI =
        (qY.imI * qX.imI + qY.imJ * qX.imJ + qY.imK * qX.imK) * qY.imI at hp1'
      linear_combination hp1'
    · change (qY.imI ^ 2 + qY.imJ ^ 2 + qY.imK ^ 2) * qX.imJ =
        (qY.imI * qX.imI + qY.imJ * qX.imJ + qY.imK * qX.imK) * qY.imJ at hp2'
      linear_combination hp2'
    · change (qY.imI ^ 2 + qY.imJ ^ 2 + qY.imK ^ 2) * qX.imK =
        (qY.imI * qX.imI + qY.imJ * qX.imJ + qY.imK * qX.imK) * qY.imK at hp3'
      linear_combination hp3'

lemma centralizer_comm {r : ℕ} [Fact r.Prime] (hr5 : 5 ≤ r) {ir : ZMod r} (hir : ir ^ 2 = -1)
    {H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod r))} {X : H}
    (htr2 : Matrix.trace (X.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) ≠ 2)
    (htrn2 : Matrix.trace (X.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) ≠ -2)
    (A B : Subgroup.centralizer ({X} : Set H)) :
    A * B = B * A := by
  let qX := fromMat ir (X.1 : Matrix (Fin 2) (Fin 2) (ZMod r))
  have hsX : qX.imI ^ 2 + qX.imJ ^ 2 + qX.imK ^ 2 ≠ 0 :=
    im_normSq_ne_zero_of_trace hr5 hir X.1 htr2 htrn2
  let qA := fromMat ir (A.1.1 : Matrix (Fin 2) (Fin 2) (ZMod r))
  let qB := fromMat ir (B.1.1 : Matrix (Fin 2) (Fin 2) (ZMod r))
  have hcommA : qX * qA = qA * qX := by
    have hM : (A.1.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * X.1 = X.1 * A.1.1 := by
      have := Subgroup.mem_centralizer_singleton_iff.mp A.2
      exact congrArg (fun g : H => (g.1 : Matrix (Fin 2) (Fin 2) (ZMod r))) this
    calc qX * qA = fromMat ir ((X.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * A.1.1) :=
          (fromMat_mul hr5 hir _ _).symm
      _ = fromMat ir ((A.1.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * X.1) := by rw [← hM]
      _ = qA * qX := fromMat_mul hr5 hir _ _
  have hcommB : qX * qB = qB * qX := by
    have hM : (B.1.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * X.1 = X.1 * B.1.1 := by
      have := Subgroup.mem_centralizer_singleton_iff.mp B.2
      exact congrArg (fun g : H => (g.1 : Matrix (Fin 2) (Fin 2) (ZMod r))) this
    calc qX * qB = fromMat ir ((X.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * B.1.1) :=
          (fromMat_mul hr5 hir _ _).symm
      _ = fromMat ir ((B.1.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * X.1) := by rw [← hM]
      _ = qB * qX := fromMat_mul hr5 hir _ _
  obtain ⟨ha1, ha2, ha3⟩ := (commute_im_iff (by omega) qX qA).mp hcommA
  obtain ⟨hb1, hb2, hb3⟩ := (commute_im_iff (by omega) qX qB).mp hcommB
  obtain ⟨pA1, pA2, pA3⟩ := im_proportional_of_commute ha1 ha2 ha3
  obtain ⟨pB1, pB2, pB3⟩ := im_proportional_of_commute hb1 hb2 hb3
  let s₀ : ZMod r := qX.imI ^ 2 + qX.imJ ^ 2 + qX.imK ^ 2
  let dA : ZMod r := qX.imI * qA.imI + qX.imJ * qA.imJ + qX.imK * qA.imK
  let dB : ZMod r := qX.imI * qB.imI + qX.imJ * qB.imJ + qX.imK * qB.imK
  have hqAB : qA * qB = qB * qA := by
    rw [commute_im_iff (by omega)]
    refine ⟨?_, ?_, ?_⟩
    · have hm : s₀ ^ 2 * (qA.imI * qB.imJ - qA.imJ * qB.imI) = 0 := by
        calc s₀ ^ 2 * (qA.imI * qB.imJ - qA.imJ * qB.imI)
            = (s₀ * qA.imI) * (s₀ * qB.imJ) - (s₀ * qA.imJ) * (s₀ * qB.imI) := by ring
          _ = (dA * qX.imI) * (dB * qX.imJ) - (dA * qX.imJ) * (dB * qX.imI) := by
                rw [pA1, pA2, pB1, pB2]
          _ = 0 := by ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (pow_ne_zero 2 hsX))
    · have hm : s₀ ^ 2 * (qA.imJ * qB.imK - qA.imK * qB.imJ) = 0 := by
        calc s₀ ^ 2 * (qA.imJ * qB.imK - qA.imK * qB.imJ)
            = (s₀ * qA.imJ) * (s₀ * qB.imK) - (s₀ * qA.imK) * (s₀ * qB.imJ) := by ring
          _ = (dA * qX.imJ) * (dB * qX.imK) - (dA * qX.imK) * (dB * qX.imJ) := by
                rw [pA2, pA3, pB2, pB3]
          _ = 0 := by ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (pow_ne_zero 2 hsX))
    · have hm : s₀ ^ 2 * (qA.imK * qB.imI - qA.imI * qB.imK) = 0 := by
        calc s₀ ^ 2 * (qA.imK * qB.imI - qA.imI * qB.imK)
            = (s₀ * qA.imK) * (s₀ * qB.imI) - (s₀ * qA.imI) * (s₀ * qB.imK) := by ring
          _ = (dA * qX.imK) * (dB * qX.imI) - (dA * qX.imI) * (dB * qX.imK) := by
                rw [pA3, pA1, pB3, pB1]
          _ = 0 := by ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (pow_ne_zero 2 hsX))
  apply Subtype.ext
  apply Subtype.ext
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  have hM := congrArg (toMat ir hir) hqAB
  rw [RingHom.map_mul, RingHom.map_mul, toMat_fromMat hr5 hir, toMat_fromMat hr5 hir] at hM
  exact congrFun (congrFun hM i) j

lemma one_ne_neg_one_sl2 {r : ℕ} (hr5 : 5 ≤ r) :
    (1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) ≠ -1 := by
  intro h
  have hc := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) (ZMod r) => A 0 0) h
  simp at hc
  exact neg_one_ne_one_zmod hr5 hc.symm

lemma fromMat_inv_sl2 {r : ℕ} [Fact r.Prime] (hr5 : 5 ≤ r) {ir : ZMod r} (hir : ir ^ 2 = -1)
    (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
    fromMat ir ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
      Matrix (Fin 2) (Fin 2) (ZMod r)) =
    star (fromMat ir (A : Matrix (Fin 2) (Fin 2) (ZMod r))) := by
  let q := fromMat ir (A : Matrix (Fin 2) (Fin 2) (ZMod r))
  let qinv := fromMat ir ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
    Matrix (Fin 2) (Fin 2) (ZMod r))
  have hns : Quaternion.normSq q = 1 := normSq_fromMat_sl2 hr5 hir A
  have hst : star q * q = 1 := by
    apply Quaternion.ext
    · rw [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
        Quaternion.imK_star, Quaternion.re_one]
      rw [Quaternion.normSq_def'] at hns
      linear_combination hns
    · rw [Quaternion.imI_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
        Quaternion.imK_star, Quaternion.imI_one]
      ring
    · rw [Quaternion.imJ_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
        Quaternion.imK_star, Quaternion.imJ_one]
      ring
    · rw [Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
        Quaternion.imK_star, Quaternion.imK_one]
      ring
  have hprod : q * qinv = 1 := by
    rw [← fromMat_mul hr5 hir]
    have hM : (A : Matrix (Fin 2) (Fin 2) (ZMod r)) *
        ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
          Matrix (Fin 2) (Fin 2) (ZMod r)) = 1 := by
      change ((A * A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
        Matrix (Fin 2) (Fin 2) (ZMod r)) = 1
      rw [mul_inv_cancel]
      rfl
    rw [hM, fromMat_one hr5 hir]
  calc qinv = 1 * qinv := (one_mul qinv).symm
    _ = (star q * q) * qinv := by rw [hst]
    _ = star q * (q * qinv) := mul_assoc _ _ _
    _ = star q * 1 := by rw [hprod]
    _ = star q := mul_one _

def centH {r : ℕ} (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod r))) (X : H) :
    Subgroup H :=
  Subgroup.centralizer ({X} : Set H)

lemma centH_conj {r : ℕ} (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod r)))
    (g X : H) :
    centH H (g * X * g⁻¹) = (centH H X).map (MulAut.conj g).toMonoidHom := by
  ext y
  simp only [centH, Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · intro hy
    refine ⟨g⁻¹ * y * g, ?_, ?_⟩
    · calc (g⁻¹ * y * g) * X = g⁻¹ * (y * (g * X * g⁻¹)) * g := by group
        _ = g⁻¹ * ((g * X * g⁻¹) * y) * g := by rw [hy]
        _ = X * (g⁻¹ * y * g) := by group
    · group
  · rintro ⟨z, hz, rfl⟩
    calc (g * z * g⁻¹) * (g * X * g⁻¹) = g * (z * X) * g⁻¹ := by group
      _ = g * (X * z) * g⁻¹ := by rw [hz]
      _ = (g * X * g⁻¹) * (g * z * g⁻¹) := by group

lemma conj_eq_or_inv_of_mem_centH {r : ℕ} [Fact r.Prime] (hr5 : 5 ≤ r) {ir : ZMod r}
    (hir : ir ^ 2 = -1)
    {H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod r))} {X : H}
    (htr2 : Matrix.trace (X.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) ≠ 2)
    (htrn2 : Matrix.trace (X.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) ≠ -2)
    {g : H} (hg : g * X * g⁻¹ ∈ centH H X) :
    g * X * g⁻¹ = X ∨ g * X * g⁻¹ = X⁻¹ := by
  let Y := g * X * g⁻¹
  let qX := fromMat ir (X.1 : Matrix (Fin 2) (Fin 2) (ZMod r))
  let qY := fromMat ir (Y.1 : Matrix (Fin 2) (Fin 2) (ZMod r))
  have hsX : qX.imI ^ 2 + qX.imJ ^ 2 + qX.imK ^ 2 ≠ 0 :=
    im_normSq_ne_zero_of_trace hr5 hir X.1 htr2 htrn2
  have hre : qY.re = qX.re := by
    have htrY : Matrix.trace (Y.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) =
        Matrix.trace (X.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) := by
      have hYM : (Y.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) =
          (g.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * X.1 *
            ((g⁻¹ : H).1 : Matrix (Fin 2) (Fin 2) (ZMod r)) := by
        simp [Y]
      rw [hYM, Matrix.trace_mul_comm]
      have hgg : ((g⁻¹ : H).1 : Matrix (Fin 2) (Fin 2) (ZMod r)) *
          (g.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) = 1 := by
        change (((g⁻¹ * g : H).1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
          Matrix (Fin 2) (Fin 2) (ZMod r)) = 1
        rw [inv_mul_cancel]
        rfl
      rw [← Matrix.mul_assoc, hgg, Matrix.one_mul]
    rw [trace_fromMat hr5 hir, trace_fromMat hr5 hir] at htrY
    have h2 : (2 : ZMod r) ≠ 0 := two_ne_zero_zmod hr5
    have hmul : 2 * (qY.re - qX.re) = 0 := by linear_combination htrY
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2)
  have hcomm : qY * qX = qX * qY := by
    have hM := Subgroup.mem_centralizer_singleton_iff.mp hg
    have hM' : (Y.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * X.1 = X.1 * Y.1 :=
      congrArg (fun z : H => (z.1 : Matrix (Fin 2) (Fin 2) (ZMod r))) hM
    calc qY * qX = fromMat ir ((Y.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * X.1) :=
          (fromMat_mul hr5 hir _ _).symm
      _ = fromMat ir ((X.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * Y.1) := by rw [hM']
      _ = qX * qY := fromMat_mul hr5 hir _ _
  obtain ⟨hc1, hc2, hc3⟩ := (commute_im_iff (by omega) qX qY).mp hcomm.symm
  obtain ⟨hp1, hp2, hp3⟩ := im_proportional_of_commute hc1 hc2 hc3
  let s₀ : ZMod r := qX.imI ^ 2 + qX.imJ ^ 2 + qX.imK ^ 2
  have hs₀ : s₀ ≠ 0 := hsX
  let μ : ZMod r := (qX.imI * qY.imI + qX.imJ * qY.imJ + qX.imK * qY.imK) * s₀⁻¹
  have hI : qY.imI = μ * qX.imI := by
    calc qY.imI = s₀⁻¹ * (s₀ * qY.imI) := (inv_mul_cancel_left₀ hs₀ _).symm
      _ = s₀⁻¹ * ((qX.imI * qY.imI + qX.imJ * qY.imJ + qX.imK * qY.imK) * qX.imI) := by rw [hp1]
      _ = μ * qX.imI := by simp only [μ]; ring
  have hJ : qY.imJ = μ * qX.imJ := by
    calc qY.imJ = s₀⁻¹ * (s₀ * qY.imJ) := (inv_mul_cancel_left₀ hs₀ _).symm
      _ = s₀⁻¹ * ((qX.imI * qY.imI + qX.imJ * qY.imJ + qX.imK * qY.imK) * qX.imJ) := by rw [hp2]
      _ = μ * qX.imJ := by simp only [μ]; ring
  have hK : qY.imK = μ * qX.imK := by
    calc qY.imK = s₀⁻¹ * (s₀ * qY.imK) := (inv_mul_cancel_left₀ hs₀ _).symm
      _ = s₀⁻¹ * ((qX.imI * qY.imI + qX.imJ * qY.imJ + qX.imK * qY.imK) * qX.imK) := by rw [hp3]
      _ = μ * qX.imK := by simp only [μ]; ring
  have hnsX : Quaternion.normSq qX = 1 := normSq_fromMat_sl2 hr5 hir X.1
  have hnsY : Quaternion.normSq qY = 1 := normSq_fromMat_sl2 hr5 hir Y.1
  rw [Quaternion.normSq_def'] at hnsX hnsY
  rw [hre, hI, hJ, hK] at hnsY
  have hdiff : (μ ^ 2 - 1) * s₀ = 0 := by
    have hnsX' : qX.re ^ 2 + s₀ = 1 := by linear_combination hnsX
    have hnsY' : qX.re ^ 2 + μ ^ 2 * s₀ = 1 := by
      calc qX.re ^ 2 + μ ^ 2 * s₀
          = qX.re ^ 2 + (μ * qX.imI) ^ 2 + (μ * qX.imJ) ^ 2 + (μ * qX.imK) ^ 2 := by
            simp only [s₀]; ring
        _ = 1 := hnsY
    linear_combination hnsY' - hnsX'
  have hμ2 : μ ^ 2 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hsX)
  rcases sq_eq_one_iff.mp hμ2 with h1 | hn1
  · left
    have hqeq : qY = qX := by apply Quaternion.ext <;> simp [hre, hI, hJ, hK, h1]
    apply Subtype.ext
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    have hM := congrArg (toMat ir hir) hqeq
    rw [toMat_fromMat hr5 hir, toMat_fromMat hr5 hir] at hM
    exact congrFun (congrFun hM i) j
  · right
    have hqeq : qY = star qX := by
      apply Quaternion.ext <;> simp [hre, hI, hJ, hK, hn1]
    rw [← fromMat_inv_sl2 hr5 hir X.1] at hqeq
    apply Subtype.ext
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    have hM := congrArg (toMat ir hir) hqeq
    rw [toMat_fromMat hr5 hir, toMat_fromMat hr5 hir] at hM
    exact congrFun (congrFun hM i) j

def stabC {r : ℕ} (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod r)))
    (C : Subgroup H) : Subgroup H where
  carrier := { g : H | C.map (MulAut.conj g).toMonoidHom = C }
  one_mem' := by
    ext x
    simp
  mul_mem' := by
    intro a b ha hb
    ext x
    have ha' : ∀ y : H, y ∈ C.map (MulAut.conj a).toMonoidHom ↔ y ∈ C :=
      fun y => Subgroup.ext_iff.mp ha y
    have hb' : ∀ y : H, y ∈ C.map (MulAut.conj b).toMonoidHom ↔ y ∈ C :=
      fun y => Subgroup.ext_iff.mp hb y
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at ha' hb' ⊢
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hbw : b * w * b⁻¹ ∈ C := (hb' (b * w * b⁻¹)).mp ⟨w, hw, rfl⟩
      have habw : a * (b * w * b⁻¹) * a⁻¹ ∈ C := (ha' _).mp ⟨b * w * b⁻¹, hbw, rfl⟩
      simpa [mul_assoc] using habw
    · intro hx
      obtain ⟨y, hyC, hy⟩ := (ha' x).mpr hx
      obtain ⟨w, hwC, hw⟩ := (hb' y).mpr hyC
      refine ⟨w, hwC, ?_⟩
      calc (a * b) * w * (a * b)⁻¹ = a * (b * w * b⁻¹) * a⁻¹ := by group
        _ = a * y * a⁻¹ := by rw [hw]
        _ = x := hy
  inv_mem' := by
    intro a ha
    ext x
    have ha' : ∀ y : H, y ∈ C.map (MulAut.conj a).toMonoidHom ↔ y ∈ C :=
      fun y => Subgroup.ext_iff.mp ha y
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at ha' ⊢
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨y, hyC, hy⟩ := (ha' w).mpr hw
      have heq : a⁻¹ * w * a⁻¹⁻¹ = y := by
        calc a⁻¹ * w * a⁻¹⁻¹ = a⁻¹ * (a * y * a⁻¹) * a := by rw [← hy]; group
          _ = y := by group
      rw [heq]
      exact hyC
    · intro hx
      refine ⟨a * x * a⁻¹, (ha' (a * x * a⁻¹)).mp ⟨x, hx, rfl⟩, by group⟩

lemma stabC_card_eq_or_two_mul {r : ℕ} [Fact r.Prime] (hr5 : 5 ≤ r) {ir : ZMod r}
    (hir : ir ^ 2 = -1)
    {H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod r))} {X : H}
    (htr2 : Matrix.trace (X.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) ≠ 2)
    (htrn2 : Matrix.trace (X.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) ≠ -2) :
    Nat.card (stabC H (centH H X)) = Nat.card (centH H X) ∨
    Nat.card (stabC H (centH H X)) = 2 * Nat.card (centH H X) := by
  classical
  let C := centH H X
  let S := stabC H C
  have hCS : C ≤ S := by
    intro y hy
    change C.map (MulAut.conj y).toMonoidHom = C
    ext z
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hwy : (⟨w, hw⟩ : C) * ⟨y, hy⟩ = ⟨y, hy⟩ * ⟨w, hw⟩ :=
        centralizer_comm hr5 hir htr2 htrn2 ⟨w, hw⟩ ⟨y, hy⟩
      have hwy' : w * y = y * w := congrArg Subtype.val hwy
      have hywy : y * w * y⁻¹ = w := by
        calc y * w * y⁻¹ = (w * y) * y⁻¹ := by rw [hwy']
          _ = w := by group
      rw [hywy]
      exact hw
    · intro hz
      refine ⟨z, hz, ?_⟩
      have hzy : (⟨z, hz⟩ : C) * ⟨y, hy⟩ = ⟨y, hy⟩ * ⟨z, hz⟩ :=
        centralizer_comm hr5 hir htr2 htrn2 ⟨z, hz⟩ ⟨y, hy⟩
      have hzy' : z * y = y * z := congrArg Subtype.val hzy
      calc y * z * y⁻¹ = (z * y) * y⁻¹ := by rw [hzy']
        _ = z := by group
  have hconj_inv : ∀ g ∈ S, g * X * g⁻¹ = X ∨ g * X * g⁻¹ = X⁻¹ := by
    intro g hg
    apply conj_eq_or_inv_of_mem_centH hr5 hir htr2 htrn2
    have hmem : g * X * g⁻¹ ∈ C.map (MulAut.conj g).toMonoidHom :=
      ⟨X, Subgroup.mem_centralizer_singleton_iff.mpr rfl, rfl⟩
    change C.map (MulAut.conj g).toMonoidHom = C at hg
    rw [hg] at hmem
    exact hmem
  by_cases hAll : ∀ g ∈ S, g * X * g⁻¹ = X
  · left
    have hSC : S ≤ C := fun g hg => Subgroup.mem_centralizer_singleton_iff.mpr (by
      have h1 := hAll g hg
      calc g * X = (g * X * g⁻¹) * g := by group
        _ = X * g := by rw [h1])
    have heq : S = C := le_antisymm hSC hCS
    change Nat.card S = Nat.card C
    rw [heq]
  · right
    push Not at hAll
    obtain ⟨g₀, hg₀S, hg₀ne⟩ := hAll
    have hg₀inv : g₀ * X * g₀⁻¹ = X⁻¹ := (hconj_inv g₀ hg₀S).resolve_left hg₀ne
    have hg₀nC : g₀ ∉ C := by
      intro hC
      apply hg₀ne
      have hx := Subgroup.mem_centralizer_singleton_iff.mp hC
      calc g₀ * X * g₀⁻¹ = (X * g₀) * g₀⁻¹ := by rw [hx]
        _ = X := by group
    have hdecomp : ∀ g ∈ S, g ∈ C ∨ g₀⁻¹ * g ∈ C := by
      intro g hg
      rcases hconj_inv g hg with hx | hxi
      · left
        exact Subgroup.mem_centralizer_singleton_iff.mpr (by
          calc g * X = (g * X * g⁻¹) * g := by group
            _ = X * g := by rw [hx])
      · right
        apply Subgroup.mem_centralizer_singleton_iff.mpr
        have hce : g₀ * X * g₀⁻¹ = g * X * g⁻¹ := by rw [hg₀inv, hxi]
        calc (g₀⁻¹ * g) * X = g₀⁻¹ * (g * X * g⁻¹) * g := by group
          _ = g₀⁻¹ * (g₀ * X * g₀⁻¹) * g := by rw [← hce]
          _ = X * (g₀⁻¹ * g) := by group
    let e : C ⊕ C ≃ S :=
      { toFun := Sum.elim (fun c => ⟨c.1, hCS c.2⟩) (fun c => ⟨g₀ * c.1, S.mul_mem hg₀S (hCS c.2)⟩)
        invFun := fun g =>
          if hc : g.1 ∈ C then Sum.inl ⟨g.1, hc⟩
          else Sum.inr ⟨g₀⁻¹ * g.1, (hdecomp g.1 g.2).resolve_left hc⟩
        left_inv := by
          rintro (c | c)
          · simp [c.2]
          · have hnot : g₀ * c.1 ∉ C := fun hm => hg₀nC (by
              have : g₀ = (g₀ * c.1) * c.1⁻¹ := by group
              rw [this]
              exact C.mul_mem hm (C.inv_mem c.2))
            simp [hnot]
        right_inv := by
          intro g
          by_cases hc : g.1 ∈ C
          · simp [hc]
          · simp [hc] }
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_congr e,
      Fintype.card_sum, two_mul]

lemma not_index_two_cent {r : ℕ} [Fact r.Prime] (hr5 : 5 ≤ r) {ir : ZMod r}
    (hir : ir ^ 2 = -1)
    {H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod r))} [Fintype H]
    (hn1 : (-1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) ∈ H)
    (hndvd : ¬ r ∣ Fintype.card H)
    {X qi qj h1 h2 : H}
    (hX1 : X.1 ≠ 1) (hXn1 : X.1 ≠ -1)
    (hneq : qi * qj ≠ qj * qi)
    (h1c : h1 * qi = qi * h1) (h2c : h2 * qj = qj * h2)
    (h1sq1 : h1.1 ^ 2 ≠ 1) (h1sqn1 : h1.1 ^ 2 ≠ -1)
    (h2sq1 : h2.1 ^ 2 ≠ 1) (h2sqn1 : h2.1 ^ 2 ≠ -1) :
    Fintype.card H ≠ 2 * Nat.card (centH H X) := by
  classical
  let C := centH H X
  intro hcard
  have hFC : Fintype.card H = 2 * Fintype.card C := by
    simpa [Nat.card_eq_fintype_card] using hcard
  have htrX := trace_ne_pm_two_of_not_dvd hr5 H hn1 hndvd X hX1 hXn1
  have hsq_mem : ∀ g : H, g ∉ C → g ^ 2 ∈ C := by
    intro g hg
    by_contra hg2
    let Cfin : Finset H := Finset.univ.filter (· ∈ C)
    let gCfin : Finset H := Cfin.image (g * ·)
    have hCcard : Cfin.card = Fintype.card C := by
      simp [Cfin, Fintype.card_subtype]
    have hgCcard : gCfin.card = Fintype.card C := by
      rw [Finset.card_image_of_injective _ (mul_right_injective g), hCcard]
    have hdisj : Disjoint Cfin gCfin := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Cfin, Finset.mem_filter, Finset.mem_univ, true_and] at hz1
      simp only [gCfin, Finset.mem_image, Cfin, Finset.mem_filter, Finset.mem_univ, true_and] at hz2
      obtain ⟨c, hcC, rfl⟩ := hz2
      apply hg
      have heq : g = (g * c) * c⁻¹ := by group
      rw [heq]
      exact C.mul_mem hz1 (C.inv_mem hcC)
    have hunion : (Cfin ∪ gCfin).card = Fintype.card H := by
      rw [Finset.card_union_of_disjoint hdisj, hCcard, hgCcard, hFC, two_mul]
    have hall : Cfin ∪ gCfin = Finset.univ :=
      Finset.eq_univ_of_card _ hunion
    have hg2mem : g ^ 2 ∈ Cfin ∪ gCfin := by rw [hall]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp hg2mem with hm | hm
    · simp only [Cfin, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hg2 hm
    · simp only [gCfin, Finset.mem_image, Cfin, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      obtain ⟨c, hcC, hgc⟩ := hm
      have hge : g = c := mul_left_cancel (by simpa [sq] using hgc.symm : g * g = g * c)
      rw [hge] at hg
      exact hg hcC
  have hout : ∀ g : H, g ∉ C → g.1 ^ 2 = 1 ∨ g.1 ^ 2 = -1 := by
    intro g hg
    by_contra hne
    push Not at hne
    have hg2C : g ^ 2 ∈ C := hsq_mem g hg
    have hg2_1 : (g ^ 2).1 ≠ 1 := by simpa using hne.1
    have hg2_n1 : (g ^ 2).1 ≠ -1 := by simpa using hne.2
    have htr_g2 := trace_ne_pm_two_of_not_dvd hr5 H hn1 hndvd (g ^ 2) hg2_1 hg2_n1
    have hcomm : g ^ 2 * X = X * g ^ 2 := Subgroup.mem_centralizer_singleton_iff.mp hg2C
    have hceq : centH H (g ^ 2) = C :=
      centralizer_eq_of_commute hr5 hir htr_g2.1 htr_g2.2 htrX.1 htrX.2 hcomm
    have hgmem : g ∈ centH H (g ^ 2) := Subgroup.mem_centralizer_singleton_iff.mpr (by
      rw [sq, ← mul_assoc])
    rw [hceq] at hgmem
    exact hg hgmem
  have hh1C : h1 ∈ C := by
    by_contra hh1n
    rcases hout h1 hh1n with h | h <;> contradiction
  have hh2C : h2 ∈ C := by
    by_contra hh2n
    rcases hout h2 hh2n with h | h <;> contradiction
  have hh1_1 : h1.1 ≠ 1 := by
    intro h; apply h1sq1; rw [h, one_pow]
  have hh1_n1 : h1.1 ≠ -1 := by
    intro h; apply h1sq1; rw [h]; exact neg_one_sq
  have hh2_1 : h2.1 ≠ 1 := by
    intro h; apply h2sq1; rw [h, one_pow]
  have hh2_n1 : h2.1 ≠ -1 := by
    intro h; apply h2sq1; rw [h]; exact neg_one_sq
  have htr_h1 := trace_ne_pm_two_of_not_dvd hr5 H hn1 hndvd h1 hh1_1 hh1_n1
  have htr_h2 := trace_ne_pm_two_of_not_dvd hr5 H hn1 hndvd h2 hh2_1 hh2_n1
  have hCh1 : C = centH H h1 :=
    centralizer_eq_of_commute hr5 hir htrX.1 htrX.2 htr_h1.1 htr_h1.2
      (Subgroup.mem_centralizer_singleton_iff.mp hh1C).symm
  have hCh2 : C = centH H h2 :=
    centralizer_eq_of_commute hr5 hir htrX.1 htrX.2 htr_h2.1 htr_h2.2
      (Subgroup.mem_centralizer_singleton_iff.mp hh2C).symm
  have hqiC : qi ∈ C := by
    rw [hCh1]
    exact Subgroup.mem_centralizer_singleton_iff.mpr h1c.symm
  have hqjC : qj ∈ C := by
    rw [hCh2]
    exact Subgroup.mem_centralizer_singleton_iff.mpr h2c.symm
  have hqcomm : (⟨qi, hqiC⟩ : C) * ⟨qj, hqjC⟩ = ⟨qj, hqjC⟩ * ⟨qi, hqiC⟩ :=
    centralizer_comm hr5 hir htrX.1 htrX.2 ⟨qi, hqiC⟩ ⟨qj, hqjC⟩
  exact hneq (congrArg Subtype.val hqcomm)

lemma kd_orbs_card_one_two {α : Type*} [DecidableEq α] (Orbs : Finset α)
    (cardOf dOf eOf : α → ℕ) (n : ℕ) (hn_pos : 0 < n)
    (hO_spec : ∀ O ∈ Orbs, 2 ≤ dOf O ∧ ¬ 5 ∣ dOf O ∧ (eOf O = 1 ∨ eOf O = 2) ∧
      n = cardOf O * eOf O * dOf O ∧ 3 ≤ cardOf O * eOf O)
    (hsum_rat : (1 : ℚ) - 1 / (n : ℚ) =
      ∑ O ∈ Orbs, (1 / (eOf O : ℚ)) * (1 - 1 / (dOf O : ℚ)))
    (h_ex4 : ∃ O ∈ Orbs, 4 ≤ dOf O) (hle2 : Orbs.card ≤ 2) (hge1 : 1 ≤ Orbs.card) :
    False := by
  rcases (by omega : Orbs.card = 1 ∨ Orbs.card = 2) with hc1 | hc2
  · obtain ⟨O₁, hO₁⟩ := Finset.card_eq_one.mp hc1
    have hO₁mem : O₁ ∈ Orbs := by rw [hO₁]; exact Finset.mem_singleton_self _
    obtain ⟨hd2, _, he12, hneq, hidx3⟩ := hO_spec O₁ hO₁mem
    have hsum1 : (1 : ℚ) - 1 / (n : ℚ) = (1 / (eOf O₁ : ℚ)) * (1 - 1 / (dOf O₁ : ℚ)) := by
      rw [hsum_rat, hO₁, Finset.sum_singleton]
    have hdq : (1 : ℚ) ≤ dOf O₁ := by exact_mod_cast (by omega : 1 ≤ dOf O₁)
    have hnq : (n : ℚ) = (cardOf O₁ : ℚ) * (eOf O₁ : ℚ) * (dOf O₁ : ℚ) := by exact_mod_cast hneq
    have hOe : (3 : ℚ) ≤ (cardOf O₁ : ℚ) * (eOf O₁ : ℚ) := by exact_mod_cast hidx3
    have heq : (1 : ℚ) ≤ eOf O₁ := by rcases he12 with h | h <;> rw [h] <;> norm_num
    have h1d_nonneg : 0 ≤ 1 - 1 / (dOf O₁ : ℚ) := by
      have : 1 / (dOf O₁ : ℚ) ≤ 1 := div_le_self zero_le_one hdq
      linarith
    have hle1 : (1 / (eOf O₁ : ℚ)) * (1 - 1 / (dOf O₁ : ℚ)) ≤ 1 - 1 / (dOf O₁ : ℚ) := by
      have : 1 / (eOf O₁ : ℚ) ≤ 1 := div_le_self zero_le_one heq
      nlinarith
    have hdle : 1 / (dOf O₁ : ℚ) ≤ 1 / (n : ℚ) := by linarith
    have hn_le_d : (n : ℚ) ≤ dOf O₁ := by
      have hn0 : (0 : ℚ) < n := by exact_mod_cast hn_pos
      have hd0 : (0 : ℚ) < dOf O₁ := by exact_mod_cast (by omega : 0 < dOf O₁)
      exact (one_div_le_one_div hd0 hn0).mp hdle
    have h3d : (3 : ℚ) * dOf O₁ ≤ n := by nlinarith
    linarith
  · obtain ⟨O₁, O₂, hne12, hOeq⟩ := Finset.card_eq_two.mp hc2
    have hO₁mem : O₁ ∈ Orbs := by rw [hOeq]; simp
    have hO₂mem : O₂ ∈ Orbs := by rw [hOeq]; simp
    have htwo_kill : ∀ Oa Ob : α, Oa ∈ Orbs → Ob ∈ Orbs → Oa ≠ Ob →
        Orbs = {Oa, Ob} → 4 ≤ dOf Oa → False := by
      intro Oa Ob hOa hOb hneab heq hda4
      obtain ⟨_, _, hea, hna, hidxa⟩ := hO_spec Oa hOa
      obtain ⟨hdb2, _, heb, hnb, hidxb⟩ := hO_spec Ob hOb
      have hsum2 : (1 : ℚ) - 1 / (n : ℚ) =
          (1 / (eOf Oa : ℚ)) * (1 - 1 / (dOf Oa : ℚ)) +
          (1 / (eOf Ob : ℚ)) * (1 - 1 / (dOf Ob : ℚ)) := by
        rw [hsum_rat, heq, Finset.sum_pair hneab]
      have hda_q : (4 : ℚ) ≤ dOf Oa := by exact_mod_cast hda4
      have hdb_q : (2 : ℚ) ≤ dOf Ob := by exact_mod_cast hdb2
      have hda0 : (0 : ℚ) < dOf Oa := by exact_mod_cast (by omega : 0 < dOf Oa)
      have hdb0 : (0 : ℚ) < dOf Ob := by exact_mod_cast (by omega : 0 < dOf Ob)
      have hn0 : (0 : ℚ) < n := by exact_mod_cast hn_pos
      rcases hea with ha1 | ha2 <;> rcases heb with hb1 | hb2
      · rw [ha1, hb1] at hsum2
        push_cast at hsum2
        have h1 : 1 / (dOf Oa : ℚ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hda_q
        have h2 : 1 / (dOf Ob : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hdb_q
        have h3 : (0 : ℚ) < 1 / (n : ℚ) := by positivity
        linarith
      · rw [ha1, hb2] at hsum2
        push_cast at hsum2
        rw [ha1] at hna hidxa
        have hna' : 3 * dOf Oa ≤ n := by nlinarith
        by_cases hdb3 : 3 ≤ dOf Ob
        · have hdb_q' : (3 : ℚ) ≤ dOf Ob := by exact_mod_cast hdb3
          have h1 : 1 / (dOf Oa : ℚ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hda_q
          have h2 : 1 / (dOf Ob : ℚ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hdb_q'
          have h3 : (0 : ℚ) < 1 / (n : ℚ) := by positivity
          linarith
        · have hdb_eq : dOf Ob = 2 := by omega
          rw [hdb_eq] at hsum2
          push_cast at hsum2
          have hfrac : 1 / (dOf Oa : ℚ) - 1 / (n : ℚ) = 1 / 4 := by linarith
          have hclear : 4 * (n : ℚ) - 4 * (dOf Oa : ℚ) = (n : ℚ) * (dOf Oa : ℚ) := by
            field_simp at hfrac
            linarith
          have : 4 * (n : ℚ) ≤ (n : ℚ) * (dOf Oa : ℚ) := by nlinarith
          linarith
      · rw [ha2, hb1] at hsum2
        push_cast at hsum2
        rw [ha2] at hna hidxa
        rw [hb1] at hnb hidxb
        have hOac : 2 ≤ cardOf Oa := by omega
        have hna4 : 4 * dOf Oa ≤ n := by nlinarith
        by_cases hdb3 : 3 ≤ dOf Ob
        · have hdb_q' : (3 : ℚ) ≤ dOf Ob := by exact_mod_cast hdb3
          have h1 : 1 / (dOf Oa : ℚ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hda_q
          have h2 : 1 / (dOf Ob : ℚ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hdb_q'
          have h3 : (0 : ℚ) < 1 / (n : ℚ) := by positivity
          linarith
        · have hdb_eq : dOf Ob = 2 := by omega
          rw [hdb_eq] at hsum2
          push_cast at hsum2
          have hfrac : 1 / (2 * (dOf Oa : ℚ)) = 1 / (n : ℚ) := by
            have : (1 / 2 : ℚ) * (1 - 1 / (dOf Oa : ℚ)) = 1 / 2 - 1 / (2 * (dOf Oa : ℚ)) := by ring
            linarith
          have hclear : (n : ℚ) = 2 * (dOf Oa : ℚ) := by
            field_simp at hfrac
            linarith
          have hna4q : 4 * (dOf Oa : ℚ) ≤ (n : ℚ) := by exact_mod_cast hna4
          linarith
      · rw [ha2, hb2] at hsum2
        push_cast at hsum2
        rw [ha2] at hna hidxa
        rw [hb2] at hnb hidxb
        have hOac : 2 ≤ cardOf Oa := by omega
        have hObc : 2 ≤ cardOf Ob := by omega
        have hna4 : 4 * dOf Oa ≤ n := by nlinarith
        have hnb4 : 4 * dOf Ob ≤ n := by nlinarith
        have hna4q : 4 * (dOf Oa : ℚ) ≤ (n : ℚ) := by exact_mod_cast hna4
        have hnb4q : 4 * (dOf Ob : ℚ) ≤ (n : ℚ) := by exact_mod_cast hnb4
        have h1 : 1 / (n : ℚ) ≤ 1 / (4 * (dOf Oa : ℚ)) := one_div_le_one_div_of_le (by positivity) hna4q
        have h2 : 1 / (n : ℚ) ≤ 1 / (4 * (dOf Ob : ℚ)) := one_div_le_one_div_of_le (by positivity) hnb4q
        have ha_eq : 1 / (2 : ℚ) * (1 - 1 / (dOf Oa : ℚ)) = 1 / 2 - 2 * (1 / (4 * (dOf Oa : ℚ))) := by
          ring
        have hb_eq : 1 / (2 : ℚ) * (1 - 1 / (dOf Ob : ℚ)) = 1 / 2 - 2 * (1 / (4 * (dOf Ob : ℚ))) := by
          ring
        have hpos1 : (0 : ℚ) < 1 / (4 * (dOf Oa : ℚ)) := by positivity
        have hpos2 : (0 : ℚ) < 1 / (4 * (dOf Ob : ℚ)) := by positivity
        linarith
    obtain ⟨Oqi, hOqi_mem, hdqi⟩ := h_ex4
    have hmem : Oqi = O₁ ∨ Oqi = O₂ := by rw [hOeq] at hOqi_mem; simpa using hOqi_mem
    rcases hmem with heq1 | heq2
    · exact htwo_kill O₁ O₂ hO₁mem hO₂mem hne12 hOeq (heq1 ▸ hdqi)
    · exact htwo_kill O₂ O₁ hO₂mem hO₁mem hne12.symm (Finset.pair_comm O₁ O₂ ▸ hOeq) (heq2 ▸ hdqi)

lemma kd_orbs_card_three {α : Type*} [DecidableEq α] (Orbs : Finset α)
    (cardOf dOf eOf : α → ℕ) (n : ℕ) (hn_pos : 0 < n)
    (hO_spec : ∀ O ∈ Orbs, 2 ≤ dOf O ∧ ¬ 5 ∣ dOf O ∧ (eOf O = 1 ∨ eOf O = 2) ∧
      n = cardOf O * eOf O * dOf O ∧ 3 ≤ cardOf O * eOf O)
    (hsum_rat : (1 : ℚ) - 1 / (n : ℚ) =
      ∑ O ∈ Orbs, (1 / (eOf O : ℚ)) * (1 - 1 / (dOf O : ℚ)))
    (hterm_ge : ∀ O ∈ Orbs, (1 / 4 : ℚ) ≤ (1 / (eOf O : ℚ)) * (1 - 1 / (dOf O : ℚ)))
    (h_ex4 : ∃ O ∈ Orbs, 2 ∣ dOf O ∧ 4 ≤ dOf O) (hc3 : Orbs.card = 3) :
    ∃ O_four ∈ Orbs, dOf O_four = 4 ∧ cardOf O_four = 3 ∧ n = 24 ∧
      (∀ O ∈ Orbs, 2 ∣ dOf O ∧ 4 ≤ dOf O → O = O_four) := by
  obtain ⟨O₁, O₂, O₃, h12, h13, h23, hOeq⟩ := Finset.card_eq_three.mp hc3
  have hO₁mem : O₁ ∈ Orbs := by rw [hOeq]; simp
  have hO₂mem : O₂ ∈ Orbs := by rw [hOeq]; simp
  have hO₃mem : O₃ ∈ Orbs := by rw [hOeq]; simp
  have hsum3 : (1 : ℚ) - 1 / (n : ℚ) =
      (1 / (eOf O₁ : ℚ)) * (1 - 1 / (dOf O₁ : ℚ)) +
      (1 / (eOf O₂ : ℚ)) * (1 - 1 / (dOf O₂ : ℚ)) +
      (1 / (eOf O₃ : ℚ)) * (1 - 1 / (dOf O₃ : ℚ)) := by
    rw [hsum_rat, hOeq, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, add_assoc]
  have he_eq_two : ∀ O ∈ Orbs, eOf O = 2 := by
    have h_no_one : ∀ Oa Ob Oc : α, Oa ∈ Orbs → Ob ∈ Orbs → Oc ∈ Orbs →
        Oa ≠ Ob → Oa ≠ Oc → Ob ≠ Oc → Orbs = {Oa, Ob, Oc} → eOf Oa = 1 → False := by
      intro Oa Ob Oc hOa hOb hOc hneab hneac hnebc heq hea
      obtain ⟨hda2, _, _, _, _⟩ := hO_spec Oa hOa
      obtain ⟨hdb2, _, heb, _, _⟩ := hO_spec Ob hOb
      obtain ⟨hdc2, _, hec, _, _⟩ := hO_spec Oc hOc
      have hsum' : (1 : ℚ) - 1 / (n : ℚ) =
          (1 / (eOf Oa : ℚ)) * (1 - 1 / (dOf Oa : ℚ)) +
          (1 / (eOf Ob : ℚ)) * (1 - 1 / (dOf Ob : ℚ)) +
          (1 / (eOf Oc : ℚ)) * (1 - 1 / (dOf Oc : ℚ)) := by
        rw [hsum_rat, heq, Finset.sum_insert (by simp [hneab, hneac]), Finset.sum_pair hnebc,
          add_assoc]
      have haq : (1 / 2 : ℚ) ≤ 1 - 1 / (dOf Oa : ℚ) := by
        have : (2 : ℚ) ≤ dOf Oa := by exact_mod_cast hda2
        have := one_div_le_one_div_of_le (by norm_num) this
        linarith
      have hbq := hterm_ge Ob hOb
      have hcq := hterm_ge Oc hOc
      have hnpos : (0 : ℚ) < 1 / (n : ℚ) := by positivity
      rcases heb with hb1 | hb2 <;> rcases hec with hc1 | hc2
      · have hb' : (1 / 2 : ℚ) ≤ 1 - 1 / (dOf Ob : ℚ) := by
          have : (2 : ℚ) ≤ dOf Ob := by exact_mod_cast hdb2
          have := one_div_le_one_div_of_le (by norm_num) this
          linarith
        rw [hea, hb1] at hsum'
        simp only [Nat.cast_one, div_one, one_mul] at hsum'
        linarith
      · have hb' : (1 / 2 : ℚ) ≤ 1 - 1 / (dOf Ob : ℚ) := by
          have : (2 : ℚ) ≤ dOf Ob := by exact_mod_cast hdb2
          have := one_div_le_one_div_of_le (by norm_num) this
          linarith
        rw [hea, hb1] at hsum'
        simp only [Nat.cast_one, div_one, one_mul] at hsum'
        linarith
      · have hc' : (1 / 2 : ℚ) ≤ 1 - 1 / (dOf Oc : ℚ) := by
          have : (2 : ℚ) ≤ dOf Oc := by exact_mod_cast hdc2
          have := one_div_le_one_div_of_le (by norm_num) this
          linarith
        rw [hea, hc1] at hsum'
        simp only [Nat.cast_one, div_one, one_mul] at hsum'
        linarith
      · rw [hea, hb2, hc2] at hsum'
        have ha_u : 1 / (dOf Oa : ℚ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hda2)
        have hb_u : 1 / (dOf Ob : ℚ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hdb2)
        have hc_u : 1 / (dOf Oc : ℚ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hdc2)
        simp only [Nat.cast_one, Nat.cast_ofNat, div_one, one_mul] at hsum'
        linarith
    intro O hO
    rcases (hO_spec O hO).2.2.1 with he1 | he2
    · have hmem : O = O₁ ∨ O = O₂ ∨ O = O₃ := by rw [hOeq] at hO; simpa using hO
      rcases hmem with hO1 | hO2 | hO3
      · exact absurd (hO1 ▸ he1) (h_no_one O₁ O₂ O₃ hO₁mem hO₂mem hO₃mem h12 h13 h23 hOeq)
      · exact absurd (hO2 ▸ he1) (h_no_one O₂ O₁ O₃ hO₂mem hO₁mem hO₃mem h12.symm h23 h13
          (by rw [hOeq, Finset.insert_comm O₁ O₂ {O₃}]))
      · exact absurd (hO3 ▸ he1) (h_no_one O₃ O₁ O₂ hO₃mem hO₁mem hO₂mem h13.symm h23.symm h12
          (by rw [hOeq, Finset.pair_comm O₂ O₃, Finset.insert_comm O₁ O₃ {O₂}]))
    · exact he2
  have he1_eq : eOf O₁ = 2 := he_eq_two O₁ hO₁mem
  have he2_eq : eOf O₂ = 2 := he_eq_two O₂ hO₂mem
  have he3_eq : eOf O₃ = 2 := he_eq_two O₃ hO₃mem
  have hsum_inv : 1 / (dOf O₁ : ℚ) + 1 / (dOf O₂ : ℚ) + 1 / (dOf O₃ : ℚ) = 1 + 2 / (n : ℚ) := by
    rw [he1_eq, he2_eq, he3_eq] at hsum3
    simp only [Nat.cast_ofNat] at hsum3
    linear_combination 2 * hsum3
  have h4d : ∀ O ∈ Orbs, 4 * dOf O ≤ n := by
    intro O hO
    obtain ⟨_, _, _, hneq, hidx3⟩ := hO_spec O hO
    have heO2 : eOf O = 2 := he_eq_two O hO
    rw [heO2] at hneq hidx3
    have hOc2 : 2 ≤ cardOf O := by omega
    nlinarith
  have hnot_all3 : ¬ (3 ≤ dOf O₁ ∧ 3 ≤ dOf O₂ ∧ 3 ≤ dOf O₃) := by
    rintro ⟨h31, h32, h33⟩
    have u1 : 1 / (dOf O₁ : ℚ) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h31)
    have u2 : 1 / (dOf O₂ : ℚ) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h32)
    have u3 : 1 / (dOf O₃ : ℚ) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h33)
    have hnpos : (0 : ℚ) < 2 / (n : ℚ) := by positivity
    linarith
  have h_solve_24 : ∀ Oa Ob Oc : α, Oa ∈ Orbs → Ob ∈ Orbs → Oc ∈ Orbs →
      Oa ≠ Ob → Oa ≠ Oc → Ob ≠ Oc → Orbs = {Oa, Ob, Oc} → dOf Oa = 2 →
      ∃ O_four ∈ Orbs, dOf O_four = 4 ∧ cardOf O_four = 3 ∧ n = 24 ∧
        (∀ O ∈ Orbs, 2 ∣ dOf O ∧ 4 ≤ dOf O → O = O_four) := by
    intro Oa Ob Oc hOa hOb hOc hneab hneac hnebc heq hda2
    have hsum_abc : 1 / (dOf Oa : ℚ) + 1 / (dOf Ob : ℚ) + 1 / (dOf Oc : ℚ) = 1 + 2 / (n : ℚ) := by
      have hsum_set : ∑ O ∈ Orbs, (1 / (dOf O : ℚ)) = 1 + 2 / (n : ℚ) := by
        rw [hOeq, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
        linarith
      rw [heq, Finset.sum_insert (by simp [hneab, hneac]), Finset.sum_pair hnebc] at hsum_set
      linarith
    rw [hda2] at hsum_abc
    have hdb2 : 2 ≤ dOf Ob := (hO_spec Ob hOb).1
    have hdc2 : 2 ≤ dOf Oc := (hO_spec Oc hOc).1
    have hdb_ge3 : 3 ≤ dOf Ob := by
      by_contra hlt
      have hdbe : dOf Ob = 2 := by omega
      rw [hdbe] at hsum_abc
      have hfrac : 1 / (dOf Oc : ℚ) = 2 / (n : ℚ) := by linarith
      have hdc0 : (0 : ℚ) < dOf Oc := by exact_mod_cast (by omega : 0 < dOf Oc)
      have hn0 : (0 : ℚ) < n := by exact_mod_cast hn_pos
      have hneq2 : (n : ℚ) = 2 * (dOf Oc : ℚ) := by field_simp at hfrac; linarith
      have h4c : 4 * (dOf Oc : ℚ) ≤ n := by exact_mod_cast h4d Oc hOc
      linarith
    have hdc_ge3 : 3 ≤ dOf Oc := by
      by_contra hlt
      have hdce : dOf Oc = 2 := by omega
      rw [hdce] at hsum_abc
      have hfrac : 1 / (dOf Ob : ℚ) = 2 / (n : ℚ) := by linarith
      have hdb0 : (0 : ℚ) < dOf Ob := by exact_mod_cast (by omega : 0 < dOf Ob)
      have hn0 : (0 : ℚ) < n := by exact_mod_cast hn_pos
      have hneq2 : (n : ℚ) = 2 * (dOf Ob : ℚ) := by field_simp at hfrac; linarith
      have h4b : 4 * (dOf Ob : ℚ) ≤ n := by exact_mod_cast h4d Ob hOb
      linarith
    have hnot_both4 : ¬ (4 ≤ dOf Ob ∧ 4 ≤ dOf Oc) := by
      rintro ⟨h4b, h4c⟩
      have ub : 1 / (dOf Ob : ℚ) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h4b)
      have uc : 1 / (dOf Oc : ℚ) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h4c)
      have hnpos : (0 : ℚ) < 2 / (n : ℚ) := by positivity
      linarith
    have h_ordered : ∀ Ox Oy : α, Ox ∈ Orbs → Oy ∈ Orbs →
        Oa ≠ Ox → Oa ≠ Oy → Ox ≠ Oy → Orbs = {Oa, Ox, Oy} →
        3 ≤ dOf Oy → 1 / (2 : ℚ) + 1 / (dOf Ox : ℚ) + 1 / (dOf Oy : ℚ) = 1 + 2 / (n : ℚ) →
        dOf Ox = 3 →
        ∃ O_four ∈ Orbs, dOf O_four = 4 ∧ cardOf O_four = 3 ∧ n = 24 ∧
          (∀ O ∈ Orbs, 2 ∣ dOf O ∧ 4 ≤ dOf O → O = O_four) := by
      intro Ox Oy hOx hOy _ _ _ heqxy hdy3 hsumxy hdx3
      rw [hdx3] at hsumxy
      have hdy_lt6 : dOf Oy < 6 := by
        have hn0 : (0 : ℚ) < 2 / (n : ℚ) := by positivity
        have hinv : (1 / 6 : ℚ) < 1 / (dOf Oy : ℚ) := by linarith
        have hdy0 : (0 : ℚ) < dOf Oy := by exact_mod_cast (by omega : 0 < dOf Oy)
        have : (dOf Oy : ℚ) < 6 := (one_div_lt_one_div (by norm_num) hdy0).mp hinv
        exact_mod_cast this
      have hdy_ne5 : dOf Oy ≠ 5 := by
        intro h5; apply (hO_spec Oy hOy).2.1; rw [h5]
      have hdy_34 : dOf Oy = 3 ∨ dOf Oy = 4 := by omega
      obtain ⟨Oex, hOex_mem, hOex_d⟩ := h_ex4
      have hOex_eq_Oy : Oex = Oy := by
        have hm : Oex = Oa ∨ Oex = Ox ∨ Oex = Oy := by rw [heqxy] at hOex_mem; simpa using hOex_mem
        rcases hm with h1 | h2 | h3
        · rw [h1] at hOex_d; exfalso; omega
        · rw [h2] at hOex_d; exfalso; omega
        · exact h3
      have hdy4 : dOf Oy = 4 := by
        rw [← hOex_eq_Oy] at hdy_34 ⊢
        omega
      have hn24 : n = 24 := by
        rw [hdy4] at hsumxy
        have hinv : (2 : ℚ) / (n : ℚ) = 1 / 12 := by linarith
        have hn0 : (n : ℚ) ≠ 0 := by positivity
        have : (n : ℚ) = 24 := by field_simp at hinv; linarith
        exact_mod_cast this
      have hOy_card : cardOf Oy = 3 := by
        have hneq_y := (hO_spec Oy hOy).2.2.2.1
        rw [hn24, he_eq_two Oy hOy, hdy4] at hneq_y
        omega
      refine ⟨Oy, hOy, hdy4, hOy_card, hn24, fun O hO hOd => ?_⟩
      have hm : O = Oa ∨ O = Ox ∨ O = Oy := by rw [heqxy] at hO; simpa using hO
      rcases hm with h1 | h2 | h3
      · rw [h1] at hOd; exfalso; omega
      · rw [h2] at hOd; exfalso; omega
      · exact h3
    have h_3or : dOf Ob = 3 ∨ dOf Oc = 3 := by
      by_cases h4b : 4 ≤ dOf Ob
      · have : ¬ 4 ≤ dOf Oc := fun h4c => hnot_both4 ⟨h4b, h4c⟩
        omega
      · omega
    rcases h_3or with hdb3 | hdc3
    · exact h_ordered Ob Oc hOb hOc hneab hneac hnebc heq hdc_ge3 hsum_abc hdb3
    · exact h_ordered Oc Ob hOc hOb hneac hneab hnebc.symm
        (by rw [heq, Finset.pair_comm Ob Oc])
        hdb_ge3 (by linarith) hdc3
  have h_exists2 : dOf O₁ = 2 ∨ dOf O₂ = 2 ∨ dOf O₃ = 2 := by
    have h1 : 2 ≤ dOf O₁ := (hO_spec O₁ hO₁mem).1
    have h2 : 2 ≤ dOf O₂ := (hO_spec O₂ hO₂mem).1
    have h3 : 2 ≤ dOf O₃ := (hO_spec O₃ hO₃mem).1
    by_contra hnone
    push Not at hnone
    apply hnot_all3
    exact ⟨by omega, by omega, by omega⟩
  have hOeq2 : Orbs = {O₂, O₁, O₃} := by
    rw [hOeq, Finset.insert_comm O₁ O₂ {O₃}]
  have hOeq3 : Orbs = {O₃, O₁, O₂} := by
    rw [hOeq, Finset.pair_comm O₂ O₃, Finset.insert_comm O₁ O₃ {O₂}]
  rcases h_exists2 with hd2_1 | hd2_2 | hd2_3
  · exact h_solve_24 O₁ O₂ O₃ hO₁mem hO₂mem hO₃mem h12 h13 h23 hOeq hd2_1
  · exact h_solve_24 O₂ O₁ O₃ hO₂mem hO₁mem hO₃mem h12.symm h23 h13 hOeq2 hd2_2
  · exact h_solve_24 O₃ O₁ O₂ hO₃mem hO₁mem hO₂mem h13.symm h23.symm h12 hOeq3 hd2_3

lemma two_dvd_d_ge4 {r : ℕ} [Fact r.Prime] (hr5 : 5 ≤ r) {ir : ZMod r} (hir : ir ^ 2 = -1)
    {H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod r))}
    (q h : H) (hqsq : q.1 ^ 2 = -1) (hq1 : q.1 ≠ 1)
    (hcom : h * q = q * h) (hsq1 : h.1 ^ 2 ≠ 1) (hsqn1 : h.1 ^ 2 ≠ -1)
    (d : ℕ) (hd2 : 2 ≤ d) (hcard_q : Nat.card (centH H q) = 2 * d) :
    2 ∣ d ∧ 4 ≤ d := by
  classical
  have hord1 : orderOf q.1 = 4 := by
    have hq4 : q.1 ^ 4 = 1 := by
      have hp4 : q.1 ^ (2 * 2) = (q.1 ^ 2) ^ 2 := pow_mul _ 2 2
      change q.1 ^ (2 * 2) = 1
      rw [hp4, hqsq, neg_one_sq]
    have hq2 : q.1 ^ 2 ≠ 1 := by
      intro hc
      rw [hqsq] at hc
      exact one_ne_neg_one_sl2 hr5 hc.symm
    have hdvd := orderOf_dvd_of_pow_eq_one hq4
    have hne1 : orderOf q.1 ≠ 1 := fun h1 => hq1 (orderOf_eq_one_iff.mp h1)
    have hne2 : orderOf q.1 ≠ 2 := fun h2 => by
      have hpow := pow_orderOf_eq_one q.1
      rw [h2] at hpow
      exact hq2 hpow
    have hpos : 0 < orderOf q.1 := orderOf_pos q.1
    have hle : orderOf q.1 ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    rcases (by omega : orderOf q.1 = 1 ∨ orderOf q.1 = 2 ∨ orderOf q.1 = 3 ∨ orderOf q.1 = 4) with
      h | h | h | h
    · exact absurd h hne1
    · exact absurd h hne2
    · rw [h] at hdvd; norm_num at hdvd
    · exact h
  let qC : centH H q := ⟨q, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  have hordC : orderOf qC = 4 := by
    calc orderOf qC = orderOf (qC : H) := (Subgroup.orderOf_coe qC).symm
      _ = orderOf (q : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) := (Subgroup.orderOf_coe q).symm
      _ = 4 := hord1
  have h4dvd : 4 ∣ Nat.card (centH H q) := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.dvd_trans (dvd_of_eq hordC.symm) orderOf_dvd_card
  rw [hcard_q] at h4dvd
  have h2dvd : 2 ∣ d := by omega
  have hne2 : d ≠ 2 := by
    intro hd2eq
    have h4 : Fintype.card (centH H q) = 4 := by
      rw [← Nat.card_eq_fintype_card, hcard_q, hd2eq]
    let hC : centH H q := ⟨h, Subgroup.mem_centralizer_singleton_iff.mpr hcom⟩
    have hC4 : hC ^ 4 = 1 := by
      rw [← h4]
      exact pow_card_eq_one
    have hh4 : (h.1 ^ 2) ^ 2 = 1 := by
      have hM : ((hC ^ 4 : centH H q).1.1) = (1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) := by
        rw [hC4]; rfl
      change h.1 ^ (2 * 2) = 1 at hM
      rwa [pow_mul] at hM
    rcases sq_eq_one_sl2_iff hr5 hir (h.1 ^ 2) hh4 with h1 | hn1'
    · exact hsq1 h1
    · exact hsqn1 hn1'
  exact ⟨h2dvd, by omega⟩

lemma kd_card_three_contra {r : ℕ} [Fact r.Prime] (hr5 : 5 ≤ r) {ir : ZMod r} (hir : ir ^ 2 = -1)
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod r)))
    (qi qj qk m12 : H)
    (hqif : fromMat ir (qi.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) = ⟨0, 1, 0, 0⟩)
    (hqjf : fromMat ir (qj.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) = ⟨0, 0, 1, 0⟩)
    (hqkf : fromMat ir (qk.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) = ⟨0, 0, 0, 1⟩)
    (hmJ : (fromMat ir (((m12 * qi * m12⁻¹).1 :
      Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) : Matrix (Fin 2) (Fin 2) (ZMod r))).imJ ≠ 0)
    (hmK : (fromMat ir (((m12 * qi * m12⁻¹).1 :
      Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) : Matrix (Fin 2) (Fin 2) (ZMod r))).imK ≠ 0)
    (hqiqj_ne : qi * qj ≠ qj * qi)
    (O_four : Finset (Subgroup H)) (hO_four_card : O_four.card = 3)
    (hqi_y : centH H qi ∈ O_four) (hqj_y : centH H qj ∈ O_four) (hqk_y : centH H qk ∈ O_four)
    (hm12_C : centH H (m12 * qi * m12⁻¹) ∈ O_four) : False := by
  classical
  have hqiqk_ne : qi * qk ≠ qk * qi := by
    intro h
    have hM' : (qi.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * qk.1 = qk.1 * qi.1 :=
      congrArg (fun z : H => (z.1 : Matrix (Fin 2) (Fin 2) (ZMod r))) h
    have hqM : fromMat ir (qi.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) *
        fromMat ir (qk.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) =
        fromMat ir (qk.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) *
        fromMat ir (qi.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) := by
      calc fromMat ir (qi.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) *
            fromMat ir (qk.1 : Matrix (Fin 2) (Fin 2) (ZMod r))
          = fromMat ir ((qi.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * qk.1) :=
              (fromMat_mul hr5 hir _ _).symm
        _ = fromMat ir ((qk.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * qi.1) := by rw [hM']
        _ = fromMat ir (qk.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) *
              fromMat ir (qi.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) := fromMat_mul hr5 hir _ _
    have hj := congrArg QuaternionAlgebra.imJ hqM
    rw [Quaternion.imJ_mul, Quaternion.imJ_mul, hqif, hqkf] at hj
    simp at hj
    have h2 : (2 : ZMod r) = 0 := by linear_combination -hj
    exact two_ne_zero_zmod hr5 h2
  have hqjqk_ne : qj * qk ≠ qk * qj := by
    intro h
    have hM' : (qj.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * qk.1 = qk.1 * qj.1 :=
      congrArg (fun z : H => (z.1 : Matrix (Fin 2) (Fin 2) (ZMod r))) h
    have hqM : fromMat ir (qj.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) *
        fromMat ir (qk.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) =
        fromMat ir (qk.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) *
        fromMat ir (qj.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) := by
      calc fromMat ir (qj.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) *
            fromMat ir (qk.1 : Matrix (Fin 2) (Fin 2) (ZMod r))
          = fromMat ir ((qj.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * qk.1) :=
              (fromMat_mul hr5 hir _ _).symm
        _ = fromMat ir ((qk.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * qj.1) := by rw [hM']
        _ = fromMat ir (qk.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) *
              fromMat ir (qj.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) := fromMat_mul hr5 hir _ _
    have hi := congrArg QuaternionAlgebra.imI hqM
    rw [Quaternion.imI_mul, Quaternion.imI_mul, hqjf, hqkf] at hi
    simp at hi
    have h2 : (2 : ZMod r) = 0 := by linear_combination hi
    exact two_ne_zero_zmod hr5 h2
  have hc_ij : centH H qi ≠ centH H qj := fun h => by
    have : qj ∈ centH H qi := by rw [h]; exact Subgroup.mem_centralizer_singleton_iff.mpr rfl
    exact hqiqj_ne (Subgroup.mem_centralizer_singleton_iff.mp this).symm
  have hc_ik : centH H qi ≠ centH H qk := fun h => by
    have : qk ∈ centH H qi := by rw [h]; exact Subgroup.mem_centralizer_singleton_iff.mpr rfl
    exact hqiqk_ne (Subgroup.mem_centralizer_singleton_iff.mp this).symm
  have hc_jk : centH H qj ≠ centH H qk := fun h => by
    have : qk ∈ centH H qj := by rw [h]; exact Subgroup.mem_centralizer_singleton_iff.mpr rfl
    exact hqjqk_ne (Subgroup.mem_centralizer_singleton_iff.mp this).symm
  have hsub3 : {centH H qi, centH H qj, centH H qk} ⊆ O_four := by
    intro C hC; simp at hC; rcases hC with rfl | rfl | rfl <;> assumption
  have hcard3 : ({centH H qi, centH H qj, centH H qk} : Finset (Subgroup H)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hc_ij, hc_ik]), Finset.card_pair hc_jk]
  have hOy_eq3 : {centH H qi, centH H qj, centH H qk} = O_four :=
    Finset.eq_of_subset_of_card_le hsub3 (by rw [hO_four_card, hcard3])
  rw [← hOy_eq3] at hm12_C
  have hm12_mem : m12 * qi * m12⁻¹ ∈ centH H (m12 * qi * m12⁻¹) :=
    Subgroup.mem_centralizer_singleton_iff.mpr rfl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm12_C
  let Y := m12 * qi * m12⁻¹
  let qY := fromMat ir (Y.1 : Matrix (Fin 2) (Fin 2) (ZMod r))
  rcases hm12_C with h | h | h
  · rw [h] at hm12_mem
    have hM := Subgroup.mem_centralizer_singleton_iff.mp hm12_mem
    have hqM : qY * ⟨0, 1, 0, 0⟩ = ⟨0, 1, 0, 0⟩ * qY := by
      have hM' : (Y.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * qi.1 = qi.1 * Y.1 :=
        congrArg (fun z : H => (z.1 : Matrix (Fin 2) (Fin 2) (ZMod r))) hM
      calc qY * ⟨0, 1, 0, 0⟩ = qY * fromMat ir (qi.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) := by
            rw [hqif]
        _ = fromMat ir ((Y.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * qi.1) :=
            (fromMat_mul hr5 hir _ _).symm
        _ = fromMat ir ((qi.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * Y.1) := by rw [hM']
        _ = ⟨0, 1, 0, 0⟩ * qY := by rw [fromMat_mul hr5 hir, hqif]
    have h1 := ((commute_im_iff (by omega) qY ⟨0, 1, 0, 0⟩).mp hqM).1
    simp at h1
    exact hmJ h1.symm
  · rw [h] at hm12_mem
    have hM := Subgroup.mem_centralizer_singleton_iff.mp hm12_mem
    have hqM : qY * ⟨0, 0, 1, 0⟩ = ⟨0, 0, 1, 0⟩ * qY := by
      have hM' : (Y.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * qj.1 = qj.1 * Y.1 :=
        congrArg (fun z : H => (z.1 : Matrix (Fin 2) (Fin 2) (ZMod r))) hM
      calc qY * ⟨0, 0, 1, 0⟩ = qY * fromMat ir (qj.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) := by
            rw [hqjf]
        _ = fromMat ir ((Y.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * qj.1) :=
            (fromMat_mul hr5 hir _ _).symm
        _ = fromMat ir ((qj.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * Y.1) := by rw [hM']
        _ = ⟨0, 0, 1, 0⟩ * qY := by rw [fromMat_mul hr5 hir, hqjf]
    have h2 := ((commute_im_iff (by omega) qY ⟨0, 0, 1, 0⟩).mp hqM).2.1
    simp at h2
    exact hmK h2.symm
  · rw [h] at hm12_mem
    have hM := Subgroup.mem_centralizer_singleton_iff.mp hm12_mem
    have hqM : qY * ⟨0, 0, 0, 1⟩ = ⟨0, 0, 0, 1⟩ * qY := by
      have hM' : (Y.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * qk.1 = qk.1 * Y.1 :=
        congrArg (fun z : H => (z.1 : Matrix (Fin 2) (Fin 2) (ZMod r))) hM
      calc qY * ⟨0, 0, 0, 1⟩ = qY * fromMat ir (qk.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) := by
            rw [hqkf]
        _ = fromMat ir ((Y.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * qk.1) :=
            (fromMat_mul hr5 hir _ _).symm
        _ = fromMat ir ((qk.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * Y.1) := by rw [hM']
        _ = ⟨0, 0, 0, 1⟩ * qY := by rw [fromMat_mul hr5 hir, hqkf]
    have h2 := ((commute_im_iff (by omega) qY ⟨0, 0, 0, 1⟩).mp hqM).2.1
    simp at h2
    exact hmJ h2

lemma prime_dvd_card_H {r : ℕ} [Fact r.Prime] (hr40 : r % 40 = 13) {ir : ZMod r}
    (hir : ir ^ 2 = -1)
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod r))) [Fintype H]
    (qi qj qk h1 h2 h3 m12 : H)
    (hqi : (qi.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) = toMat ir hir ⟨0, 1, 0, 0⟩)
    (hqj : (qj.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) = toMat ir hir ⟨0, 0, 1, 0⟩)
    (hqk : (qk.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) = toMat ir hir ⟨0, 0, 0, 1⟩)
    (h1c : h1 * qi = qi * h1) (h2c : h2 * qj = qj * h2) (h3c : h3 * qk = qk * h3)
    (h1sq1 : h1.1 ^ 2 ≠ 1) (h1sqn1 : h1.1 ^ 2 ≠ -1)
    (h2sq1 : h2.1 ^ 2 ≠ 1) (h2sqn1 : h2.1 ^ 2 ≠ -1)
    (h3sq1 : h3.1 ^ 2 ≠ 1) (h3sqn1 : h3.1 ^ 2 ≠ -1)
    (hmJ : (fromMat ir (((m12 * qi * m12⁻¹).1 :
      Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) : Matrix (Fin 2) (Fin 2) (ZMod r))).imJ ≠ 0)
    (hmK : (fromMat ir (((m12 * qi * m12⁻¹).1 :
      Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) : Matrix (Fin 2) (Fin 2) (ZMod r))).imK ≠ 0) :
    r ∣ Fintype.card H := by
  classical
  have hr5 : 5 ≤ r := by omega
  by_contra hndvd
  have hcard_dvd_sl2 : Fintype.card H ∣ Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) := by
    simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card H
  have h5ndvdH : ¬ 5 ∣ Fintype.card H := fun h =>
    not_five_dvd_card_sl2 hr40 (dvd_trans h hcard_dvd_sl2)
  have hqif : fromMat ir (qi.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) = ⟨0, 1, 0, 0⟩ := by
    rw [hqi]; exact fromMat_toMat hr5 hir _
  have hqjf : fromMat ir (qj.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) = ⟨0, 0, 1, 0⟩ := by
    rw [hqj]; exact fromMat_toMat hr5 hir _
  have hqkf : fromMat ir (qk.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) = ⟨0, 0, 0, 1⟩ := by
    rw [hqk]; exact fromMat_toMat hr5 hir _
  have hq_sq_n1 : ∀ q : H,
      fromMat ir (q.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) = ⟨0, 1, 0, 0⟩ ∨
      fromMat ir (q.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) = ⟨0, 0, 1, 0⟩ ∨
      fromMat ir (q.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) = ⟨0, 0, 0, 1⟩ →
      q.1 ^ 2 = -1 ∧ q.1 ≠ 1 ∧ q.1 ≠ -1 := by
    intro q hqf
    have hq2f : (fromMat ir (q.1 : Matrix (Fin 2) (Fin 2) (ZMod r))) ^ 2 = -1 := by
      let ei : Quaternion (ZMod r) := ⟨0, 1, 0, 0⟩
      let ej : Quaternion (ZMod r) := ⟨0, 0, 1, 0⟩
      let ek : Quaternion (ZMod r) := ⟨0, 0, 0, 1⟩
      have hi2 : ei ^ 2 = -1 := by
        apply Quaternion.ext
        · rw [sq, Quaternion.re_mul]; dsimp [ei]; simp
        · rw [sq, Quaternion.imI_mul]; dsimp [ei]; simp
        · rw [sq, Quaternion.imJ_mul]; dsimp [ei]; simp
        · rw [sq, Quaternion.imK_mul]; dsimp [ei]; simp
      have hj2 : ej ^ 2 = -1 := by
        apply Quaternion.ext
        · rw [sq, Quaternion.re_mul]; dsimp [ej]; simp
        · rw [sq, Quaternion.imI_mul]; dsimp [ej]; simp
        · rw [sq, Quaternion.imJ_mul]; dsimp [ej]; simp
        · rw [sq, Quaternion.imK_mul]; dsimp [ej]; simp
      have hk2 : ek ^ 2 = -1 := by
        apply Quaternion.ext
        · rw [sq, Quaternion.re_mul]; dsimp [ek]; simp
        · rw [sq, Quaternion.imI_mul]; dsimp [ek]; simp
        · rw [sq, Quaternion.imJ_mul]; dsimp [ek]; simp
        · rw [sq, Quaternion.imK_mul]; dsimp [ek]; simp
      rcases hqf with h | h | h
      · rw [h]; exact hi2
      · rw [h]; exact hj2
      · rw [h]; exact hk2
    have hsqM : q.1 ^ 2 = -1 := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      have hM : ((q.1 ^ 2 : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
          Matrix (Fin 2) (Fin 2) (ZMod r)) =
          toMat ir hir ((fromMat ir (q.1 : Matrix (Fin 2) (Fin 2) (ZMod r))) ^ 2) := by
        simp [sq, RingHom.map_mul, toMat_fromMat hr5 hir]
      rw [hq2f, map_neg, RingHom.map_one] at hM
      exact congrFun (congrFun hM i) j
    refine ⟨hsqM, ?_, ?_⟩
    · intro h1
      rw [h1, one_pow] at hsqM
      exact one_ne_neg_one_sl2 hr5 hsqM
    · intro hn1
      rw [hn1, neg_one_sq] at hsqM
      exact one_ne_neg_one_sl2 hr5 hsqM
  obtain ⟨hqi_sq, hqi1, hqin1⟩ := hq_sq_n1 qi (Or.inl hqif)
  obtain ⟨hqj_sq, hqj1, hqjn1⟩ := hq_sq_n1 qj (Or.inr (Or.inl hqjf))
  obtain ⟨hqk_sq, hqk1, hqkn1⟩ := hq_sq_n1 qk (Or.inr (Or.inr hqkf))
  have hn1 : (-1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) ∈ H := by
    rw [← hqi_sq, sq]
    exact H.mul_mem qi.2 qi.2
  have hqiqj_ne : qi * qj ≠ qj * qi := by
    intro h
    have hM := congrArg (fun z : H => fromMat ir (z.1 : Matrix (Fin 2) (Fin 2) (ZMod r))) h
    change fromMat ir ((qi.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * qj.1) =
      fromMat ir ((qj.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * qi.1) at hM
    rw [fromMat_mul hr5 hir, fromMat_mul hr5 hir] at hM
    have hk := congrArg QuaternionAlgebra.imK hM
    rw [Quaternion.imK_mul, Quaternion.imK_mul, hqif, hqjf] at hk
    change (0 * 0 + 1 * 1 - 0 * 0 + 0 * 0 : ZMod r) =
      (0 * 0 + 0 * 0 - 1 * 1 + 0 * 0 : ZMod r) at hk
    have h2 : (2 : ZMod r) = 0 := by linear_combination hk
    exact two_ne_zero_zmod hr5 h2
  let negOneH : H := ⟨-1, hn1⟩
  have hnegOne_ne : negOneH ≠ 1 := by
    intro h
    exact one_ne_neg_one_sl2 hr5 (congrArg Subtype.val h).symm
  have h2dvdH : 2 ∣ Fintype.card H := by
    have hord : orderOf negOneH = 2 := by
      refine orderOf_eq_prime ?_ hnegOne_ne
      apply Subtype.ext
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [negOneH, sq]
    exact Nat.dvd_trans (dvd_of_eq hord.symm) orderOf_dvd_card
  obtain ⟨n, hn_eq⟩ := h2dvdH
  have hn_pos : 0 < n := by
    have hp : 0 < Fintype.card H := Fintype.card_pos
    omega
  let NSet : Finset H := Finset.univ.filter (fun X : H => X.1 ≠ 1 ∧ X.1 ≠ -1)
  have hNSet_card : NSet.card = Fintype.card H - 2 := by
    have hsub : ({1, negOneH} : Finset H) ⊆ Finset.univ := Finset.subset_univ _
    have hpair : ({1, negOneH} : Finset H).card = 2 :=
      Finset.card_pair hnegOne_ne.symm
    have hsdiff : NSet = Finset.univ \ {1, negOneH} := by
      ext X
      simp only [NSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, negOneH, not_or]
      rfl
    rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_univ, hpair]
  have hqi_mem_N : qi ∈ NSet := by
    simp only [NSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hqi1, hqin1⟩
  have hqj_mem_N : qj ∈ NSet := by
    simp only [NSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hqj1, hqjn1⟩
  have hqk_mem_N : qk ∈ NSet := by
    simp only [NSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hqk1, hqkn1⟩
  let SubSet : Finset (Subgroup H) := NSet.image (centH H)
  have h_cent_eq : ∀ X ∈ NSet, ∀ Y ∈ NSet, Y ∈ centH H X → centH H Y = centH H X := by
    intro X hX Y hY hYX
    simp only [NSet, Finset.mem_filter, Finset.mem_univ, true_and] at hX hY
    have htrX := trace_ne_pm_two_of_not_dvd hr5 H hn1 hndvd X hX.1 hX.2
    have htrY := trace_ne_pm_two_of_not_dvd hr5 H hn1 hndvd Y hY.1 hY.2
    exact (centralizer_eq_of_commute hr5 hir htrX.1 htrX.2 htrY.1 htrY.2
      (Subgroup.mem_centralizer_singleton_iff.mp hYX).symm).symm
  have h_NSet_part : NSet.card = ∑ C ∈ SubSet, (Fintype.card C - 2) := by
    let fiber (C : Subgroup H) : Finset H := NSet.filter (fun X => X ∈ C)
    have hbi : NSet = SubSet.biUnion fiber := by
      ext X
      simp only [Finset.mem_biUnion, SubSet, Finset.mem_image, fiber, Finset.mem_filter]
      constructor
      · intro hX
        refine ⟨centH H X, ⟨X, hX, rfl⟩, hX, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
      · rintro ⟨C, _, hX, _⟩
        exact hX
    have hdisj : (SubSet : Set (Subgroup H)).PairwiseDisjoint fiber := by
      intro C₁ hC₁ C₂ hC₂ hne
      change Disjoint (fiber C₁) (fiber C₂)
      rw [Finset.disjoint_left]
      intro X hX1 hX2
      simp only [fiber, Finset.mem_filter] at hX1 hX2
      simp only [Finset.mem_coe, SubSet, Finset.mem_image] at hC₁ hC₂
      obtain ⟨X₁, hX₁N, rfl⟩ := hC₁
      obtain ⟨X₂, hX₂N, rfl⟩ := hC₂
      have heq1 := h_cent_eq X₁ hX₁N X hX1.1 hX1.2
      have heq2 := h_cent_eq X₂ hX₂N X hX2.1 hX2.2
      exact hne (heq1.symm.trans heq2)
    rw [hbi, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun C hC => ?_
    have hn1C : negOneH ∈ C := by
      simp only [SubSet, Finset.mem_image] at hC
      obtain ⟨X₀, _, rfl⟩ := hC
      exact Subgroup.mem_centralizer_singleton_iff.mpr (by
        apply Subtype.ext
        apply Matrix.SpecialLinearGroup.ext
        intro i j
        simp [negOneH])
    let negOneC : C := ⟨negOneH, hn1C⟩
    have hnegOneC_ne : negOneC ≠ 1 := fun h => hnegOne_ne (congrArg Subtype.val h)
    have hsubC : ({1, negOneC} : Finset C) ⊆ Finset.univ := Finset.subset_univ _
    have hpairC : ({1, negOneC} : Finset C).card = 2 := Finset.card_pair hnegOneC_ne.symm
    let S_C : Finset C := Finset.univ \ {1, negOneC}
    have hSC_card : S_C.card = Fintype.card C - 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsubC, Finset.card_univ, hpairC]
    rw [← hSC_card]
    symm
    refine Finset.card_bij (fun X _ => X.1) (fun X hX => ?_) (fun _ _ _ _ h => Subtype.ext h)
      (fun Y hY => ?_)
    · simp only [S_C, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff, negOneC, negOneH] at hX
      simp only [fiber, Finset.mem_filter, NSet, Finset.mem_univ, true_and]
      exact ⟨⟨fun h1 => hX (Or.inl h1), fun hn => hX (Or.inr hn)⟩, X.2⟩
    · simp only [fiber, Finset.mem_filter, NSet, Finset.mem_univ, true_and] at hY
      refine ⟨⟨Y, hY.2⟩, ?_, rfl⟩
      simp only [S_C, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff, negOneC, negOneH]
      rintro (h | h)
      · exact hY.1.1 h
      · exact hY.1.2 h
  let conjAct (g : H) (C : Subgroup H) : Subgroup H := C.map (MulAut.conj g).toMonoidHom
  have hconjAct_sub : ∀ g : H, ∀ C ∈ SubSet, conjAct g C ∈ SubSet := by
    intro g C hC
    simp only [SubSet, Finset.mem_image] at hC ⊢
    obtain ⟨X, hXN, rfl⟩ := hC
    refine ⟨g * X * g⁻¹, ?_, show centH H (g * X * g⁻¹) = conjAct g (centH H X) from
      centH_conj H g X⟩
    simp only [NSet, Finset.mem_filter, Finset.mem_univ, true_and] at hXN ⊢
    constructor
    · intro h1
      apply hXN.1
      have hg : g * X * g⁻¹ = 1 := Subtype.ext h1
      have hX1 : X = 1 := by
        calc X = g⁻¹ * (g * X * g⁻¹) * g := by group
          _ = g⁻¹ * 1 * g := by rw [hg]
          _ = 1 := by group
      exact congrArg Subtype.val hX1
    · intro hn1'
      apply hXN.2
      have hg : g * X * g⁻¹ = negOneH := Subtype.ext hn1'
      have hX_n1 : X = negOneH := by
        have hcent : g⁻¹ * negOneH * g = negOneH := by
          apply Subtype.ext
          apply Matrix.SpecialLinearGroup.ext
          intro i j
          simp [negOneH]
        calc X = g⁻¹ * (g * X * g⁻¹) * g := by group
          _ = g⁻¹ * negOneH * g := by rw [hg]
          _ = negOneH := hcent
      exact congrArg Subtype.val hX_n1
  let orbFin (C : Subgroup H) : Finset (Subgroup H) :=
    Finset.univ.image (fun g : H => conjAct g C)
  let Orbs : Finset (Finset (Subgroup H)) := SubSet.image orbFin
  have hOrbs_sub : ∀ O ∈ Orbs, O ⊆ SubSet := by
    intro O hO C hC
    simp only [Orbs, Finset.mem_image] at hO
    obtain ⟨C₀, hC₀, rfl⟩ := hO
    simp only [orbFin, Finset.mem_image, Finset.mem_univ, true_and] at hC
    obtain ⟨g, rfl⟩ := hC
    exact hconjAct_sub g C₀ hC₀
  have hconjAct_mul : ∀ g₁ g₂ : H, ∀ C : Subgroup H,
      conjAct (g₁ * g₂) C = conjAct g₁ (conjAct g₂ C) := by
    intro g₁ g₂ C
    ext x
    simp only [conjAct, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨g₂ * w * g₂⁻¹, ⟨w, hw, rfl⟩, by group⟩
    · rintro ⟨y, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw, by group⟩
  have hconjAct_one : ∀ C : Subgroup H, conjAct 1 C = C := by
    intro C
    ext x
    simp [conjAct]
  have hOrbs_disj : (Orbs : Set (Finset (Subgroup H))).PairwiseDisjoint id := by
    intro O₁ hO₁ O₂ hO₂ hne
    change Disjoint O₁ O₂
    rw [Finset.disjoint_left]
    intro C hC1 hC2
    simp only [Finset.mem_coe, Orbs, Finset.mem_image] at hO₁ hO₂
    obtain ⟨C₁, _, rfl⟩ := hO₁
    obtain ⟨C₂, _, rfl⟩ := hO₂
    simp only [orbFin, Finset.mem_image, Finset.mem_univ, true_and] at hC1 hC2
    obtain ⟨g₁, hg₁⟩ := hC1
    obtain ⟨g₂, hg₂⟩ := hC2
    have heqC : C₁ = conjAct (g₁⁻¹ * g₂) C₂ := by
      calc C₁ = conjAct 1 C₁ := (hconjAct_one C₁).symm
        _ = conjAct (g₁⁻¹ * g₁) C₁ := by rw [inv_mul_cancel]
        _ = conjAct g₁⁻¹ (conjAct g₁ C₁) := hconjAct_mul _ _ _
        _ = conjAct g₁⁻¹ (conjAct g₂ C₂) := by rw [hg₁, hg₂]
        _ = conjAct (g₁⁻¹ * g₂) C₂ := (hconjAct_mul _ _ _).symm
    apply hne
    ext D
    simp only [orbFin, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨g * (g₁⁻¹ * g₂), ?_⟩
      rw [heqC, hconjAct_mul]
    · rintro ⟨g, rfl⟩
      refine ⟨g * (g₂⁻¹ * g₁), ?_⟩
      have heqC2 : C₂ = conjAct (g₂⁻¹ * g₁) C₁ := by
        calc C₂ = conjAct 1 C₂ := (hconjAct_one C₂).symm
          _ = conjAct (g₂⁻¹ * g₂) C₂ := by rw [inv_mul_cancel]
          _ = conjAct g₂⁻¹ (conjAct g₂ C₂) := hconjAct_mul _ _ _
          _ = conjAct g₂⁻¹ (conjAct g₁ C₁) := by rw [hg₂, hg₁]
          _ = conjAct (g₂⁻¹ * g₁) C₁ := (hconjAct_mul _ _ _).symm
      rw [heqC2, hconjAct_mul]
  have hSub_eq_biUnion : SubSet = Orbs.biUnion id := by
    ext C
    simp only [Finset.mem_biUnion, id_eq, Orbs, Finset.mem_image]
    constructor
    · intro hC
      refine ⟨orbFin C, ⟨C, hC, rfl⟩, ?_⟩
      simp only [orbFin, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨1, hconjAct_one C⟩
    · rintro ⟨O, hO, hCO⟩
      exact hOrbs_sub O (Finset.mem_image.mpr hO) hCO
  have hSub_eq_orbs_sum : ∑ C ∈ SubSet, (Fintype.card C - 2) =
      ∑ O ∈ Orbs, ∑ C ∈ O, (Fintype.card C - 2) := by
    rw [hSub_eq_biUnion, Finset.sum_biUnion hOrbs_disj]
    rfl
  have h_orb_props : ∀ C₀ ∈ SubSet,
      (∀ C ∈ orbFin C₀, Fintype.card C = Fintype.card C₀) ∧
      (orbFin C₀).card * Fintype.card (stabC H C₀) = Fintype.card H ∧
      (Fintype.card (stabC H C₀) = Fintype.card C₀ ∨
        Fintype.card (stabC H C₀) = 2 * Fintype.card C₀) ∧
      (∃ d₀ : ℕ, Fintype.card C₀ = 2 * d₀ ∧ 2 ≤ d₀ ∧ ¬ 5 ∣ d₀) ∧
      (3 * Fintype.card C₀ ≤ Fintype.card H) := by
    intro C₀ hC₀
    have hC₀' := hC₀
    simp only [SubSet, Finset.mem_image] at hC₀'
    obtain ⟨X₀, hX₀N, hX₀eq⟩ := hC₀'
    have hX₀N' := hX₀N
    simp only [NSet, Finset.mem_filter, Finset.mem_univ, true_and] at hX₀N'
    have htrX₀ := trace_ne_pm_two_of_not_dvd hr5 H hn1 hndvd X₀ hX₀N'.1 hX₀N'.2
    have hcard_eq : ∀ C ∈ orbFin C₀, Fintype.card C = Fintype.card C₀ := by
      intro C hC
      simp only [orbFin, Finset.mem_image, Finset.mem_univ, true_and] at hC
      obtain ⟨g, rfl⟩ := hC
      let eC : C₀ ≃ conjAct g C₀ :=
        { toFun := fun c => ⟨g * c.1 * g⁻¹, Subgroup.mem_map.mpr ⟨c.1, c.2, rfl⟩⟩
          invFun := fun z => ⟨g⁻¹ * z.1 * g, by
            rcases Subgroup.mem_map.mp z.2 with ⟨w, hw, hwg⟩
            have heqw : g⁻¹ * z.1 * g = w := by
              calc g⁻¹ * z.1 * g = g⁻¹ * (g * w * g⁻¹) * g := by rw [← hwg]; rfl
                _ = w := by group
            rw [heqw]
            exact hw⟩
          left_inv := fun c => Subtype.ext (by group)
          right_inv := fun z => Subtype.ext (by group) }
      exact (Fintype.card_congr eC).symm
    have hstab_mul : (orbFin C₀).card * Fintype.card (stabC H C₀) = Fintype.card H := by
      let fib (C : Subgroup H) : Finset H := Finset.univ.filter (fun g : H => conjAct g C₀ = C)
      have huniv : (Finset.univ : Finset H) = (orbFin C₀).biUnion fib := by
        ext g
        simp only [Finset.mem_univ, Finset.mem_biUnion, orbFin, Finset.mem_image, true_and,
          fib, Finset.mem_filter, true_iff]
        exact ⟨conjAct g C₀, ⟨g, rfl⟩, rfl⟩
      have hdisj_fib : (orbFin C₀ : Set (Subgroup H)).PairwiseDisjoint fib := by
        intro A _ B _ hne
        change Disjoint (fib A) (fib B)
        rw [Finset.disjoint_left]
        intro g hg1 hg2
        simp only [fib, Finset.mem_filter] at hg1 hg2
        exact hne (hg1.2.symm.trans hg2.2)
      have hfib_card : ∀ C ∈ orbFin C₀, (fib C).card = Fintype.card (stabC H C₀) := by
        intro C hC
        simp only [orbFin, Finset.mem_image, Finset.mem_univ, true_and] at hC
        obtain ⟨g₀, rfl⟩ := hC
        symm
        refine Finset.card_bij (fun s _ => g₀ * s.1) (fun s _ => ?_)
          (fun _ _ _ _ h => Subtype.ext (mul_left_cancel h)) (fun g hg => ?_)
        · simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hconjAct_mul]
          have hs : conjAct s.1 C₀ = C₀ := s.2
          rw [hs]
        · simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hg
          have hs : g₀⁻¹ * g ∈ stabC H C₀ := by
            change conjAct (g₀⁻¹ * g) C₀ = C₀
            calc conjAct (g₀⁻¹ * g) C₀ = conjAct g₀⁻¹ (conjAct g C₀) := hconjAct_mul _ _ _
              _ = conjAct g₀⁻¹ (conjAct g₀ C₀) := by rw [hg]
              _ = conjAct (g₀⁻¹ * g₀) C₀ := (hconjAct_mul _ _ _).symm
              _ = C₀ := by rw [inv_mul_cancel, hconjAct_one]
          refine ⟨⟨g₀⁻¹ * g, hs⟩, Finset.mem_univ _, by group⟩
      have hU : Fintype.card H = ∑ C ∈ orbFin C₀, Fintype.card (stabC H C₀) := by
        rw [← Finset.card_univ, huniv, Finset.card_biUnion hdisj_fib]
        exact Finset.sum_congr rfl hfib_card
      rw [hU, Finset.sum_const, smul_eq_mul]
    have hstab_or : Fintype.card (stabC H C₀) = Fintype.card C₀ ∨
        Fintype.card (stabC H C₀) = 2 * Fintype.card C₀ := by
      rw [← hX₀eq]
      simpa [Nat.card_eq_fintype_card] using stabC_card_eq_or_two_mul hr5 hir htrX₀.1 htrX₀.2
    have hd_prop : ∃ d₀ : ℕ, Fintype.card C₀ = 2 * d₀ ∧ 2 ≤ d₀ ∧ ¬ 5 ∣ d₀ := by
      have hn1C₀ : negOneH ∈ C₀ := by
        rw [← hX₀eq]
        exact Subgroup.mem_centralizer_singleton_iff.mpr (by
          apply Subtype.ext; apply Matrix.SpecialLinearGroup.ext; intro i j; simp [negOneH])
      let negOneC₀ : C₀ := ⟨negOneH, hn1C₀⟩
      have hnegOneC₀_ne : negOneC₀ ≠ 1 := fun h => hnegOne_ne (congrArg Subtype.val h)
      have h2dvdC₀ : 2 ∣ Fintype.card C₀ := by
        have hord : orderOf negOneC₀ = 2 := by
          refine orderOf_eq_prime ?_ hnegOneC₀_ne
          apply Subtype.ext; apply Subtype.ext; apply Matrix.SpecialLinearGroup.ext
          intro i j; fin_cases i <;> fin_cases j <;> simp [negOneC₀, negOneH, sq]
        exact Nat.dvd_trans (dvd_of_eq hord.symm) orderOf_dvd_card
      obtain ⟨d₀, hd₀_eq⟩ := h2dvdC₀
      have hX₀C₀ : X₀ ∈ C₀ := by
        rw [← hX₀eq]
        exact Subgroup.mem_centralizer_singleton_iff.mpr rfl
      have hthree : ({1, negOneC₀, ⟨X₀, hX₀C₀⟩} : Finset C₀).card = 3 := by
        have h1X : (1 : C₀) ≠ ⟨X₀, hX₀C₀⟩ := fun h => hX₀N'.1 (congrArg (fun z : C₀ => z.1.1) h).symm
        have hnX : negOneC₀ ≠ ⟨X₀, hX₀C₀⟩ := fun h => hX₀N'.2 (congrArg (fun z : C₀ => z.1.1) h).symm
        rw [Finset.card_insert_of_notMem, Finset.card_pair hnX]
        simp [hnegOneC₀_ne.symm, h1X]
      have hcard_ge3 : 3 ≤ Fintype.card C₀ := by
        calc 3 = ({1, negOneC₀, ⟨X₀, hX₀C₀⟩} : Finset C₀).card := hthree.symm
          _ ≤ (Finset.univ : Finset C₀).card := Finset.card_le_univ _
          _ = Fintype.card C₀ := Finset.card_univ
      have h5nd : ¬ 5 ∣ d₀ := by
        intro h5
        have hdvdC : Fintype.card C₀ ∣ Fintype.card H := by
          simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card C₀
        exact h5ndvdH (dvd_trans (dvd_mul_of_dvd_right h5 2) (hd₀_eq ▸ hdvdC))
      exact ⟨d₀, hd₀_eq, by omega, h5nd⟩
    have hidx3 : 3 * Fintype.card C₀ ≤ Fintype.card H := by
      have hdvdC : Fintype.card C₀ ∣ Fintype.card H := by
        simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card C₀
      obtain ⟨idx, hidx⟩ := hdvdC
      have hidx_ne1 : idx ≠ 1 := by
        intro h
        rw [h, mul_one] at hidx
        have htop : (C₀ : Subgroup H) = ⊤ :=
          Subgroup.eq_top_of_card_eq _ (by simpa [Nat.card_eq_fintype_card] using hidx.symm)
        have hqiC : qi ∈ C₀ := by rw [htop]; trivial
        have hqjC : qj ∈ C₀ := by rw [htop]; trivial
        rw [← hX₀eq] at hqiC hqjC
        have hcomm : (⟨qi, hqiC⟩ : centH H X₀) * ⟨qj, hqjC⟩ = ⟨qj, hqjC⟩ * ⟨qi, hqiC⟩ :=
          centralizer_comm hr5 hir htrX₀.1 htrX₀.2 ⟨qi, hqiC⟩ ⟨qj, hqjC⟩
        exact hqiqj_ne (congrArg Subtype.val hcomm)
      have hidx_ne2 : idx ≠ 2 := by
        intro h
        rw [h, mul_comm, ← hX₀eq] at hidx
        apply not_index_two_cent hr5 hir hn1 hndvd hX₀N'.1 hX₀N'.2 hqiqj_ne
          h1c h2c h1sq1 h1sqn1 h2sq1 h2sqn1
        simpa [Nat.card_eq_fintype_card] using hidx
      have hidx_pos : 0 < idx := by
        have hp : 0 < Fintype.card H := Fintype.card_pos
        rcases idx with _ | _
        · simp at hidx
        · omega
      have hidx3 : 3 ≤ idx := by omega
      calc 3 * Fintype.card C₀ ≤ idx * Fintype.card C₀ := Nat.mul_le_mul_right _ hidx3
        _ = Fintype.card H := by rw [mul_comm, ← hidx]
    exact ⟨hcard_eq, hstab_mul, hstab_or, hd_prop, hidx3⟩
  -- Wait: let's extract per-orbit invariants and derive contradiction cleanly
  have hOrbs_data : ∀ O ∈ Orbs, ∃ (dO eO : ℕ),
      2 ≤ dO ∧ ¬ 5 ∣ dO ∧ (eO = 1 ∨ eO = 2) ∧
      n = O.card * eO * dO ∧ 3 ≤ O.card * eO ∧
      ∑ C ∈ O, (Fintype.card C - 2) = O.card * (2 * dO - 2) ∧
      (∀ C ∈ O, Fintype.card C = 2 * dO) := by
    intro O hO
    have hO' := hO
    simp only [Orbs, Finset.mem_image] at hO'
    obtain ⟨C₀, hC₀Sub, rfl⟩ := hO'
    obtain ⟨hcard_eq, hstab_mul, hstab_or, ⟨dO, hdOeq, hdO2, hdO5⟩, hidx3⟩ := h_orb_props C₀ hC₀Sub
    have heO : ∃ eO : ℕ, (eO = 1 ∨ eO = 2) ∧ Fintype.card (stabC H C₀) = eO * Fintype.card C₀ := by
      rcases hstab_or with h | h
      · exact ⟨1, Or.inl rfl, by simpa using h⟩
      · exact ⟨2, Or.inr rfl, h⟩
    obtain ⟨eO, heO12, hstabe⟩ := heO
    have hneq : n = (orbFin C₀).card * eO * dO := by
      have h1 : 2 * n = (orbFin C₀).card * (eO * (2 * dO)) := by
        rw [← hn_eq, ← hstab_mul, hstabe, hdOeq]
      have h2 : 2 * n = 2 * ((orbFin C₀).card * eO * dO) := by
        rw [h1]; ring
      exact mul_left_cancel₀ (by decide : 2 ≠ 0) h2
    have hidx3' : 3 ≤ (orbFin C₀).card * eO := by
      have h1 : 3 * (2 * dO) ≤ (orbFin C₀).card * eO * (2 * dO) := by
        calc 3 * (2 * dO) = 3 * Fintype.card C₀ := by rw [hdOeq]
          _ ≤ Fintype.card H := hidx3
          _ = 2 * n := hn_eq
          _ = 2 * ((orbFin C₀).card * eO * dO) := by rw [hneq]
          _ = (orbFin C₀).card * eO * (2 * dO) := by ring
      exact Nat.le_of_mul_le_mul_right h1 (by omega)
    have hsumO : ∑ C ∈ orbFin C₀, (Fintype.card C - 2) = (orbFin C₀).card * (2 * dO - 2) := by
      calc ∑ C ∈ orbFin C₀, (Fintype.card C - 2)
          = ∑ _C ∈ orbFin C₀, (2 * dO - 2) :=
            Finset.sum_congr rfl fun C hC => by rw [hcard_eq C hC, hdOeq]
        _ = (orbFin C₀).card * (2 * dO - 2) := Finset.sum_const _
    have hcardO : ∀ C ∈ orbFin C₀, Fintype.card C = 2 * dO := fun C hC => by
      rw [hcard_eq C hC, hdOeq]
    exact ⟨dO, eO, hdO2, hdO5, heO12, hneq, hidx3', hsumO, hcardO⟩
  let dOf (O : Finset (Subgroup H)) : ℕ :=
    if hO : O ∈ Orbs then (hOrbs_data O hO).choose else 2
  let eOf (O : Finset (Subgroup H)) : ℕ :=
    if hO : O ∈ Orbs then (hOrbs_data O hO).choose_spec.choose else 1
  have hO_spec : ∀ O ∈ Orbs,
      2 ≤ dOf O ∧ ¬ 5 ∣ dOf O ∧ (eOf O = 1 ∨ eOf O = 2) ∧
      n = O.card * eOf O * dOf O ∧ 3 ≤ O.card * eOf O ∧
      ∑ C ∈ O, (Fintype.card C - 2) = O.card * (2 * dOf O - 2) ∧
      (∀ C ∈ O, Fintype.card C = 2 * dOf O) := by
    intro O hO
    simp only [dOf, eOf, dif_pos hO]
    exact (hOrbs_data O hO).choose_spec.choose_spec
  have hsum_nat : 2 * n - 2 = ∑ O ∈ Orbs, O.card * (2 * dOf O - 2) := by
    calc 2 * n - 2 = Fintype.card H - 2 := by rw [hn_eq]
      _ = NSet.card := hNSet_card.symm
      _ = ∑ C ∈ SubSet, (Fintype.card C - 2) := h_NSet_part
      _ = ∑ O ∈ Orbs, ∑ C ∈ O, (Fintype.card C - 2) := hSub_eq_orbs_sum
      _ = ∑ O ∈ Orbs, O.card * (2 * dOf O - 2) :=
          Finset.sum_congr rfl fun O hO => (hO_spec O hO).2.2.2.2.2.1
  have hsum_nat' : n - 1 = ∑ O ∈ Orbs, O.card * (dOf O - 1) := by
    have h2 : 2 * (n - 1) = 2 * ∑ O ∈ Orbs, O.card * (dOf O - 1) := by
      have hl : 2 * (n - 1) = 2 * n - 2 := by omega
      have hr : 2 * ∑ O ∈ Orbs, O.card * (dOf O - 1) =
          ∑ O ∈ Orbs, O.card * (2 * dOf O - 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun O hO => ?_
        have hd2 := (hO_spec O hO).1
        have hsub : 2 * (dOf O - 1) = 2 * dOf O - 2 := by omega
        calc 2 * (O.card * (dOf O - 1)) = O.card * (2 * (dOf O - 1)) := by ring
          _ = O.card * (2 * dOf O - 2) := by rw [hsub]
      rw [hl, hr, hsum_nat]
    exact mul_left_cancel₀ (by decide : 2 ≠ 0) h2
  have hsum_rat : (1 : ℚ) - 1 / (n : ℚ) =
      ∑ O ∈ Orbs, (1 / (eOf O : ℚ)) * (1 - 1 / (dOf O : ℚ)) := by
    have hnat_q : ((n - 1 : ℕ) : ℚ) = ∑ O ∈ Orbs, ((O.card * (dOf O - 1) : ℕ) : ℚ) := by
      exact_mod_cast hsum_nat'
    have h1q : (n : ℚ) - 1 = ∑ O ∈ Orbs, (O.card : ℚ) * ((dOf O : ℚ) - 1) := by
      have hcastL : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
        rw [Nat.cast_sub hn_pos, Nat.cast_one]
      have hcastR : ∑ O ∈ Orbs, ((O.card * (dOf O - 1) : ℕ) : ℚ) =
          ∑ O ∈ Orbs, (O.card : ℚ) * ((dOf O : ℚ) - 1) := by
        refine Finset.sum_congr rfl fun O hO => ?_
        have hd2 := (hO_spec O hO).1
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ dOf O), Nat.cast_one]
      linarith
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    calc (1 : ℚ) - 1 / (n : ℚ) = ((n : ℚ) - 1) / (n : ℚ) := by field_simp
      _ = (∑ O ∈ Orbs, (O.card : ℚ) * ((dOf O : ℚ) - 1)) / (n : ℚ) := by rw [h1q]
      _ = ∑ O ∈ Orbs, ((O.card : ℚ) * ((dOf O : ℚ) - 1)) / (n : ℚ) := Finset.sum_div _ _ _
      _ = ∑ O ∈ Orbs, (1 / (eOf O : ℚ)) * (1 - 1 / (dOf O : ℚ)) := by
          refine Finset.sum_congr rfl fun O hO => ?_
          obtain ⟨hd2, _, he12, hneq, _, _, _⟩ := hO_spec O hO
          have hnq : (n : ℚ) = (O.card : ℚ) * (eOf O : ℚ) * (dOf O : ℚ) := by
            exact_mod_cast hneq
          have hd0 : (dOf O : ℚ) ≠ 0 := by positivity
          have he0 : (eOf O : ℚ) ≠ 0 := by rcases he12 with h | h <;> rw [h] <;> norm_num
          have hOc0 : (O.card : ℚ) ≠ 0 := by
            intro h
            rw [h, zero_mul, zero_mul] at hnq
            exact hn0 hnq
          rw [hnq]
          field_simp
  have hterm_ge : ∀ O ∈ Orbs, (1 / 4 : ℚ) ≤ (1 / (eOf O : ℚ)) * (1 - 1 / (dOf O : ℚ)) := by
    intro O hO
    obtain ⟨hd2, _, he12, _, _, _, _⟩ := hO_spec O hO
    have hdq : (2 : ℚ) ≤ (dOf O : ℚ) := by exact_mod_cast hd2
    have h1d : (1 / 2 : ℚ) ≤ 1 - 1 / (dOf O : ℚ) := by
      have : 1 / (dOf O : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hdq
      linarith
    have heq : (1 / 2 : ℚ) ≤ 1 / (eOf O : ℚ) := by
      rcases he12 with h | h <;> rw [h] <;> norm_num
    nlinarith
  have hOrbs_le3 : Orbs.card ≤ 3 := by
    have hlow : (Orbs.card : ℚ) * (1 / 4 : ℚ) ≤ 1 - 1 / (n : ℚ) := by
      calc (Orbs.card : ℚ) * (1 / 4 : ℚ) = ∑ _O ∈ Orbs, (1 / 4 : ℚ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ O ∈ Orbs, (1 / (eOf O : ℚ)) * (1 - 1 / (dOf O : ℚ)) :=
            Finset.sum_le_sum hterm_ge
        _ = 1 - 1 / (n : ℚ) := hsum_rat.symm
    have hnpos : (0 : ℚ) < 1 / (n : ℚ) := by positivity
    have hlt : (Orbs.card : ℚ) < 4 := by linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
  have hOrbs_ge1 : 1 ≤ Orbs.card := by
    have hne : Orbs.Nonempty := ⟨orbFin (centH H qi), Finset.mem_image.mpr
      ⟨centH H qi, Finset.mem_image.mpr ⟨qi, hqi_mem_N, rfl⟩, rfl⟩⟩
    exact Finset.Nonempty.card_pos hne
  have h_cent_mem_Orbs : ∀ q ∈ NSet, ∃ O ∈ Orbs, centH H q ∈ O := by
    intro q hqN
    have hSub : centH H q ∈ SubSet := Finset.mem_image.mpr ⟨q, hqN, rfl⟩
    rw [hSub_eq_biUnion, Finset.mem_biUnion] at hSub
    obtain ⟨O, hO, hqO⟩ := hSub
    exact ⟨O, hO, hqO⟩
  have h_two_dvd_d_ge4 : ∀ (q h : H), q.1 ^ 2 = -1 → q.1 ≠ 1 → q.1 ≠ -1 →
      h * q = q * h → h.1 ^ 2 ≠ 1 → h.1 ^ 2 ≠ -1 →
      ∀ O ∈ Orbs, centH H q ∈ O → 2 ∣ dOf O ∧ 4 ≤ dOf O := by
    intro q h hqsq hq1 _ hcom hsq1 hsqn1 O hO hqO
    have hcard_q : Nat.card (centH H q) = 2 * dOf O := by
      rw [Nat.card_eq_fintype_card]
      exact (hO_spec O hO).2.2.2.2.2.2 _ hqO
    exact two_dvd_d_ge4 hr5 hir q h hqsq hq1 hcom hsq1 hsqn1 (dOf O) (hO_spec O hO).1 hcard_q
  have h_ex4 : ∃ O ∈ Orbs, 2 ∣ dOf O ∧ 4 ≤ dOf O := by
    obtain ⟨Oqi, hOqi_mem, hqiO⟩ := h_cent_mem_Orbs qi hqi_mem_N
    exact ⟨Oqi, hOqi_mem, h_two_dvd_d_ge4 qi h1 hqi_sq hqi1 hqin1 h1c h1sq1 h1sqn1 Oqi hOqi_mem hqiO⟩
  have hO_abs : ∀ O ∈ Orbs, 2 ≤ dOf O ∧ ¬ 5 ∣ dOf O ∧ (eOf O = 1 ∨ eOf O = 2) ∧
      n = O.card * eOf O * dOf O ∧ 3 ≤ O.card * eOf O := fun O hO =>
    let hs := hO_spec O hO
    ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩
  by_cases hle2 : Orbs.card ≤ 2
  · obtain ⟨O, hO, _, hge4⟩ := h_ex4
    exact kd_orbs_card_one_two Orbs Finset.card dOf eOf n hn_pos hO_abs hsum_rat ⟨O, hO, hge4⟩
      hle2 hOrbs_ge1
  · have hc3 : Orbs.card = 3 := by omega
    obtain ⟨O_four, hO_four, _, hO_four_card, _, huniq⟩ :=
      kd_orbs_card_three Orbs Finset.card dOf eOf n hn_pos hO_abs hsum_rat hterm_ge h_ex4 hc3
    obtain ⟨Oqi, hOqi_mem, hqiO⟩ := h_cent_mem_Orbs qi hqi_mem_N
    obtain ⟨Oqj, hOqj_mem, hqjO⟩ := h_cent_mem_Orbs qj hqj_mem_N
    obtain ⟨Oqk, hOqk_mem, hqkO⟩ := h_cent_mem_Orbs qk hqk_mem_N
    have hqi_eq : Oqi = O_four := huniq Oqi hOqi_mem
      (h_two_dvd_d_ge4 qi h1 hqi_sq hqi1 hqin1 h1c h1sq1 h1sqn1 Oqi hOqi_mem hqiO)
    have hqj_eq : Oqj = O_four := huniq Oqj hOqj_mem
      (h_two_dvd_d_ge4 qj h2 hqj_sq hqj1 hqjn1 h2c h2sq1 h2sqn1 Oqj hOqj_mem hqjO)
    have hqk_eq : Oqk = O_four := huniq Oqk hOqk_mem
      (h_two_dvd_d_ge4 qk h3 hqk_sq hqk1 hqkn1 h3c h3sq1 h3sqn1 Oqk hOqk_mem hqkO)
    have hqi_y : centH H qi ∈ O_four := hqi_eq ▸ hqiO
    have hqj_y : centH H qj ∈ O_four := hqj_eq ▸ hqjO
    have hqk_y : centH H qk ∈ O_four := hqk_eq ▸ hqkO
    have h_orb_qi : orbFin (centH H qi) = O_four := by
      have hOy' := hO_four
      simp only [Orbs, Finset.mem_image] at hOy'
      obtain ⟨C₀, _, hC₀eq⟩ := hOy'
      rw [← hC₀eq] at hqi_y ⊢
      simp only [orbFin, Finset.mem_image, Finset.mem_univ, true_and] at hqi_y
      obtain ⟨g₀, hg₀⟩ := hqi_y
      ext D
      simp only [orbFin, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨g * g₀, by rw [← hg₀, hconjAct_mul]⟩
      · rintro ⟨g, rfl⟩
        refine ⟨g * g₀⁻¹, ?_⟩
        have hC₀ : C₀ = conjAct g₀⁻¹ (centH H qi) := by
          calc C₀ = conjAct (g₀⁻¹ * g₀) C₀ := by rw [inv_mul_cancel, hconjAct_one]
            _ = conjAct g₀⁻¹ (conjAct g₀ C₀) := hconjAct_mul _ _ _
            _ = conjAct g₀⁻¹ (centH H qi) := by rw [hg₀]
        rw [hC₀, hconjAct_mul]
    have hm12_C : centH H (m12 * qi * m12⁻¹) ∈ O_four := by
      rw [← h_orb_qi, centH_conj]
      exact Finset.mem_image.mpr ⟨m12, Finset.mem_univ _, rfl⟩
    exact kd_card_three_contra hr5 hir H qi qj qk m12 hqif hqjf hqkf hmJ hmK hqiqj_ne
      O_four hO_four_card hqi_y hqj_y hqk_y hm12_C

end GroupSL2

section Endgame

private def qS {R : Type*} [CommRing R] (s : R) : Quaternion R := ⟨s, 0, 0, 0⟩

private lemma q_normSq_mul {R : Type*} [CommRing R] (a b : Quaternion R) :
    Quaternion.normSq (a * b) = Quaternion.normSq a * Quaternion.normSq b :=
  map_mul Quaternion.normSq a b

private lemma q_normSq_pow {R : Type*} [CommRing R] (a : Quaternion R) (k : ℕ) :
    Quaternion.normSq (a ^ k) = Quaternion.normSq a ^ k :=
  map_pow Quaternion.normSq a k

private lemma q_conj_re_zero (q v : Quaternion ℤ) (hv : v.re = 0) :
    (q * v * star q).re = 0 := by
  have hsv : star v = -v := by
    apply Quaternion.ext
    · rw [Quaternion.re_star, Quaternion.re_neg, hv, neg_zero]
    · rw [Quaternion.imI_star, Quaternion.imI_neg]
    · rw [Quaternion.imJ_star, Quaternion.imJ_neg]
    · rw [Quaternion.imK_star, Quaternion.imK_neg]
  have hstar : star (q * v * star q) = -(q * v * star q) := by
    calc star (q * v * star q) = star (star q) * star (q * v) := star_mul _ _
      _ = q * (star v * star q) := by rw [star_star, star_mul]
      _ = q * ((-v) * star q) := by rw [hsv]
      _ = -(q * v * star q) := by rw [neg_mul, mul_neg, mul_assoc]
  have hre := congrArg QuaternionAlgebra.re hstar
  rw [Quaternion.re_star, Quaternion.re_neg] at hre
  omega

private lemma qS_pow {R : Type*} [CommRing R] (s : R) (k : ℕ) :
    qS s ^ k = qS (s ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    apply Quaternion.ext <;> simp [qS, Quaternion.re_one, Quaternion.imI_one,
      Quaternion.imJ_one, Quaternion.imK_one]
  | succ k ih =>
    rw [pow_succ, ih]
    apply Quaternion.ext
    · rw [Quaternion.re_mul]; dsimp [qS]; rw [← pow_succ]; ring
    · rw [Quaternion.imI_mul]; dsimp [qS]; ring
    · rw [Quaternion.imJ_mul]; dsimp [qS]; ring
    · rw [Quaternion.imK_mul]; dsimp [qS]; ring

private lemma q_mul_qS {R : Type*} [CommRing R] (q : Quaternion R) (s : R) :
    q * qS s = ⟨q.re * s, q.imI * s, q.imJ * s, q.imK * s⟩ := by
  apply Quaternion.ext
  · rw [Quaternion.re_mul]; dsimp [qS]; ring
  · rw [Quaternion.imI_mul]; dsimp [qS]; ring
  · rw [Quaternion.imJ_mul]; dsimp [qS]; ring
  · rw [Quaternion.imK_mul]; dsimp [qS]; ring

private lemma qS_mul {R : Type*} [CommRing R] (a b : R) :
    qS a * qS b = qS (a * b) := by
  apply Quaternion.ext
  · rw [Quaternion.re_mul]; dsimp [qS]; ring
  · rw [Quaternion.imI_mul]; dsimp [qS]; ring
  · rw [Quaternion.imJ_mul]; dsimp [qS]; ring
  · rw [Quaternion.imK_mul]; dsimp [qS]; ring

private lemma qS_comm {R : Type*} [CommRing R] (s : R) (z : Quaternion R) :
    Commute (qS s) z := by
  change qS s * z = z * qS s
  apply Quaternion.ext
  · rw [Quaternion.re_mul, Quaternion.re_mul]; dsimp [qS]; ring
  · rw [Quaternion.imI_mul, Quaternion.imI_mul]; dsimp [qS]; ring
  · rw [Quaternion.imJ_mul, Quaternion.imJ_mul]; dsimp [qS]; ring
  · rw [Quaternion.imK_mul, Quaternion.imK_mul]; dsimp [qS]; ring

private lemma qCast_mk {r : ℕ} (a b c d : ℤ) :
    qCast (r := r) (⟨a, b, c, d⟩ : Quaternion ℤ) =
      (⟨(a : ZMod r), (b : ZMod r), (c : ZMod r), (d : ZMod r)⟩ : Quaternion (ZMod r)) := by
  let x : Quaternion ℤ := ⟨a, b, c, d⟩
  apply Quaternion.ext
  · exact qCast_re x
  · exact qCast_imI x
  · exact qCast_imJ x
  · exact qCast_imK x

private lemma qCast_qS {r : ℕ} (s : ℤ) :
    qCast (r := r) (qS s) = qS (s : ZMod r) := by
  dsimp [qS]
  rw [qCast_mk, Int.cast_zero]

lemma trace_eq_two_of_orderOf_prime {r : ℕ} [Fact r.Prime] (hr5 : 5 ≤ r)
    {ir : ZMod r} (hir : ir ^ 2 = -1)
    (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) (hord : orderOf A = r) :
    Matrix.trace (A : Matrix (Fin 2) (Fin 2) (ZMod r)) = 2 := by
  by_cases htr2 : Matrix.trace (A : Matrix (Fin 2) (Fin 2) (ZMod r)) = 2
  · exact htr2
  by_cases htrn2 : Matrix.trace (A : Matrix (Fin 2) (Fin 2) (ZMod r)) = -2
  · exfalso
    let M : Matrix (Fin 2) (Fin 2) (ZMod r) := (A : Matrix (Fin 2) (Fin 2) (ZMod r))
    let X : Matrix (Fin 2) (Fin 2) (ZMod r) := M + 1
    have hX2 : X * X = 0 := by
      have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
        have h := A.det_coe; rw [Matrix.det_fin_two] at h; exact h
      have htr : M 0 0 + M 1 1 = -2 := by
        simpa [M, Matrix.trace_fin_two] using htrn2
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [X, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination M 0 0 * htr - hdet
      · linear_combination M 0 1 * htr
      · linear_combination M 1 0 * htr
      · linear_combination M 1 1 * htr - hdet
    have hpow : ∀ k : ℕ, (1 - X) ^ k = 1 - (k : ZMod r) • X := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_add _ k 1, pow_one, ih, sub_mul, one_mul, mul_sub, mul_one,
          smul_mul_assoc, hX2, smul_zero, sub_zero,
          Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        abel
    have hneg_r : (-M) ^ r = 1 := by
      have h1X : 1 - X = -M := by simp [X]
      have h := hpow r
      rw [h1X, ZMod.natCast_self, zero_smul, sub_zero] at h
      exact h
    have hr_odd : Odd r := (Fact.out : r.Prime).odd_of_ne_two (by omega)
    have hAr : A ^ r = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hord)
    have hMr : M ^ r = 1 := by
      change ((A ^ r : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
        Matrix (Fin 2) (Fin 2) (ZMod r)) = 1
      rw [hAr]; rfl
    have hneg_M : (-M) ^ r = -1 := by
      rw [← neg_one_smul (ZMod r) M, smul_pow, hr_odd.neg_one_pow, hMr, neg_one_smul]
    have heq : (-1 : Matrix (Fin 2) (Fin 2) (ZMod r)) = 1 := hneg_M.symm.trans hneg_r
    have h00 := congrFun (congrFun heq 0) 0
    simp only [Matrix.neg_apply, Matrix.one_apply_eq] at h00
    exact neg_one_ne_one_zmod hr5 h00
  · exfalso
    let q : Quaternion (ZMod r) := fromMat ir (A : Matrix (Fin 2) (Fin 2) (ZMod r))
    have hq_pow : ∀ k : ℕ, q ^ k = fromMat ir ((A ^ k : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
        Matrix (Fin 2) (Fin 2) (ZMod r)) := by
      intro k
      induction k with
      | zero => simp [q, fromMat_one hr5 hir]
      | succ k ih =>
        rw [pow_succ, ih]
        change fromMat ir _ * fromMat ir _ = fromMat ir ((A ^ k * A :
          Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) : Matrix (Fin 2) (Fin 2) (ZMod r))
        rw [← fromMat_mul hr5 hir]
        rfl
    have hAr : A ^ r = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hord)
    have hq_r : q ^ r = 1 := by
      rw [hq_pow r, hAr, Matrix.SpecialLinearGroup.coe_one, fromMat_one hr5 hir]
    let c : Quaternion (ZMod r) := qS q.re
    let u : Quaternion (ZMod r) := ⟨0, q.imI, q.imJ, q.imK⟩
    have hq_uc : q = u + c := by
      apply Quaternion.ext
      · change q.re = u.re + c.re; dsimp [c, u, qS]; ring
      · change q.imI = u.imI + c.imI; dsimp [c, u, qS]; ring
      · change q.imJ = u.imJ + c.imJ; dsimp [c, u, qS]; ring
      · change q.imK = u.imK + c.imK; dsimp [c, u, qS]; ring
    have hcomm : Commute u c := (qS_comm q.re u).symm
    let s0 : ZMod r := q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2
    have hs0 : s0 ≠ 0 := im_normSq_ne_zero_of_trace hr5 hir A htr2 htrn2
    have hu2 : u ^ 2 = qS (-s0) := by
      apply Quaternion.ext
      · rw [sq, Quaternion.re_mul]; dsimp [u, s0, qS]; ring
      · rw [sq, Quaternion.imI_mul]; dsimp [u, qS]; ring
      · rw [sq, Quaternion.imJ_mul]; dsimp [u, qS]; ring
      · rw [sq, Quaternion.imK_mul]; dsimp [u, qS]; ring
    have hbinom := hcomm.add_pow r
    rw [← hq_uc, hq_r] at hbinom
    have hzero_term : ∀ m ∈ Finset.range (r - 1),
        u ^ (m + 1) * c ^ (r - (m + 1)) * ((r.choose (m + 1) : ℕ) : Quaternion (ZMod r)) = 0 := by
      intro m hm
      rw [Finset.mem_range] at hm
      have hdvd : r ∣ r.choose (m + 1) :=
        Nat.Prime.dvd_choose_self Fact.out (by omega) (by omega)
      obtain ⟨t, ht⟩ := hdvd
      have hcast0 : ((r.choose (m + 1) : ℕ) : Quaternion (ZMod r)) = 0 := by
        rw [ht]
        apply Quaternion.ext
        · change ((r * t : ℕ) : ZMod r) = 0; push_cast; rw [ZMod.natCast_self, zero_mul]
        · rfl
        · rfl
        · rfl
      rw [hcast0, mul_zero]
    have hr1 : 1 ≤ r := by omega
    rw [Finset.sum_range_succ] at hbinom
    have hr_rng : Finset.range r = Finset.range ((r - 1) + 1) := by congr 1; omega
    rw [hr_rng, Finset.sum_range_succ'] at hbinom
    have hmid : ∑ m ∈ Finset.range (r - 1),
        u ^ (m + 1) * c ^ (r - (m + 1)) * ((r.choose (m + 1) : ℕ) : Quaternion (ZMod r)) = 0 :=
      Finset.sum_eq_zero hzero_term
    simp only [pow_zero, one_mul, mul_one, Nat.sub_zero, Nat.sub_self, Nat.choose_zero_right,
      Nat.cast_one] at hbinom
    rw [Nat.choose_self, Nat.cast_one, mul_one] at hbinom
    have hbinom' : (1 : Quaternion (ZMod r)) = c ^ r + u ^ r := by
      rw [hmid, zero_add] at hbinom
      exact hbinom
    have hu_odd : ∀ k : ℕ, u ^ (2 * k + 1) = qS ((-s0) ^ k) * u := by
      intro k
      induction k with
      | zero =>
        simp only [mul_zero, zero_add, pow_one, pow_zero]
        apply Quaternion.ext
        · rw [Quaternion.re_mul]; dsimp [qS, u]; ring
        · rw [Quaternion.imI_mul]; dsimp [qS, u]; ring
        · rw [Quaternion.imJ_mul]; dsimp [qS, u]; ring
        · rw [Quaternion.imK_mul]; dsimp [qS, u]; ring
      | succ k ih =>
        have hstep : u ^ (2 * (k + 1) + 1) = u ^ 2 * u ^ (2 * k + 1) := by
          rw [← pow_add, show 2 + (2 * k + 1) = 2 * (k + 1) + 1 by omega]
        rw [hstep, ih, hu2, ← mul_assoc]
        congr 1
        apply Quaternion.ext
        · rw [Quaternion.re_mul]; dsimp [qS]; rw [pow_succ']; ring
        · rw [Quaternion.imI_mul]; dsimp [qS]; ring
        · rw [Quaternion.imJ_mul]; dsimp [qS]; ring
        · rw [Quaternion.imK_mul]; dsimp [qS]; ring
    have hr_odd : Odd r := (Fact.out : r.Prime).odd_of_ne_two (by omega)
    obtain ⟨k, hk⟩ := hr_odd
    have hcr_pow : c ^ r = c ^ (2 * k + 1) := congrArg (c ^ ·) hk
    have hur_pow : u ^ r = u ^ (2 * k + 1) := congrArg (u ^ ·) hk
    rw [hcr_pow, hur_pow] at hbinom'
    dsimp [c] at hbinom'
    rw [qS_pow, hu_odd k] at hbinom'
    let coef : ZMod r := (-s0) ^ k
    have hcoef0 : coef ≠ 0 := pow_ne_zero k (neg_ne_zero.mpr hs0)
    have hi := congrArg QuaternionAlgebra.imI hbinom'
    have hj := congrArg QuaternionAlgebra.imJ hbinom'
    have hk' := congrArg QuaternionAlgebra.imK hbinom'
    have hi_add : (qS (q.re ^ (2 * k + 1)) + qS coef * u).imI =
        (qS (q.re ^ (2 * k + 1))).imI + (qS coef * u).imI := rfl
    have hj_add : (qS (q.re ^ (2 * k + 1)) + qS coef * u).imJ =
        (qS (q.re ^ (2 * k + 1))).imJ + (qS coef * u).imJ := rfl
    have hk_add : (qS (q.re ^ (2 * k + 1)) + qS coef * u).imK =
        (qS (q.re ^ (2 * k + 1))).imK + (qS coef * u).imK := rfl
    rw [hi_add, Quaternion.imI_one, Quaternion.imI_mul] at hi
    rw [hj_add, Quaternion.imJ_one, Quaternion.imJ_mul] at hj
    rw [hk_add, Quaternion.imK_one, Quaternion.imK_mul] at hk'
    dsimp [qS, u] at hi hj hk'
    have hi0 : coef * q.imI = 0 := by linear_combination -hi
    have hj0 : coef * q.imJ = 0 := by linear_combination -hj
    have hk0 : coef * q.imK = 0 := by linear_combination -hk'
    have hqi0 : q.imI = 0 := (mul_eq_zero.mp hi0).resolve_left hcoef0
    have hqj0 : q.imJ = 0 := (mul_eq_zero.mp hj0).resolve_left hcoef0
    have hqk0 : q.imK = 0 := (mul_eq_zero.mp hk0).resolve_left hcoef0
    apply hs0
    dsimp [s0]
    rw [hqi0, hqj0, hqk0]
    ring

lemma sl2_transvection_decomp {r : ℕ} [Fact r.Prime] (M : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
    let E12 : ZMod r → Matrix.SpecialLinearGroup (Fin 2) (ZMod r) :=
      fun x => ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩
    let E21 : ZMod r → Matrix.SpecialLinearGroup (Fin 2) (ZMod r) :=
      fun y => ⟨!![1, 0; y, 1], by simp [Matrix.det_fin_two]⟩
    ∃ a b c d : ZMod r, M = E12 a * E21 b * E12 c * E21 d := by
  intro E12 E21
  let Mm : Matrix (Fin 2) (Fin 2) (ZMod r) := (M : Matrix (Fin 2) (Fin 2) (ZMod r))
  have hdet : Mm 0 0 * Mm 1 1 - Mm 0 1 * Mm 1 0 = 1 := by
    have h := M.det_coe; rw [Matrix.det_fin_two] at h; exact h
  have heq3 : ∀ (N : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)),
      let Nm : Matrix (Fin 2) (Fin 2) (ZMod r) := N
      Nm 1 0 ≠ 0 →
      N = E12 ((Nm 0 0 - 1) / Nm 1 0) * E21 (Nm 1 0) * E12 ((Nm 1 1 - 1) / Nm 1 0) := by
    intro N Nm hN10
    have hNd : Nm 0 0 * Nm 1 1 - Nm 0 1 * Nm 1 0 = 1 := by
      have h := N.det_coe; rw [Matrix.det_fin_two] at h; exact h
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    change Nm i j = ((!![1, (Nm 0 0 - 1) / Nm 1 0; 0, 1] * !![1, 0; Nm 1 0, 1] *
      !![1, (Nm 1 1 - 1) / Nm 1 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod r))) i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · rw [div_mul_cancel₀ _ hN10]; ring
    · rw [div_mul_cancel₀ _ hN10, ← mul_div_cancel_right₀ (Nm 0 1) hN10,
        show Nm 0 1 * Nm 1 0 = Nm 0 0 * Nm 1 1 - 1 by linear_combination -hNd]
      ring
    · rw [mul_div_cancel₀ _ hN10]; ring
  by_cases hc : Mm 1 0 = 0
  · have ha0 : Mm 0 0 ≠ 0 := by
      intro h
      rw [h, hc, zero_mul, mul_zero, sub_self] at hdet
      exact zero_ne_one hdet
    have hda : Mm 1 1 = (Mm 0 0)⁻¹ := by
      rw [hc, mul_zero, sub_zero] at hdet
      exact eq_inv_of_mul_eq_one_right hdet
    let N : Matrix.SpecialLinearGroup (Fin 2) (ZMod r) := M * E21 1
    let Nm : Matrix (Fin 2) (Fin 2) (ZMod r) := N
    have hN10 : Nm 1 0 = Mm 1 1 := by
      change (M * E21 1 : Matrix (Fin 2) (Fin 2) (ZMod r)) 1 0 = Mm 1 1
      simp only [E21, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      change Mm 1 0 * 1 + Mm 1 1 * 1 = Mm 1 1
      rw [hc, zero_mul, zero_add, mul_one]
    have hN10_ne : Nm 1 0 ≠ 0 := by rw [hN10, hda]; exact inv_ne_zero ha0
    have hNdec := heq3 N hN10_ne
    refine ⟨(Nm 0 0 - 1) / Nm 1 0, Nm 1 0, (Nm 1 1 - 1) / Nm 1 0, -1, ?_⟩
    have hE21_inv : E21 1 * E21 (-1) = 1 := by
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [E21, Matrix.mul_apply, Fin.sum_univ_two]
    calc M = M * 1 := (mul_one M).symm
      _ = M * (E21 1 * E21 (-1)) := by rw [hE21_inv]
      _ = N * E21 (-1) := by rw [mul_assoc]
      _ = E12 ((Nm 0 0 - 1) / Nm 1 0) * E21 (Nm 1 0) * E12 ((Nm 1 1 - 1) / Nm 1 0) *
            E21 (-1) := by rw [← hNdec]
  · obtain hd := heq3 M hc
    refine ⟨(Mm 0 0 - 1) / Mm 1 0, Mm 1 0, (Mm 1 1 - 1) / Mm 1 0, 0, ?_⟩
    have hE21_0 : E21 0 = 1 := by
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [E21]
    rw [hE21_0, mul_one]
    exact hd

lemma sl2_eq_top_of_order_r {r : ℕ} [Fact r.Prime] (hr5 : 5 ≤ r)
    {ir : ZMod r} (hir : ir ^ 2 = -1)
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod r)))
    (U qi qj : H) (hord : orderOf U = r)
    (htr : Matrix.trace (U.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) = 2)
    (hqi : (qi.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) = toMat ir hir ⟨0, 1, 0, 0⟩)
    (hqj : (qj.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) = toMat ir hir ⟨0, 0, 1, 0⟩) :
    H = ⊤ := by
  let uM : Matrix (Fin 2) (Fin 2) (ZMod r) := (U.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) - 1
  have hUne1 : U.1 ≠ 1 := by
    intro h
    have hU1 : U = 1 := Subtype.ext h
    rw [hU1, orderOf_one] at hord
    omega
  have huM_ne : uM ≠ 0 := by
    intro h
    apply hUne1
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    have hij := congrFun (congrFun h i) j
    simp only [uM, Matrix.sub_apply, Matrix.zero_apply, sub_eq_zero] at hij
    exact hij
  have huM2 : uM * uM = 0 := by
    have hdet : U.1.1 0 0 * U.1.1 1 1 - U.1.1 0 1 * U.1.1 1 0 = 1 := by
      have h := U.1.det_coe; rw [Matrix.det_fin_two] at h; exact h
    have htr' : U.1.1 0 0 + U.1.1 1 1 = 2 := by
      simpa [Matrix.trace_fin_two] using htr
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [uM, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination U.1.1 0 0 * htr' - hdet
    · linear_combination U.1.1 0 1 * htr'
    · linear_combination U.1.1 1 0 * htr'
    · linear_combination U.1.1 1 1 * htr' - hdet
  have hex_entry : ∃ i j : Fin 2, uM i j ≠ 0 := by
    by_contra h
    push Not at h
    apply huM_ne
    ext i j; exact h i j
  obtain ⟨i0, j0, hij0⟩ := hex_entry
  let u0 : Fin 2 → ZMod r := fun i => uM i j0
  have hu0_ne : u0 ≠ 0 := fun h => hij0 (congrFun h i0)
  have hU_fix : Matrix.mulVec (U.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) u0 = u0 := by
    have h0 : Matrix.mulVec uM u0 = 0 := by
      ext i
      have h_entry : (uM * uM) i j0 = 0 := congrFun (congrFun huM2 i) j0
      simpa [u0, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] using h_entry
    ext i
    have hi := congrFun h0 i
    simp only [uM, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply,
      sub_eq_zero] at hi
    exact hi
  have hqisq : (qi.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * qi.1 = -1 := by
    rw [hqi]
    let ei : Quaternion (ZMod r) := ⟨0, 1, 0, 0⟩
    change toMat ir hir ei * toMat ir hir ei = -1
    rw [← RingHom.map_mul, ← RingHom.map_one (toMat ir hir), ← RingHom.map_neg]
    congr 1
    apply Quaternion.ext
    · rw [Quaternion.re_mul, Quaternion.re_neg, Quaternion.re_one]; dsimp [ei]; ring
    · rw [Quaternion.imI_mul, Quaternion.imI_neg, Quaternion.imI_one]; dsimp [ei]; ring
    · rw [Quaternion.imJ_mul, Quaternion.imJ_neg, Quaternion.imJ_one]; dsimp [ei]; ring
    · rw [Quaternion.imK_mul, Quaternion.imK_neg, Quaternion.imK_one]; dsimp [ei]; ring
  have hqjsq : (qj.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * qj.1 = -1 := by
    rw [hqj]
    let ej : Quaternion (ZMod r) := ⟨0, 0, 1, 0⟩
    change toMat ir hir ej * toMat ir hir ej = -1
    rw [← RingHom.map_mul, ← RingHom.map_one (toMat ir hir), ← RingHom.map_neg]
    congr 1
    apply Quaternion.ext
    · rw [Quaternion.re_mul, Quaternion.re_neg, Quaternion.re_one]; dsimp [ej]; ring
    · rw [Quaternion.imI_mul, Quaternion.imI_neg, Quaternion.imI_one]; dsimp [ej]; ring
    · rw [Quaternion.imJ_mul, Quaternion.imJ_neg, Quaternion.imJ_one]; dsimp [ej]; ring
    · rw [Quaternion.imK_mul, Quaternion.imK_neg, Quaternion.imK_one]; dsimp [ej]; ring
  have hqiqj : (qi.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * qj.1 = - (qj.1.1 * qi.1.1) := by
    rw [hqi, hqj]
    let ei : Quaternion (ZMod r) := ⟨0, 1, 0, 0⟩
    let ej : Quaternion (ZMod r) := ⟨0, 0, 1, 0⟩
    change toMat ir hir ei * toMat ir hir ej = -(toMat ir hir ej * toMat ir hir ei)
    rw [← RingHom.map_mul, ← RingHom.map_mul, ← map_neg]
    congr 1
    apply Quaternion.ext
    · rw [Quaternion.re_mul, Quaternion.re_neg, Quaternion.re_mul]; dsimp [ei, ej]; ring
    · rw [Quaternion.imI_mul, Quaternion.imI_neg, Quaternion.imI_mul]; dsimp [ei, ej]; ring
    · rw [Quaternion.imJ_mul, Quaternion.imJ_neg, Quaternion.imJ_mul]; dsimp [ei, ej]; ring
    · rw [Quaternion.imK_mul, Quaternion.imK_neg, Quaternion.imK_mul]; dsimp [ei, ej]; ring
  let mkMat (v w : Fin 2 → ZMod r) : Matrix (Fin 2) (Fin 2) (ZMod r) :=
    Matrix.of (fun i j => if j = 0 then v i else w i)
  have hex_sigma : ∃ σ : H, (σ = qi ∨ σ = qj) ∧
      (mkMat u0 (Matrix.mulVec (σ.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) u0)).det ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hdi := hnone qi (Or.inl rfl)
    have hdj := hnone qj (Or.inr rfl)
    have hsmul : ∀ w : Fin 2 → ZMod r, (mkMat u0 w).det = 0 → ∃ μ : ZMod r, w = μ • u0 := by
      intro w hdet
      have hd : u0 0 * w 1 - w 0 * u0 1 = 0 := by
        simpa [mkMat, Matrix.det_fin_two] using hdet
      have hi_ne : u0 i0 ≠ 0 := hij0
      refine ⟨w i0 / u0 i0, ?_⟩
      ext i
      fin_cases i0 <;> fin_cases i
      · change w 0 = w 0 / u0 0 * u0 0
        exact (div_mul_cancel₀ _ (by simpa using hi_ne : u0 0 ≠ 0)).symm
      · change w 1 = w 0 / u0 0 * u0 1
        have hu00 : u0 0 ≠ 0 := by simpa using hi_ne
        rw [← mul_div_cancel_right₀ (w 1) hu00,
          show w 1 * u0 0 = w 0 * u0 1 by linear_combination hd]
        ring
      · change w 0 = w 1 / u0 1 * u0 0
        have hu01 : u0 1 ≠ 0 := by simpa using hi_ne
        rw [← mul_div_cancel_right₀ (w 0) hu01,
          show w 0 * u0 1 = w 1 * u0 0 by linear_combination -hd]
        ring
      · change w 1 = w 1 / u0 1 * u0 1
        exact (div_mul_cancel₀ _ (by simpa using hi_ne : u0 1 ≠ 0)).symm
    obtain ⟨μ1, hμ1⟩ := hsmul _ hdi
    obtain ⟨μ2, hμ2⟩ := hsmul _ hdj
    have hμ1_sq : μ1 ^ 2 = -1 := by
      have hv : Matrix.mulVec (qi.1.1 * qi.1.1) u0 = (μ1 ^ 2) • u0 := by
        rw [← Matrix.mulVec_mulVec, hμ1, Matrix.mulVec_smul, hμ1, smul_smul, sq]
      rw [hqisq, Matrix.neg_mulVec, Matrix.one_mulVec] at hv
      have hi := congrFun hv i0
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi
      have : (μ1 ^ 2 + 1) * u0 i0 = 0 := by linear_combination -hi
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_right hij0)
    have hμ2_sq : μ2 ^ 2 = -1 := by
      have hv : Matrix.mulVec (qj.1.1 * qj.1.1) u0 = (μ2 ^ 2) • u0 := by
        rw [← Matrix.mulVec_mulVec, hμ2, Matrix.mulVec_smul, hμ2, smul_smul, sq]
      rw [hqjsq, Matrix.neg_mulVec, Matrix.one_mulVec] at hv
      have hi := congrFun hv i0
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi
      have : (μ2 ^ 2 + 1) * u0 i0 = 0 := by linear_combination -hi
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_right hij0)
    have h12 : (μ1 * μ2) • u0 = -(μ1 * μ2) • u0 := by
      calc (μ1 * μ2) • u0 = Matrix.mulVec qi.1.1 (μ2 • u0) := by
            rw [Matrix.mulVec_smul, hμ1, smul_smul, mul_comm μ2 μ1]
        _ = Matrix.mulVec (qi.1.1 * qj.1.1) u0 := by rw [← hμ2, Matrix.mulVec_mulVec]
        _ = Matrix.mulVec (-(qj.1.1 * qi.1.1)) u0 := by rw [hqiqj]
        _ = -(μ1 * μ2) • u0 := by
            rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hμ1, Matrix.mulVec_smul, hμ2, smul_smul,
              neg_smul]
    have hi := congrFun h12 i0
    simp only [Pi.smul_apply, smul_eq_mul, neg_mul] at hi
    have h0 : 2 * μ1 * μ2 * u0 i0 = 0 := by linear_combination hi
    have h12_0 : μ1 * μ2 = 0 := by
      have : (2 * (μ1 * μ2)) * u0 i0 = 0 := by linear_combination h0
      exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hij0)).resolve_left
        (two_ne_zero_zmod hr5)
    rcases mul_eq_zero.mp h12_0 with h1 | h2
    · rw [h1, zero_pow two_ne_zero] at hμ1_sq; exact one_ne_zero (neg_eq_zero.mp hμ1_sq.symm)
    · rw [h2, zero_pow two_ne_zero] at hμ2_sq; exact one_ne_zero (neg_eq_zero.mp hμ2_sq.symm)
  obtain ⟨σ, hσ_mem, hdP_ne⟩ := hex_sigma
  have hσ_sq : (σ.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * σ.1 = -1 := by
    rcases hσ_mem with rfl | rfl <;> assumption
  let w0 : Fin 2 → ZMod r := Matrix.mulVec (σ.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) u0
  let dP : ZMod r := (mkMat u0 w0).det
  have hdP : dP ≠ 0 := hdP_ne
  let P : Matrix.SpecialLinearGroup (Fin 2) (ZMod r) :=
    ⟨mkMat u0 (dP⁻¹ • w0), by
      have hd : u0 0 * w0 1 - u0 1 * w0 0 = dP := by
        simp [dP, mkMat, Matrix.det_fin_two]; ring
      simp [mkMat, Matrix.det_fin_two]
      rw [show u0 0 * (dP⁻¹ * w0 1) - dP⁻¹ * w0 0 * u0 1 = dP⁻¹ * (u0 0 * w0 1 - u0 1 * w0 0) by ring,
        hd, inv_mul_cancel₀ hdP]⟩
  have hPu0 : Matrix.mulVec (P : Matrix (Fin 2) (Fin 2) (ZMod r)) ![1, 0] = u0 := by
    ext i; fin_cases i <;> simp [P, mkMat, Matrix.mulVec, dotProduct]
  have hPw0 : Matrix.mulVec (P : Matrix (Fin 2) (Fin 2) (ZMod r)) ![0, 1] = dP⁻¹ • w0 := by
    ext i; fin_cases i <;> simp [P, mkMat, Matrix.mulVec, dotProduct]
  have hPPinv : (P⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1 * P.1 = 1 := by
    change ((P⁻¹ * P : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
      Matrix (Fin 2) (Fin 2) (ZMod r)) = 1
    rw [inv_mul_cancel]; rfl
  have hPinv_u0 : Matrix.mulVec (P⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1 u0 = ![1, 0] := by
    rw [← hPu0, Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec]
  have hPinv_w0 : Matrix.mulVec (P⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1 (dP⁻¹ • w0) = ![0, 1] := by
    rw [← hPw0, Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec]
  let V : Matrix.SpecialLinearGroup (Fin 2) (ZMod r) := P⁻¹ * U.1 * P
  have hVcol0 : Matrix.mulVec V.1 ![1, 0] = ![1, 0] := by
    change Matrix.mulVec (P⁻¹.1 * U.1.1 * P.1) ![1, 0] = ![1, 0]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPu0, hU_fix, hPinv_u0]
  have hV_form : V = ⟨!![1, V.1 0 1; 0, 1], by simp [Matrix.det_fin_two]⟩ := by
    have h00 : V.1 0 0 = 1 := by simpa [Matrix.mulVec, dotProduct] using congrFun hVcol0 0
    have h10 : V.1 1 0 = 0 := by simpa [Matrix.mulVec, dotProduct] using congrFun hVcol0 1
    have hdetV : V.1 0 0 * V.1 1 1 - V.1 0 1 * V.1 1 0 = 1 := by
      have h := V.det_coe; rw [Matrix.det_fin_two] at h; exact h
    have h11 : V.1 1 1 = 1 := by rw [h00, h10, one_mul, mul_zero, sub_zero] at hdetV; exact hdetV
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h00, h10, h11]
  let α : ZMod r := V.1 0 1
  have hα_ne : α ≠ 0 := by
    intro h0
    have hV1 : V = 1 := by
      rw [hV_form]
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [α, h0]
    apply hUne1
    calc U.1 = P * V * P⁻¹ := by simp [V, mul_assoc]
      _ = 1 := by rw [hV1, mul_one, mul_inv_cancel]
  let W : Matrix.SpecialLinearGroup (Fin 2) (ZMod r) := P⁻¹ * (σ.1 * U.1 * σ.1⁻¹) * P
  have hσ_inv : (σ.1⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1 = -σ.1.1 := by
    have h2 : σ.1.1 * (σ.1⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1 = 1 := by
      change ((σ.1 * σ.1⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
        Matrix (Fin 2) (Fin 2) (ZMod r)) = 1
      rw [mul_inv_cancel]; rfl
    calc (σ.1⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1
        = 1 * (σ.1⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1 := (one_mul _).symm
      _ = ((-σ.1.1) * σ.1.1) * (σ.1⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1 := by
          rw [neg_mul, hσ_sq, neg_neg]
      _ = (-σ.1.1) * (σ.1.1 * (σ.1⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1) := by
          rw [mul_assoc]
      _ = -σ.1.1 := by rw [h2, mul_one]
  have hWcol1 : Matrix.mulVec W.1 ![0, 1] = ![0, 1] := by
    change Matrix.mulVec (P⁻¹.1 * (σ.1.1 * U.1.1 * (σ.1⁻¹).1) * P.1) ![0, 1] = ![0, 1]
    have hσw : Matrix.mulVec σ.1.1 w0 = -u0 := by
      dsimp [w0]
      rw [Matrix.mulVec_mulVec, hσ_sq, Matrix.neg_mulVec, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, hPw0, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hσ_inv, Matrix.neg_mulVec, Matrix.mulVec_smul, hσw, smul_neg, neg_neg,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, hU_fix, Matrix.mulVec_smul]
    exact hPinv_w0
  have hW_form : W = ⟨!![1, 0; W.1 1 0, 1], by simp [Matrix.det_fin_two]⟩ := by
    have h01 : W.1 0 1 = 0 := by simpa [Matrix.mulVec, dotProduct] using congrFun hWcol1 0
    have h11 : W.1 1 1 = 1 := by simpa [Matrix.mulVec, dotProduct] using congrFun hWcol1 1
    have hdetW : W.1 0 0 * W.1 1 1 - W.1 0 1 * W.1 1 0 = 1 := by
      have h := W.det_coe; rw [Matrix.det_fin_two] at h; exact h
    have h00 : W.1 0 0 = 1 := by rw [h01, h11, mul_one, zero_mul, sub_zero] at hdetW; exact hdetW
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h11]
  let β : ZMod r := W.1 1 0
  have hβ_ne : β ≠ 0 := by
    intro h0
    have hW1 : W = 1 := by
      rw [hW_form]
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [β, h0]
    have hconj1 : σ.1 * U.1 * σ.1⁻¹ = 1 := by
      calc σ.1 * U.1 * σ.1⁻¹ = P * W * P⁻¹ := by simp [W, mul_assoc]
        _ = 1 := by rw [hW1, mul_one, mul_inv_cancel]
    apply hUne1
    calc U.1 = σ.1⁻¹ * (σ.1 * U.1 * σ.1⁻¹) * σ.1 := by group
      _ = 1 := by rw [hconj1, mul_one, inv_mul_cancel]
  let E12 : ZMod r → Matrix.SpecialLinearGroup (Fin 2) (ZMod r) :=
    fun x => ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩
  let E21 : ZMod r → Matrix.SpecialLinearGroup (Fin 2) (ZMod r) :=
    fun y => ⟨!![1, 0; y, 1], by simp [Matrix.det_fin_two]⟩
  have hE12_pow : ∀ x : ZMod r, ∀ k : ℕ, (E12 x) ^ k = E12 ((k : ZMod r) * x) := by
    intro x k
    induction k with
    | zero =>
      rw [pow_zero, Nat.cast_zero, zero_mul]
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [E12]
    | succ k ih =>
      rw [pow_add _ k 1, pow_one, ih]
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [E12, Matrix.mul_apply, Fin.sum_univ_two, Nat.cast_add, Nat.cast_one]
      ring
  have hE21_pow : ∀ y : ZMod r, ∀ k : ℕ, (E21 y) ^ k = E21 ((k : ZMod r) * y) := by
    intro y k
    induction k with
    | zero =>
      rw [pow_zero, Nat.cast_zero, zero_mul]
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [E21]
    | succ k ih =>
      rw [pow_add _ k 1, pow_one, ih]
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [E21, Matrix.mul_apply, Fin.sum_univ_two, Nat.cast_add, Nat.cast_one]
      ring
  have hV_eq_E12 : V = E12 α := hV_form
  have hW_eq_E21 : W = E21 β := hW_form
  have hE12_mem : ∀ x : ZMod r, P * E12 x * P⁻¹ ∈ H := by
    intro x
    let k : ℕ := (x * α⁻¹).val
    have hk : (k : ZMod r) * α = x := by
      rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hα_ne, mul_one]
    have hconj_pow : P * V ^ k * P⁻¹ = (P * V * P⁻¹) ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        calc P * V ^ (k + 1) * P⁻¹ = (P * V ^ k * P⁻¹) * (P * V * P⁻¹) := by
              rw [pow_succ]; group
          _ = (P * V * P⁻¹) ^ (k + 1) := by rw [ih, pow_succ]
    have hPU : P * E12 x * P⁻¹ = U.1 ^ k := by
      calc P * E12 x * P⁻¹ = P * E12 ((k : ZMod r) * α) * P⁻¹ := by rw [hk]
        _ = P * V ^ k * P⁻¹ := by rw [← hE12_pow α k, ← hV_eq_E12]
        _ = (P * V * P⁻¹) ^ k := hconj_pow
        _ = U.1 ^ k := by simp [V, mul_assoc]
    rw [hPU]
    exact H.pow_mem U.2 k
  have hE21_mem : ∀ y : ZMod r, P * E21 y * P⁻¹ ∈ H := by
    intro y
    let k : ℕ := (y * β⁻¹).val
    have hk : (k : ZMod r) * β = y := by
      rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hβ_ne, mul_one]
    have hconj_pow : P * W ^ k * P⁻¹ = (P * W * P⁻¹) ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        calc P * W ^ (k + 1) * P⁻¹ = (P * W ^ k * P⁻¹) * (P * W * P⁻¹) := by
              rw [pow_succ]; group
          _ = (P * W * P⁻¹) ^ (k + 1) := by rw [ih, pow_succ]
    have hσUσ : σ.1 * U.1 * σ.1⁻¹ ∈ H := H.mul_mem (H.mul_mem σ.2 U.2) (H.inv_mem σ.2)
    have hPU : P * E21 y * P⁻¹ = (σ.1 * U.1 * σ.1⁻¹) ^ k := by
      calc P * E21 y * P⁻¹ = P * E21 ((k : ZMod r) * β) * P⁻¹ := by rw [hk]
        _ = P * W ^ k * P⁻¹ := by rw [← hE21_pow β k, ← hW_eq_E21]
        _ = (P * W * P⁻¹) ^ k := hconj_pow
        _ = (σ.1 * U.1 * σ.1⁻¹) ^ k := by simp [W, mul_assoc]
    rw [hPU]
    exact H.pow_mem hσUσ k
  rw [Subgroup.eq_top_iff']
  intro A
  obtain ⟨a, b, c, d, hdec⟩ := sl2_transvection_decomp (P⁻¹ * A * P)
  change P⁻¹ * A * P = E12 a * E21 b * E12 c * E21 d at hdec
  have hA_eq : A = (P * E12 a * P⁻¹) * (P * E21 b * P⁻¹) *
      (P * E12 c * P⁻¹) * (P * E21 d * P⁻¹) := by
    have h1 : A = P * (P⁻¹ * A * P) * P⁻¹ := by group
    rw [h1, hdec]
    group
  rw [hA_eq]
  exact H.mul_mem (H.mul_mem (H.mul_mem (hE12_mem a) (hE21_mem b)) (hE12_mem c)) (hE21_mem d)

lemma zmod_exists_sq_add_mul_sq {r : ℕ} [Fact r.Prime] (hr3 : 3 ≤ r)
    {c : ZMod r} (hc : c ≠ 0) (d : ZMod r) :
    ∃ p q : ZMod r, p ^ 2 + c * q ^ 2 = d := by
  classical
  let n : ℕ := (r + 1) / 2
  have hr_odd : Odd r := (Fact.out : r.Prime).odd_of_ne_two (by omega)
  have h2n : 2 * n = r + 1 := by
    obtain ⟨m, rfl⟩ := hr_odd
    simp [n]; omega
  let f1 : Fin n → ZMod r := fun k => (k.1 : ZMod r) ^ 2
  let f2 : Fin n → ZMod r := fun k => d - c * (k.1 : ZMod r) ^ 2
  have hf1_inj : Function.Injective f1 := by
    intro i j hij
    dsimp [f1] at hij
    have heq : (i.1 : ZMod r) = (j.1 : ZMod r) ∨ (i.1 : ZMod r) = -(j.1 : ZMod r) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp hij
    have hi_lt : i.1 < n := i.2
    have hj_lt : j.1 < n := j.2
    rcases heq with h | h
    · have hval : ((i.1 : ZMod r)).val = ((j.1 : ZMod r)).val := congrArg ZMod.val h
      rw [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at hval
      exact Fin.ext hval
    · have hsum0 : ((i.1 + j.1 : ℕ) : ZMod r) = 0 := by
        push_cast; linear_combination h
      rw [ZMod.natCast_eq_zero_iff] at hsum0
      have hsum_lt : i.1 + j.1 < r := by omega
      have hsum_zero : i.1 + j.1 = 0 := Nat.eq_zero_of_dvd_of_lt hsum0 hsum_lt
      exact Fin.ext (by omega)
  have hf2_inj : Function.Injective f2 := by
    intro i j hij
    dsimp [f2] at hij
    have hceq : c * (i.1 : ZMod r) ^ 2 = c * (j.1 : ZMod r) ^ 2 := by linear_combination -hij
    exact hf1_inj (mul_left_cancel₀ hc hceq)
  let S1 : Finset (ZMod r) := Finset.univ.image f1
  let S2 : Finset (ZMod r) := Finset.univ.image f2
  have hS1 : S1.card = n := by
    rw [Finset.card_image_of_injective _ hf1_inj, Finset.card_univ, Fintype.card_fin]
  have hS2 : S2.card = n := by
    rw [Finset.card_image_of_injective _ hf2_inj, Finset.card_univ, Fintype.card_fin]
  have hinter : (S1 ∩ S2).Nonempty := by
    have hsum := Finset.card_union_add_card_inter S1 S2
    have hunion : (S1 ∪ S2).card ≤ r := by
      calc (S1 ∪ S2).card ≤ (Finset.univ : Finset (ZMod r)).card := Finset.card_le_univ _
        _ = r := ZMod.card r
    rw [hS1, hS2] at hsum
    have hpos : 0 < (S1 ∩ S2).card := by omega
    exact Finset.card_pos.mp hpos
  obtain ⟨z, hz⟩ := hinter
  rw [Finset.mem_inter] at hz
  simp only [S1, S2, Finset.mem_image, Finset.mem_univ, true_and] at hz
  obtain ⟨⟨i, hzi⟩, ⟨j, hzj⟩⟩ := hz
  refine ⟨(i : ZMod r), (j : ZMod r), ?_⟩
  have h : d - c * (j : ZMod r) ^ 2 = (i : ZMod r) ^ 2 := hzj.trans hzi.symm
  linear_combination -h

lemma sq_eq_neg_det_smul_one_of_trace_zero {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (htr : Matrix.trace M = 0) :
    M * M = (-Matrix.det M) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  have htr' : M 0 0 + M 1 1 = 0 := by simpa [Matrix.trace_fin_two] using htr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  · linear_combination M 0 0 * htr'
  · linear_combination M 0 1 * htr'
  · linear_combination M 1 0 * htr'
  · linear_combination M 1 1 * htr'

lemma sl2_conj_zero_trace_det {r : ℕ} [Fact r.Prime] (hr5 : 5 ≤ r)
    (M1 M2 : Matrix (Fin 2) (Fin 2) (ZMod r))
    (htr1 : Matrix.trace M1 = 0) (htr2 : Matrix.trace M2 = 0)
    (hc1 : Matrix.det M1 = Matrix.det M2) (hcn0 : Matrix.det M1 ≠ 0) :
    ∃ A : Matrix.SpecialLinearGroup (Fin 2) (ZMod r),
      (A : Matrix (Fin 2) (Fin 2) (ZMod r)) * M1 * (A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1 = M2 := by
  let c : ZMod r := Matrix.det M1
  let mkMat (v w : Fin 2 → ZMod r) : Matrix (Fin 2) (Fin 2) (ZMod r) :=
    Matrix.of (fun i j => if j = 0 then v i else w i)
  have hex_basis : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod r), Matrix.trace M = 0 → Matrix.det M = c →
      ∃ Q : Matrix (Fin 2) (Fin 2) (ZMod r), Q.det ≠ 0 ∧
        M * Q = Q * !![0, -c; 1, 0] := by
    intro M htr hdet
    have htr' : M 0 0 + M 1 1 = 0 := by simpa [Matrix.trace_fin_two] using htr
    have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = c := by simpa [Matrix.det_fin_two] using hdet
    have hu : ∃ u : Fin 2 → ZMod r, (mkMat u (Matrix.mulVec M u)).det ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have h10 := hnone ![1, 0]
      have h01 := hnone ![0, 1]
      have h11 := hnone ![1, 1]
      have hm10 : M 1 0 = 0 := by
        simpa [mkMat, Matrix.det_fin_two, Matrix.mulVec, dotProduct] using h10
      have hm01 : M 0 1 = 0 := by
        simpa [mkMat, Matrix.det_fin_two, Matrix.mulVec, dotProduct] using h01
      have h2m : M 1 1 - M 0 0 = 0 := by
        have h : (M 1 0 + M 1 1) - (M 0 0 + M 0 1) = 0 := by
          simpa [mkMat, Matrix.det_fin_two, Matrix.mulVec, dotProduct] using h11
        rw [hm10, hm01] at h
        linear_combination h
      have h00 : M 0 0 = 0 := by
        have h20 : (2 : ZMod r) * M 0 0 = 0 := by linear_combination htr' - h2m
        exact (mul_eq_zero.mp h20).resolve_left (two_ne_zero_zmod hr5)
      apply hcn0
      change c = 0
      rw [← hdet', h00, hm10, hm01]
      ring
    obtain ⟨u, hu_det⟩ := hu
    let Q := mkMat u (Matrix.mulVec M u)
    refine ⟨Q, hu_det, ?_⟩
    have hM2 : M * M = (-c) • 1 := by rw [← hdet]; exact sq_eq_neg_det_smul_one_of_trace_zero M htr
    have hMu : Matrix.mulVec M (Matrix.mulVec M u) = (-c) • u := by
      rw [Matrix.mulVec_mulVec, hM2, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i j
    fin_cases j
    · fin_cases i <;> simp [Q, mkMat, Matrix.mul_apply, Fin.sum_univ_two]
    · change (M * Q) i 1 = (Q * !![0, -c; 1, 0]) i 1
      have hLHS : (M * Q) i 1 = Matrix.mulVec M (Matrix.mulVec M u) i := by
        fin_cases i <;> simp [Q, mkMat, Matrix.mul_apply, Fin.sum_univ_two]
      have hRHS : (Q * !![0, -c; 1, 0]) i 1 = ((-c) • u) i := by
        fin_cases i <;>
          simp [Q, mkMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      rw [hLHS, hRHS]
      exact congrFun hMu i
  obtain ⟨Q1, hQ1_det, hMQ1⟩ := hex_basis M1 htr1 rfl
  obtain ⟨Q2, hQ2_det, hMQ2⟩ := hex_basis M2 htr2 hc1.symm
  obtain ⟨α, β, hαβ⟩ := zmod_exists_sq_add_mul_sq (by omega : 3 ≤ r) hcn0 (Q1.det / Q2.det)
  let X : Matrix (Fin 2) (Fin 2) (ZMod r) := !![α, -c * β; β, α]
  have hX_det : X.det = Q1.det / Q2.det := by
    rw [Matrix.det_fin_two X]
    simp [X]
    linear_combination hαβ
  have hXJ : X * !![0, -c; 1, 0] = !![0, -c; 1, 0] * X := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hQ1_unit : IsUnit Q1.det := isUnit_iff_ne_zero.mpr hQ1_det
  have hQ1_inv : Q1 * Q1⁻¹ = 1 := Matrix.mul_nonsing_inv Q1 hQ1_unit
  have hQ1_inv' : Q1⁻¹ * Q1 = 1 := Matrix.nonsing_inv_mul Q1 hQ1_unit
  have hQ1_inv_det : Q1⁻¹.det = Q1.det⁻¹ := by
    have h : Q1.det * Q1⁻¹.det = 1 := by rw [← Matrix.det_mul, hQ1_inv, Matrix.det_one]
    exact eq_inv_of_mul_eq_one_right h
  let A_mat : Matrix (Fin 2) (Fin 2) (ZMod r) := Q2 * X * Q1⁻¹
  have hA_det : A_mat.det = 1 := by
    dsimp [A_mat]
    rw [Matrix.det_mul, Matrix.det_mul, hX_det, hQ1_inv_det]
    field_simp
  let A : Matrix.SpecialLinearGroup (Fin 2) (ZMod r) := ⟨A_mat, hA_det⟩
  refine ⟨A, ?_⟩
  have hAAinv : A.1 * (A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1 = 1 := by
    change ((A * A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
      Matrix (Fin 2) (Fin 2) (ZMod r)) = 1
    rw [mul_inv_cancel]; rfl
  have hJ_Q1 : Q1⁻¹ * M1 = !![0, -c; 1, 0] * Q1⁻¹ := by
    calc Q1⁻¹ * M1 = Q1⁻¹ * (M1 * Q1) * Q1⁻¹ := by rw [mul_assoc, mul_assoc M1, hQ1_inv, mul_one]
      _ = Q1⁻¹ * (Q1 * !![0, -c; 1, 0]) * Q1⁻¹ := by rw [hMQ1]
      _ = !![0, -c; 1, 0] * Q1⁻¹ := by rw [← mul_assoc Q1⁻¹, hQ1_inv', one_mul]
  have hAM : A.1 * M1 = M2 * A.1 := by
    calc A.1 * M1 = Q2 * X * (Q1⁻¹ * M1) := by simp [A, A_mat, mul_assoc]
      _ = Q2 * X * (!![0, -c; 1, 0] * Q1⁻¹) := by rw [hJ_Q1]
      _ = Q2 * (X * !![0, -c; 1, 0]) * Q1⁻¹ := by simp [mul_assoc]
      _ = Q2 * (!![0, -c; 1, 0] * X) * Q1⁻¹ := by rw [hXJ]
      _ = (Q2 * !![0, -c; 1, 0]) * X * Q1⁻¹ := by simp [mul_assoc]
      _ = (M2 * Q2) * X * Q1⁻¹ := by rw [hMQ2]
      _ = M2 * A.1 := by simp [A, A_mat, mul_assoc]
  calc A.1 * M1 * (A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1
      = M2 * (A.1 * (A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1) := by
          rw [hAM, mul_assoc]
    _ = M2 := by rw [hAAinv, mul_one]

lemma sl2_conj_nilpotent {r : ℕ} [Fact r.Prime]
    (M1 M2 : Matrix (Fin 2) (Fin 2) (ZMod r))
    (hne1 : M1 ≠ 0) (hne2 : M2 ≠ 0)
    (htr1 : Matrix.trace M1 = 0) (htr2 : Matrix.trace M2 = 0)
    (hdet1 : Matrix.det M1 = 0) (hdet2 : Matrix.det M2 = 0) :
    ∃ (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) (μ : ZMod r), μ ≠ 0 ∧
      (A : Matrix (Fin 2) (Fin 2) (ZMod r)) * M1 * (A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1 =
        μ • M2 := by
  let mkMat (v w : Fin 2 → ZMod r) : Matrix (Fin 2) (Fin 2) (ZMod r) :=
    Matrix.of (fun i j => if j = 0 then v i else w i)
  have hcanon : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod r), M ≠ 0 → Matrix.trace M = 0 → Matrix.det M = 0 →
      ∃ (P : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) (α : ZMod r), α ≠ 0 ∧
        (P⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1 * M * P.1 = α • !![0, 1; 0, 0] := by
    intro M hne htr hdet
    have hM2 : M * M = 0 := by
      have := sq_eq_neg_det_smul_one_of_trace_zero M htr
      rwa [hdet, neg_zero, zero_smul] at this
    have hex : ∃ i j : Fin 2, M i j ≠ 0 := by
      by_contra h; push Not at h; apply hne; ext i j; exact h i j
    obtain ⟨i0, j0, hij0⟩ := hex
    let w0 : Fin 2 → ZMod r := fun i => M i j0
    have hw0_ne : w0 ≠ 0 := fun h => hij0 (congrFun h i0)
    have hMw0 : Matrix.mulVec M w0 = 0 := by
      ext i
      simpa [w0, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun hM2 i) j0
    have hex_P : ∃ P : Matrix.SpecialLinearGroup (Fin 2) (ZMod r),
        Matrix.mulVec P.1 ![1, 0] = w0 := by
      by_cases hw00 : w0 0 = 0
      · have hw01 : w0 1 ≠ 0 := by
          intro h1; apply hw0_ne; ext i; fin_cases i <;> simp [hw00, h1]
        let P : Matrix.SpecialLinearGroup (Fin 2) (ZMod r) :=
          ⟨mkMat w0 ![-(w0 1)⁻¹, 0], by
            simp [mkMat, Matrix.det_fin_two]
            exact inv_mul_cancel₀ hw01⟩
        refine ⟨P, ?_⟩
        ext i; fin_cases i <;> simp [P, mkMat, Matrix.mulVec, dotProduct]
      · let P : Matrix.SpecialLinearGroup (Fin 2) (ZMod r) :=
          ⟨mkMat w0 ![0, (w0 0)⁻¹], by
            simp [mkMat, Matrix.det_fin_two]
            exact mul_inv_cancel₀ hw00⟩
        refine ⟨P, ?_⟩
        ext i; fin_cases i <;> simp [P, mkMat, Matrix.mulVec, dotProduct]
    obtain ⟨P, hPw0⟩ := hex_P
    let Pinv : Matrix (Fin 2) (Fin 2) (ZMod r) :=
      (P⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1
    let N : Matrix (Fin 2) (Fin 2) (ZMod r) := Pinv * M * P.1
    have hPPinv : Pinv * P.1 = 1 := by
      change ((P⁻¹ * P : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
        Matrix (Fin 2) (Fin 2) (ZMod r)) = 1
      rw [inv_mul_cancel]; rfl
    have hPPinv' : P.1 * Pinv = 1 := by
      change ((P * P⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
        Matrix (Fin 2) (Fin 2) (ZMod r)) = 1
      rw [mul_inv_cancel]; rfl
    have hNcol0 : Matrix.mulVec N ![1, 0] = 0 := by
      dsimp [N]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPw0, hMw0, Matrix.mulVec_zero]
    have hN00 : N 0 0 = 0 := by simpa [Matrix.mulVec, dotProduct] using congrFun hNcol0 0
    have hN10 : N 1 0 = 0 := by simpa [Matrix.mulVec, dotProduct] using congrFun hNcol0 1
    have hNtr : Matrix.trace N = 0 := by
      dsimp [N]
      rw [Matrix.trace_mul_cycle, hPPinv', one_mul, htr]
    have hN11 : N 1 1 = 0 := by
      have h : N 0 0 + N 1 1 = 0 := by simpa [Matrix.trace_fin_two] using hNtr
      rwa [hN00, zero_add] at h
    have hN01_ne : N 0 1 ≠ 0 := by
      intro h01
      have hN0 : N = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hN00, hN10, h01, hN11]
      apply hne
      calc M = (P.1 * Pinv) * M * (P.1 * Pinv) := by rw [hPPinv', one_mul, mul_one]
        _ = P.1 * N * Pinv := by simp only [N, mul_assoc]
        _ = 0 := by rw [hN0, mul_zero, zero_mul]
    refine ⟨P, N 0 1, hN01_ne, ?_⟩
    change N = N 0 1 • !![0, 1; 0, 0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hN00, hN10, hN11]
  obtain ⟨P1, α1, hα1, hN1⟩ := hcanon M1 hne1 htr1 hdet1
  obtain ⟨P2, α2, hα2, hN2⟩ := hcanon M2 hne2 htr2 hdet2
  let A : Matrix.SpecialLinearGroup (Fin 2) (ZMod r) := P2 * P1⁻¹
  have hP2_conj : P2.1 * (α1 • !![0, 1; 0, 0]) *
      (P2⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1 = (α1 / α2) • M2 := by
    have hM2_eq : M2 = P2.1 * (α2 • !![0, 1; 0, 0]) *
        (P2⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1 := by
      have h1 : P2.1 * (P2⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1 = 1 := by
        change ((P2 * P2⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
          Matrix (Fin 2) (Fin 2) (ZMod r)) = 1
        rw [mul_inv_cancel]; rfl
      calc M2 = (P2.1 * (P2⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1) * M2 *
            (P2.1 * (P2⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1) := by
              rw [h1, one_mul, mul_one]
        _ = P2.1 * ((P2⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1 * M2 * P2.1) *
            (P2⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1 := by
              simp only [mul_assoc]
        _ = P2.1 * (α2 • !![0, 1; 0, 0]) *
            (P2⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1 := by rw [hN2]
    rw [hM2_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    congr 1
    field_simp
  refine ⟨A, α1 / α2, div_ne_zero hα1 hα2, ?_⟩
  have hA1 : A.1 = P2.1 * (P1⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1 := rfl
  have hAinv : (A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1 =
      P1.1 * (P2⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1 := by
    have : A⁻¹ = P1 * P2⁻¹ := by simp [A, mul_inv_rev]
    rw [this]; rfl
  rw [hA1, hAinv]
  calc P2.1 * (P1⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1 * M1 *
        (P1.1 * (P2⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1)
      = P2.1 * ((P1⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1 * M1 * P1.1) *
        (P2⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1 := by simp only [mul_assoc]
    _ = P2.1 * (α1 • !![0, 1; 0, 0]) *
        (P2⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1 := by rw [hN1]
    _ = (α1 / α2) • M2 := hP2_conj

lemma qpow_r_mod_r2 {r : ℕ} [Fact r.Prime] (hr5 : 5 ≤ r) (qU : Quaternion ℤ)
    (hre : (qU.re : ZMod r) = 1)
    (hns : ((qU.imI ^ 2 + qU.imJ ^ 2 + qU.imK ^ 2 : ℤ) : ZMod r) = 0) :
    let u_int : Quaternion ℤ := ⟨0, qU.imI, qU.imJ, qU.imK⟩
    qCast (r := r ^ 2) (qU ^ r) = 1 + (r : ℕ) • qCast (r := r ^ 2) u_int := by
  intro u_int
  have hre_dvd : (r : ℤ) ∣ qU.re - 1 := by
    have : ((qU.re - 1 : ℤ) : ZMod r) = 0 := by push_cast; linear_combination hre
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp this
  obtain ⟨m0, hm0⟩ := hre_dvd
  have hre_eq : qU.re = 1 + r * m0 := by linarith
  have hns_dvd : (r : ℤ) ∣ -(qU.imI ^ 2 + qU.imJ ^ 2 + qU.imK ^ 2) := by
    have : ((-(qU.imI ^ 2 + qU.imJ ^ 2 + qU.imK ^ 2) : ℤ) : ZMod r) = 0 := by
      push_cast at hns ⊢; linear_combination -hns
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp this
  obtain ⟨K, hK⟩ := hns_dvd
  let c : Quaternion (ZMod (r ^ 2)) := qS (qU.re : ZMod (r ^ 2))
  let u : Quaternion (ZMod (r ^ 2)) := qCast (r := r ^ 2) u_int
  have hqU_eq : qCast (r := r ^ 2) qU = u + c := by
    apply Quaternion.ext
    · rw [qCast_re, Quaternion.re_add, qCast_re]; dsimp [u_int, c, qS]; ring
    · rw [qCast_imI, Quaternion.imI_add, qCast_imI]; dsimp [u_int, c, qS]; ring
    · rw [qCast_imJ, Quaternion.imJ_add, qCast_imJ]; dsimp [u_int, c, qS]; ring
    · rw [qCast_imK, Quaternion.imK_add, qCast_imK]; dsimp [u_int, c, qS]; ring
  have hcomm : Commute u c := (qS_comm (qU.re : ZMod (r ^ 2)) u).symm
  rw [RingHom.map_pow, hqU_eq, hcomm.add_pow r]
  have hu_int2 : u_int * u_int = qS ((r : ℤ) * K) := by
    apply Quaternion.ext
    · rw [Quaternion.re_mul]; dsimp [u_int, qS]; linear_combination hK
    · rw [Quaternion.imI_mul]; dsimp [u_int, qS]; ring
    · rw [Quaternion.imJ_mul]; dsimp [u_int, qS]; ring
    · rw [Quaternion.imK_mul]; dsimp [u_int, qS]; ring
  have hu2 : u ^ 2 = qS ((r : ZMod (r ^ 2)) * (K : ZMod (r ^ 2))) := by
    rw [sq u]
    dsimp [u]
    rw [← (qCast (r := r ^ 2)).map_mul, hu_int2, qCast_qS]
    push_cast; rfl
  have hr2_z : (r : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, sq]
  have hcr : c ^ r = 1 := by
    dsimp [c]
    rw [qS_pow, hre_eq]
    have h1r : ((1 + r * m0 : ℤ) : ZMod (r ^ 2)) ^ r = 1 := by
      push_cast
      rw [add_pow]
      have hterm0 : ∀ m ∈ Finset.range r,
          (1 : ZMod (r ^ 2)) ^ m * ((r : ZMod (r ^ 2)) * (m0 : ZMod (r ^ 2))) ^ (r - m) *
            (r.choose m : ZMod (r ^ 2)) = 0 := by
        intro m hm
        rw [Finset.mem_range] at hm
        by_cases hm0' : m = 0
        · subst hm0'
          simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, one_mul]
          rw [mul_pow]
          have hrr : ((r : ZMod (r ^ 2)) ^ r) = 0 := by
            rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
            exact pow_dvd_pow r (by omega)
          rw [hrr, zero_mul]
        · have hdvd_ch : r ∣ r.choose m := Nat.Prime.dvd_choose_self Fact.out hm0' hm
          obtain ⟨t, ht⟩ := hdvd_ch
          have hex : r - m = 1 + (r - m - 1) := by omega
          rw [hex, pow_add, pow_one, ht]
          push_cast
          simp only [one_pow, one_mul]
          linear_combination ((m0 : ZMod (r ^ 2)) *
            ((r : ZMod (r ^ 2)) * (m0 : ZMod (r ^ 2))) ^ (r - m - 1) * (t : ZMod (r ^ 2))) * hr2_z
      rw [Finset.sum_range_succ, Finset.sum_eq_zero hterm0, zero_add]
      simp
    rw [h1r]
    apply Quaternion.ext
    · rw [Quaternion.re_one]; rfl
    · rw [Quaternion.imI_one]; rfl
    · rw [Quaternion.imJ_one]; rfl
    · rw [Quaternion.imK_one]; rfl
  have hrc1 : u * c ^ (r - 1) * ((r : ℕ) : Quaternion (ZMod (r ^ 2))) = (r : ℕ) • u := by
    have hpow_r : ∀ k : ℕ, (r : ZMod (r ^ 2)) * (1 + (r : ZMod (r ^ 2)) * (m0 : ZMod (r ^ 2))) ^ k =
        (r : ZMod (r ^ 2)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_add _ k 1, pow_one, ← mul_assoc, ih]
        linear_combination (m0 : ZMod (r ^ 2)) * hr2_z
    have h1 : (qU.re : ZMod (r ^ 2)) ^ (r - 1) * (r : ZMod (r ^ 2)) = (r : ZMod (r ^ 2)) := by
      rw [hre_eq]; push_cast
      rw [mul_comm]; exact hpow_r (r - 1)
    have hr_cast : ((r : ℕ) : Quaternion (ZMod (r ^ 2))) = qS (r : ZMod (r ^ 2)) := by
      apply Quaternion.ext <;> simp [qS]
    have hure : u.re = 0 := Int.cast_zero
    dsimp [c]
    rw [qS_pow, hr_cast, mul_assoc, qS_mul, q_mul_qS]
    apply Quaternion.ext
    · simp [hure]
    · change u.imI * ((qU.re : ZMod (r ^ 2)) ^ (r - 1) * (r : ZMod (r ^ 2))) =
        (r : ℕ) • u.imI
      rw [h1, nsmul_eq_mul, mul_comm]
    · change u.imJ * ((qU.re : ZMod (r ^ 2)) ^ (r - 1) * (r : ZMod (r ^ 2))) =
        (r : ℕ) • u.imJ
      rw [h1, nsmul_eq_mul, mul_comm]
    · change u.imK * ((qU.re : ZMod (r ^ 2)) ^ (r - 1) * (r : ZMod (r ^ 2))) =
        (r : ℕ) • u.imK
      rw [h1, nsmul_eq_mul, mul_comm]
  have hmid0 : ∀ m ∈ Finset.range (r - 2),
      u ^ (m + 2) * c ^ (r - (m + 2)) * ((r.choose (m + 2) : ℕ) : Quaternion (ZMod (r ^ 2))) = 0 := by
    intro m hm
    rw [Finset.mem_range] at hm
    have hdvd : r ∣ r.choose (2 + m) := Nat.Prime.dvd_choose_self Fact.out (by omega) (by omega)
    obtain ⟨t, ht⟩ := hdvd
    rw [show m + 2 = 2 + m by omega, pow_add, hu2, ht]
    have hprod_0 : qS ((r : ZMod (r ^ 2)) * (K : ZMod (r ^ 2))) * qS (r : ZMod (r ^ 2)) = 0 := by
      rw [q_mul_qS]
      apply Quaternion.ext
      · rw [Quaternion.re_zero]; dsimp [qS]; linear_combination (K : ZMod (r ^ 2)) * hr2_z
      · rw [Quaternion.imI_zero]; dsimp [qS]; ring
      · rw [Quaternion.imJ_zero]; dsimp [qS]; ring
      · rw [Quaternion.imK_zero]; dsimp [qS]; ring
    have hcomm_r : ∀ z : Quaternion (ZMod (r ^ 2)),
        qS ((r : ZMod (r ^ 2)) * (K : ZMod (r ^ 2))) * z =
          z * qS ((r : ZMod (r ^ 2)) * (K : ZMod (r ^ 2))) :=
      fun z => qS_comm _ z
    have hr_mul_cast : ((r * t : ℕ) : Quaternion (ZMod (r ^ 2))) =
        qS (r : ZMod (r ^ 2)) * (t : Quaternion (ZMod (r ^ 2))) := by
      rw [Nat.cast_mul]
      rfl
    rw [hr_mul_cast, mul_assoc (qS _), hcomm_r, mul_assoc (u ^ m * c ^ (r - (2 + m))),
      ← mul_assoc (qS _), hprod_0, zero_mul, mul_zero]
  have hur : u ^ r = 0 := by
    have hr_split : r = 2 + 2 + (r - 4) := by omega
    have hup : u ^ r = u ^ (2 + 2 + (r - 4)) := congrArg (u ^ ·) hr_split
    rw [hup, pow_add, pow_add, hu2]
    have hu4 : qS ((r : ZMod (r ^ 2)) * (K : ZMod (r ^ 2))) *
        qS ((r : ZMod (r ^ 2)) * (K : ZMod (r ^ 2))) = 0 := by
      rw [q_mul_qS]
      apply Quaternion.ext
      · rw [Quaternion.re_zero]; dsimp [qS]; linear_combination (K : ZMod (r ^ 2)) ^ 2 * hr2_z
      · rw [Quaternion.imI_zero]; dsimp [qS]; ring
      · rw [Quaternion.imJ_zero]; dsimp [qS]; ring
      · rw [Quaternion.imK_zero]; dsimp [qS]; ring
    rw [hu4, zero_mul]
  rw [Finset.sum_range_succ]
  have hr_rng1 : Finset.range r = Finset.range ((r - 1) + 1) := congrArg Finset.range (by omega)
  have hr_rng2 : Finset.range (r - 1) = Finset.range ((r - 2) + 1) :=
    congrArg Finset.range (by omega)
  rw [hr_rng1, Finset.sum_range_succ', hr_rng2, Finset.sum_range_succ']
  simp only [zero_add, pow_one, pow_zero, one_mul, mul_one, Nat.sub_zero, Nat.sub_self,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one]
  rw [hcr, hur, add_zero]
  have hsum0 : ∑ x ∈ Finset.range (r - 2),
      u ^ (x + 1 + 1) * c ^ (r - (x + 1 + 1)) * (r.choose (x + 1 + 1) : Quaternion (ZMod (r ^ 2))) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    simpa [add_assoc] using hmid0 x hx
  rw [hsum0, zero_add, hrc1, add_comm]

private lemma q_conj_mul (a b v : Quaternion ℤ) :
    a * (b * v * star b) * star a = (a * b) * v * star (a * b) := by
  rw [star_mul]
  simp only [mul_assoc]

private lemma q_conj_normSq (q v : Quaternion ℤ) :
    (q * v * star q).normSq = v.normSq * q.normSq ^ 2 := by
  rw [q_normSq_mul, q_normSq_mul, Quaternion.normSq_star]
  ring

private lemma lift_step_finish (r s p e_tot : ℕ) (qR q1 v0 : Quaternion ℤ) (t : ℕ) (w : ℤ)
    (hv0_re : v0.re = 0)
    (hv0_ns : v0.normSq = (r : ℤ) * s)
    (he_tot : (qR ^ t * q1).normSq = (p ^ e_tot : ℤ))
    (hw : (qR ^ t * (q1 * v0 * star q1) * star (qR ^ t)).imK = ((r ^ 2 : ℕ) : ℤ) * w) :
    (qR ^ t * (q1 * v0 * star q1) * star (qR ^ t)).imI ^ 2 +
      (qR ^ t * (q1 * v0 * star q1) * star (qR ^ t)).imJ ^ 2 + (r : ℤ) ^ 4 * w ^ 2 =
      (r : ℤ) * s * (p ^ e_tot : ℤ) ^ 2 := by
  let v2 : Quaternion ℤ := qR ^ t * (q1 * v0 * star q1) * star (qR ^ t)
  have hv2_eq : v2 = (qR ^ t * q1) * v0 * star (qR ^ t * q1) := q_conj_mul (qR ^ t) q1 v0
  have hv2_re : v2.re = 0 := by
    rw [hv2_eq]; exact q_conj_re_zero (qR ^ t * q1) v0 hv0_re
  have hv2_ns : v2.normSq = (r : ℤ) * s * (p ^ e_tot : ℤ) ^ 2 := by
    rw [hv2_eq, q_conj_normSq, hv0_ns, he_tot]
  have hsum_v2 : v2.imI ^ 2 + v2.imJ ^ 2 + v2.imK ^ 2 = (r : ℤ) * s * (p ^ e_tot : ℤ) ^ 2 := by
    have := hv2_ns
    rw [Quaternion.normSq_def', hv2_re] at this
    linear_combination this
  change v2.imI ^ 2 + v2.imJ ^ 2 + (r : ℤ) ^ 4 * w ^ 2 = _
  rw [← hsum_v2, hw]
  push_cast; ring

private lemma lift_step_imK_mod_r2 {r : ℕ} [Fact r.Prime] (hr5 : 5 ≤ r)
    (Q v1 : Quaternion ℤ) (k1 : ℤ) (hk1 : v1.imK = r * k1)
    (hQre : (Q.re : ZMod r) = 1)
    (hQns : ((Q.imI ^ 2 + Q.imJ ^ 2 + Q.imK ^ 2 : ℤ) : ZMod r) = 0)
    (hΔ : ((Q.imI * v1.imJ - Q.imJ * v1.imI : ℤ) : ZMod r) ≠ 0) :
    ∃ t : ℕ, (((Q ^ r) ^ t * v1 * star ((Q ^ r) ^ t)).imK : ZMod (r ^ 2)) = 0 := by
  let qR : Quaternion ℤ := Q ^ r
  let u_int : Quaternion ℤ := ⟨0, Q.imI, Q.imJ, Q.imK⟩
  have hqR_mod : qCast (r := r ^ 2) qR = 1 + (r : ℕ) • qCast (r := r ^ 2) u_int :=
    qpow_r_mod_r2 hr5 Q hQre hQns
  let Δ : ZMod r :=
    2 * ((Q.imI : ZMod r) * (v1.imJ : ZMod r) - (Q.imJ : ZMod r) * (v1.imI : ZMod r))
  have hΔ' : (Q.imI : ZMod r) * (v1.imJ : ZMod r) - (Q.imJ : ZMod r) * (v1.imI : ZMod r) ≠ 0 := by
    push_cast at hΔ; exact hΔ
  have hΔ0 : Δ ≠ 0 := mul_ne_zero (two_ne_zero_zmod hr5) hΔ'
  let t : ℕ := (-(k1 : ZMod r) * Δ⁻¹).val
  have ht_mod : (k1 : ZMod r) + (t : ZMod r) * Δ = 0 := by
    dsimp [t]
    rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hΔ0, mul_one, add_neg_cancel]
  let v2 : Quaternion ℤ := qR ^ t * v1 * star (qR ^ t)
  have hr2_z : (r : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, sq]
  let u_mod : Quaternion (ZMod (r ^ 2)) := qCast (r := r ^ 2) u_int
  have hr_cast : ((r : ℕ) : Quaternion (ZMod (r ^ 2))) = qS (r : ZMod (r ^ 2)) := by
    apply Quaternion.ext <;> simp [qS]
  have hr_smul_eq : (r : ℕ) • u_mod = qS (r : ZMod (r ^ 2)) * u_mod := by
    rw [nsmul_eq_mul, hr_cast]
  have hrr0 : qS (r : ZMod (r ^ 2)) * qS (r : ZMod (r ^ 2)) = 0 := by
    rw [qS_mul, hr2_z]
    apply Quaternion.ext
    · rw [Quaternion.re_zero]; dsimp [qS]
    · rw [Quaternion.imI_zero]; dsimp [qS]
    · rw [Quaternion.imJ_zero]; dsimp [qS]
    · rw [Quaternion.imK_zero]; dsimp [qS]
  have hr_smul_sq0 : ((r : ℕ) • u_mod) * ((r : ℕ) • u_mod) = 0 := by
    rw [hr_smul_eq]
    calc (qS (r : ZMod (r ^ 2)) * u_mod) * (qS (r : ZMod (r ^ 2)) * u_mod)
        = qS (r : ZMod (r ^ 2)) * (u_mod * qS (r : ZMod (r ^ 2))) * u_mod := by
          simp only [mul_assoc]
      _ = qS (r : ZMod (r ^ 2)) * (qS (r : ZMod (r ^ 2)) * u_mod) * u_mod := by
          rw [(qS_comm (r : ZMod (r ^ 2)) u_mod).symm]
      _ = (qS (r : ZMod (r ^ 2)) * qS (r : ZMod (r ^ 2))) * u_mod * u_mod := by
          simp only [mul_assoc]
      _ = 0 := by rw [hrr0, zero_mul, zero_mul]
  have hqt_pow : ∀ j : ℕ, (1 + (r : ℕ) • u_mod) ^ j = 1 + (j * r : ℕ) • u_mod := by
    intro j
    induction j with
    | zero => rw [pow_zero, zero_mul, zero_smul, add_zero]
    | succ j ih =>
      rw [pow_add _ j 1, pow_one, ih]
      have hmul_c : ((j * r : ℕ) • u_mod) * ((r : ℕ) • u_mod) = 0 := by
        rw [show (j * r : ℕ) • u_mod = j • ((r : ℕ) • u_mod) by rw [smul_smul],
          smul_mul_assoc, hr_smul_sq0, smul_zero]
      rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hmul_c, add_zero, add_assoc,
        ← add_nsmul, show r + j * r = (j + 1) * r by ring]
  have hqRt_cast : qCast (r := r ^ 2) (qR ^ t) = 1 + (t * r : ℕ) • u_mod := by
    rw [RingHom.map_pow, hqR_mod, hqt_pow t]
  have hstar_u : star u_mod = -u_mod := by
    apply Quaternion.ext
    · rw [Quaternion.re_star, Quaternion.re_neg]
      change ((0 : ℤ) : ZMod (r ^ 2)) = -((0 : ℤ) : ZMod (r ^ 2))
      rw [Int.cast_zero, neg_zero]
    · rw [Quaternion.imI_star, Quaternion.imI_neg]
    · rw [Quaternion.imJ_star, Quaternion.imJ_neg]
    · rw [Quaternion.imK_star, Quaternion.imK_neg]
  have hqRt_star : qCast (r := r ^ 2) (star (qR ^ t)) = 1 - (t * r : ℕ) • u_mod := by
    rw [qCast_star, hqRt_cast, star_add, star_one, star_nsmul, hstar_u, smul_neg, sub_eq_add_neg]
  let v1_mod : Quaternion (ZMod (r ^ 2)) := qCast (r := r ^ 2) v1
  have hv2_mod : qCast (r := r ^ 2) v2 = v1_mod +
      (t * r : ℕ) • (u_mod * v1_mod - v1_mod * u_mod) := by
    dsimp [v2]
    rw [RingHom.map_mul, RingHom.map_mul, hqRt_cast, hqRt_star]
    change (1 + (t * r : ℕ) • u_mod) * v1_mod * (1 - (t * r : ℕ) • u_mod) = _
    have hquad : ((t * r : ℕ) • u_mod) * v1_mod * ((t * r : ℕ) • u_mod) = 0 := by
      rw [show (t * r : ℕ) • u_mod = t • ((r : ℕ) • u_mod) by rw [smul_smul],
        smul_mul_assoc t, smul_mul_assoc t, mul_smul_comm t]
      have hinner : ((r : ℕ) • u_mod) * v1_mod * ((r : ℕ) • u_mod) = 0 := by
        rw [hr_smul_eq]
        calc (qS (r : ZMod (r ^ 2)) * u_mod) * v1_mod * (qS (r : ZMod (r ^ 2)) * u_mod)
            = qS (r : ZMod (r ^ 2)) * ((u_mod * v1_mod) * qS (r : ZMod (r ^ 2))) * u_mod := by
              simp only [mul_assoc]
          _ = qS (r : ZMod (r ^ 2)) * (qS (r : ZMod (r ^ 2)) * (u_mod * v1_mod)) * u_mod := by
              rw [(qS_comm (r : ZMod (r ^ 2)) (u_mod * v1_mod)).symm]
          _ = (qS (r : ZMod (r ^ 2)) * qS (r : ZMod (r ^ 2))) * (u_mod * v1_mod) * u_mod := by
              simp only [mul_assoc]
          _ = 0 := by rw [hrr0, zero_mul, zero_mul]
      rw [hinner, smul_zero, smul_zero]
    rw [add_mul, one_mul, mul_sub, mul_one, add_mul, hquad, add_zero, smul_mul_assoc,
      mul_smul_comm, smul_sub]
    abel
  refine ⟨t, ?_⟩
  have hk_eq := congrArg QuaternionAlgebra.imK hv2_mod
  change (qCast (r := r ^ 2) v2).imK = _ at hk_eq
  rw [qCast_imK] at hk_eq
  have himK_com : (u_mod * v1_mod - v1_mod * u_mod).imK =
      ((2 * (Q.imI * v1.imJ - Q.imJ * v1.imI) : ℤ) : ZMod (r ^ 2)) := by
    have hsub : (u_mod * v1_mod - v1_mod * u_mod).imK =
        (u_mod * v1_mod).imK - (v1_mod * u_mod).imK := rfl
    rw [hsub, Quaternion.imK_mul, Quaternion.imK_mul]
    have hur : u_mod.re = 0 := Int.cast_zero
    have hui : u_mod.imI = (Q.imI : ZMod (r ^ 2)) := rfl
    have huj : u_mod.imJ = (Q.imJ : ZMod (r ^ 2)) := rfl
    have huk : u_mod.imK = (Q.imK : ZMod (r ^ 2)) := rfl
    have hvr : v1_mod.re = (v1.re : ZMod (r ^ 2)) := qCast_re v1
    have hvi : v1_mod.imI = (v1.imI : ZMod (r ^ 2)) := qCast_imI v1
    have hvj : v1_mod.imJ = (v1.imJ : ZMod (r ^ 2)) := qCast_imJ v1
    have hvk : v1_mod.imK = (v1.imK : ZMod (r ^ 2)) := qCast_imK v1
    rw [hur, hui, huj, huk, hvr, hvi, hvj, hvk]
    push_cast; ring
  have hk_dvd_sub : (r : ℤ) ∣ k1 + t * (2 * (Q.imI * v1.imJ - Q.imJ * v1.imI)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    dsimp [Δ] at ht_mod
    exact ht_mod
  obtain ⟨q, hq⟩ := hk_dvd_sub
  have hk_sq : v1.imK + (t : ℤ) * r * (2 * (Q.imI * v1.imJ - Q.imJ * v1.imI)) = r ^ 2 * q := by
    calc v1.imK + (t : ℤ) * r * (2 * (Q.imI * v1.imJ - Q.imJ * v1.imI))
        = r * (k1 + t * (2 * (Q.imI * v1.imJ - Q.imJ * v1.imI))) := by rw [hk1]; ring
      _ = r * (r * q) := by rw [hq]
      _ = r ^ 2 * q := by ring
  have hk_zmod : ((v1.imK + (t : ℤ) * r * (2 * (Q.imI * v1.imJ - Q.imJ * v1.imI)) : ℤ) :
      ZMod (r ^ 2)) = 0 := by
    rw [hk_sq]; push_cast
    have : (r : ZMod (r ^ 2)) ^ 2 = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    rw [this, zero_mul]
  rw [hk_eq]
  have hadd_k : (v1_mod + (t * r : ℕ) • (u_mod * v1_mod - v1_mod * u_mod)).imK =
      v1_mod.imK + ((t * r : ℕ) : ZMod (r ^ 2)) * (u_mod * v1_mod - v1_mod * u_mod).imK := by
    change v1_mod.imK + (t * r : ℕ) • (u_mod * v1_mod - v1_mod * u_mod).imK = _
    rw [nsmul_eq_mul]
  rw [hadd_k, himK_com]
  dsimp [v1_mod]
  push_cast at hk_zmod ⊢
  linear_combination hk_zmod

lemma divide_pair {r : ℕ} [Fact r.Prime] (hr4 : r % 4 = 1) (m X Y : ℕ)
    (h : r * m = X ^ 2 + Y ^ 2) : ∃ u v : ℕ, m = u ^ 2 + v ^ 2 := by
  have hr_prime : r.Prime := Fact.out
  rcases eq_or_ne m 0 with rfl | hm0
  · exact ⟨0, 0, rfl⟩
  rw [Nat.eq_sq_add_sq_iff]
  intro q hq hq3
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqdvd : q ∣ m := Nat.dvd_of_mem_primeFactors hq
  have hqr_ne : q ≠ r := by
    rintro rfl; omega
  have hqndvd_r : ¬ q ∣ r := fun hd =>
    hqr_ne ((Nat.dvd_prime hr_prime).mp hd |>.resolve_left hqp.ne_one)
  have hq_fact : Fact q.Prime := ⟨hqp⟩
  have hrm_mem : q ∈ (r * m).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hqp, dvd_mul_of_dvd_right hqdvd r, mul_ne_zero hr_prime.ne_zero hm0⟩
  have heven : Even (padicValNat q (r * m)) := (Nat.eq_sq_add_sq_iff.mp ⟨X, Y, h⟩) q hrm_mem hq3
  rw [padicValNat.mul hr_prime.ne_zero hm0, padicValNat.eq_zero_of_not_dvd hqndvd_r, zero_add] at heven
  exact heven

private lemma zmod_neg_sub_ne_zero {r : ℕ} [Fact r.Prime] (hr5 : 5 ≤ r)
    {a b c d : ZMod r} (hc : c ≠ 0) (hd : d ≠ 0)
    (h1 : a * c - b * d = 0) (h2 : a * c - (-b) * d = 0) :
    a = 0 ∧ b = 0 := by
  have hadd : a * c + b * d = 0 := by linear_combination h2
  have h2a : 2 * a * c = 0 := by linear_combination h1 + hadd
  have h2b : 2 * b * d = 0 := by linear_combination hadd - h1
  have ha : a = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp h2a).resolve_right hc)).resolve_left (two_ne_zero_zmod hr5)
  have hb : b = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp h2b).resolve_right hd)).resolve_left (two_ne_zero_zmod hr5)
  exact ⟨ha, hb⟩

private lemma natAbs_sq_cast (x : ℤ) : ((x.natAbs : ℕ) : ℤ) ^ 2 = x ^ 2 := by
  rcases Int.natAbs_eq x with h | h
  · conv_rhs => rw [h]
  · conv_rhs => rw [h]; ring

private def S0_monoid (p : ℕ) : Submonoid (Quaternion ℤ) :=
  Submonoid.closure { q : Quaternion ℤ | q.normSq = (p : ℤ) }

private lemma S0_monoid_norm {p : ℕ} (q : Quaternion ℤ) (hq : q ∈ S0_monoid p) :
    ∃ e : ℕ, q.normSq = (p ^ e : ℤ) := by
  induction hq using Submonoid.closure_induction with
  | mem x hx => exact ⟨1, by simpa using hx⟩
  | one => exact ⟨0, by simp⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨ex, hx⟩ := ihx
    obtain ⟨ey, hy⟩ := ihy
    refine ⟨ex + ey, ?_⟩
    rw [q_normSq_mul, hx, hy, ← pow_add]

private def H_subgroup (p r : ℕ) [Fact r.Prime] (ir : ZMod r) (hir : ir ^ 2 = -1) :
    Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) where
  carrier := { A | ∃ q ∈ S0_monoid p, (A : Matrix (Fin 2) (Fin 2) (ZMod r)) = toMat ir hir (qCast q) }
  one_mem' := ⟨1, (S0_monoid p).one_mem, by simp⟩
  mul_mem' := by
    rintro A B ⟨qA, hqA, hA⟩ ⟨qB, hqB, hB⟩
    exact ⟨qA * qB, (S0_monoid p).mul_mem hqA hqB, by
      rw [Matrix.SpecialLinearGroup.coe_mul, hA, hB, ← RingHom.map_mul, ← RingHom.map_mul]⟩
  inv_mem' := by
    classical
    rintro A ⟨qA, hqA, hA⟩
    let m : ℕ := orderOf A - 1
    have hm_pos : 0 < orderOf A := orderOf_pos A
    have hAinv : A⁻¹ = A ^ m := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_add_cancel hm_pos, pow_orderOf_eq_one]
    refine ⟨qA ^ m, (S0_monoid p).pow_mem hqA m, ?_⟩
    have hpow : ∀ k : ℕ, ((A ^ k : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
        Matrix (Fin 2) (Fin 2) (ZMod r)) = toMat ir hir (qCast (qA ^ k)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, hA, pow_succ,
          RingHom.map_mul, RingHom.map_mul]
    rw [hAinv]
    exact hpow m

private lemma quat_sl2_top (p r : ℕ) [Fact p.Prime] [Fact r.Prime]
    (hp : p.Prime) (hp8 : p % 8 = 1) (hr_gt : r > 2 * p)
    (hr40 : r % 40 = 13) (ir : ZMod r) (hir : ir ^ 2 = -1) :
    ∃ (q_i_base : Quaternion ℤ) (U : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)),
      q_i_base ∈ S0_monoid p ∧ qCast (r := r) q_i_base = ⟨0, 1, 0, 0⟩ ∧
      orderOf U = r ∧ Matrix.trace (U : Matrix (Fin 2) (Fin 2) (ZMod r)) = 2 ∧
      H_subgroup p r ir hir = ⊤ := by
  classical
  have hr5 : 5 ≤ r := by omega
  have hr4 : r % 4 = 1 := by omega
  obtain ⟨a0, b0, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega : p % 4 ≠ 3)
  have ha0_pos : 0 < a0 := by
    by_contra h0
    have ha0 : a0 = 0 := by omega
    rw [ha0, zero_pow two_ne_zero, zero_add] at hab
    have hd : b0 ∣ p := ⟨b0, by linarith [sq b0]⟩
    rcases (Nat.dvd_prime hp).mp hd with h1 | hbp
    · rw [h1] at hab; norm_num at hab; exact absurd hab.symm hp.ne_one
    · rw [hbp] at hab; nlinarith [hp.two_le]
  have hb0_pos : 0 < b0 := by
    by_contra h0
    have hb0 : b0 = 0 := by omega
    rw [hb0, zero_pow two_ne_zero, add_zero] at hab
    have hd : a0 ∣ p := ⟨a0, by linarith [sq a0]⟩
    rcases (Nat.dvd_prime hp).mp hd with h1 | hap
    · rw [h1] at hab; norm_num at hab; exact absurd hab.symm hp.ne_one
    · rw [hap] at hab; nlinarith [hp.two_le]
  have ha0_ne_b0 : a0 ≠ b0 := by
    intro heq
    rw [heq] at hab
    have heven : 2 ∣ p := ⟨b0 ^ 2, by omega⟩
    have h2p := (Nat.dvd_prime hp).mp heven
    omega
  have ha0_lt : a0 < p := by nlinarith
  have hb0_lt : b0 < p := by nlinarith
  let S0 : Submonoid (Quaternion ℤ) := S0_monoid p
  let H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) := H_subgroup p r ir hir
  have hp_ne_r : (p : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  have ha0_ne_r : (a0 : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd; exact absurd (Nat.le_of_dvd ha0_pos hd) (by omega)
  have hb0_ne_r : (b0 : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd; exact absurd (Nat.le_of_dvd hb0_pos hd) (by omega)
  have hab_diff_ne_r : ((a0 : ZMod r) - (b0 : ZMod r)) ≠ 0 := by
    intro h
    have h1 : (a0 : ZMod r) = (b0 : ZMod r) := sub_eq_zero.mp h
    have hval := congrArg ZMod.val h1
    rw [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at hval
    exact ha0_ne_b0 hval
  have hab_sum_ne_r : ((a0 : ZMod r) + (b0 : ZMod r)) ≠ 0 := by
    intro h
    have h1 : ((a0 + b0 : ℕ) : ZMod r) = 0 := by push_cast; exact h
    rw [ZMod.natCast_eq_zero_iff] at h1
    exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
  let q_abi : Quaternion ℤ := ⟨a0, b0, 0, 0⟩
  let q_anbi : Quaternion ℤ := ⟨a0, -b0, 0, 0⟩
  let q_baj : Quaternion ℤ := ⟨b0, a0, 0, 0⟩
  have hab_z : (a0 : ℤ) ^ 2 + (b0 : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hab
  have hq_abi_ns : q_abi.normSq = (p : ℤ) := by
    rw [Quaternion.normSq_def']; dsimp [q_abi]; linear_combination hab_z
  have hq_anbi_ns : q_anbi.normSq = (p : ℤ) := by
    rw [Quaternion.normSq_def']; dsimp [q_anbi]; linear_combination hab_z
  have hq_baj_ns : q_baj.normSq = (p : ℤ) := by
    rw [Quaternion.normSq_def']; dsimp [q_baj]; linear_combination hab_z
  have hq_abi_S0 : q_abi ∈ S0 := Submonoid.subset_closure hq_abi_ns
  have hq_anbi_S0 : q_anbi ∈ S0 := Submonoid.subset_closure hq_anbi_ns
  have hq_baj_S0 : q_baj ∈ S0 := Submonoid.subset_closure hq_baj_ns
  let q_p : Quaternion ℤ := q_abi * q_anbi
  have hq_p_eq : q_p = ⟨(p : ℤ), 0, 0, 0⟩ := by
    apply Quaternion.ext
    · rw [Quaternion.re_mul]; dsimp [q_abi, q_anbi]; linear_combination hab_z
    · rw [Quaternion.imI_mul]; dsimp [q_abi, q_anbi]; ring
    · rw [Quaternion.imJ_mul]; dsimp [q_abi, q_anbi]; ring
    · rw [Quaternion.imK_mul]; dsimp [q_abi, q_anbi]; ring
  have hq_p_S0 : q_p ∈ S0 := S0.mul_mem hq_abi_S0 hq_anbi_S0
  have hp_flt : (p : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hp_ne_r
  have hp_inv_eq : (p : ZMod r) * (p : ZMod r) ^ (r - 2) = 1 := by
    have hr12 : 1 + (r - 2) = r - 1 := by omega
    calc (p : ZMod r) * (p : ZMod r) ^ (r - 2) = (p : ZMod r) ^ (1 + (r - 2)) := by
          rw [pow_add, pow_one]
      _ = (p : ZMod r) ^ (r - 1) := by rw [hr12]
      _ = 1 := hp_flt
  let pi : ZMod r := (p : ZMod r) ^ (r - 2)
  have hpi_ne : pi ≠ 0 := pow_ne_zero _ hp_ne_r
  have h4_ne_r : (4 : ZMod r) ≠ 0 := by
    change ((4 : ℕ) : ZMod r) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd; exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  have hq_p_cast : qCast (r := r) (q_p ^ (r - 2)) = qS pi := by
    rw [RingHom.map_pow, hq_p_eq]
    have h1 : qCast (r := r) ⟨(p : ℤ), 0, 0, 0⟩ = qS (p : ZMod r) := by
      rw [qCast_mk]; push_cast; rfl
    rw [h1, qS_pow]
  have hdet_q : ∀ q : Quaternion ℤ, q ∈ S0 → (qCast (r := r) q).normSq = 1 →
      ∃ g : H, (g.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) = toMat ir hir (qCast (r := r) q) := by
    intro q hq hns
    refine ⟨⟨⟨toMat ir hir (qCast (r := r) q), by rw [det_toMat ir hir, hns]⟩, q, hq, rfl⟩, rfl⟩
  let q_i_base : Quaternion ℤ := q_abi * q_baj * q_p ^ (r - 2)
  have hqi_S0 : q_i_base ∈ S0 :=
    S0.mul_mem (S0.mul_mem hq_abi_S0 hq_baj_S0) (S0.pow_mem hq_p_S0 _)
  have hqi_cast : qCast (r := r) q_i_base = ⟨0, 1, 0, 0⟩ := by
    dsimp [q_i_base]
    have h_op : qCast (r := r) (q_abi * q_baj) = ⟨0, (p : ZMod r), 0, 0⟩ := by
      have h_int : q_abi * q_baj = ⟨0, (p : ℤ), 0, 0⟩ := by
        apply Quaternion.ext
        · rw [Quaternion.re_mul]; dsimp [q_abi, q_baj]; ring
        · rw [Quaternion.imI_mul]; dsimp [q_abi, q_baj]; linear_combination hab_z
        · rw [Quaternion.imJ_mul]; dsimp [q_abi, q_baj]; ring
        · rw [Quaternion.imK_mul]; dsimp [q_abi, q_baj]; ring
      rw [h_int, qCast_mk]; apply Quaternion.ext <;> simp
    rw [RingHom.map_mul, hq_p_cast, q_mul_qS, h_op]
    apply Quaternion.ext <;> simp [pi, hp_inv_eq]
  let q_ajb : Quaternion ℤ := ⟨a0, 0, b0, 0⟩
  let q_bja : Quaternion ℤ := ⟨b0, 0, a0, 0⟩
  let q_akb : Quaternion ℤ := ⟨a0, 0, 0, b0⟩
  let q_bka : Quaternion ℤ := ⟨b0, 0, 0, a0⟩
  have hq_ajb_ns : q_ajb.normSq = (p : ℤ) := by
    rw [Quaternion.normSq_def']; dsimp [q_ajb]; linear_combination hab_z
  have hq_bja_ns : q_bja.normSq = (p : ℤ) := by
    rw [Quaternion.normSq_def']; dsimp [q_bja]; linear_combination hab_z
  have hq_akb_ns : q_akb.normSq = (p : ℤ) := by
    rw [Quaternion.normSq_def']; dsimp [q_akb]; linear_combination hab_z
  have hq_bka_ns : q_bka.normSq = (p : ℤ) := by
    rw [Quaternion.normSq_def']; dsimp [q_bka]; linear_combination hab_z
  have hq_ajb_S0 : q_ajb ∈ S0 := Submonoid.subset_closure hq_ajb_ns
  have hq_bja_S0 : q_bja ∈ S0 := Submonoid.subset_closure hq_bja_ns
  have hq_akb_S0 : q_akb ∈ S0 := Submonoid.subset_closure hq_akb_ns
  have hq_bka_S0 : q_bka ∈ S0 := Submonoid.subset_closure hq_bka_ns
  let q_j_base : Quaternion ℤ := q_ajb * q_bja * q_p ^ (r - 2)
  let q_k_base : Quaternion ℤ := q_akb * q_bka * q_p ^ (r - 2)
  have hqj_S0 : q_j_base ∈ S0 :=
    S0.mul_mem (S0.mul_mem hq_ajb_S0 hq_bja_S0) (S0.pow_mem hq_p_S0 _)
  have hqk_S0 : q_k_base ∈ S0 :=
    S0.mul_mem (S0.mul_mem hq_akb_S0 hq_bka_S0) (S0.pow_mem hq_p_S0 _)
  have hqj_cast : qCast (r := r) q_j_base = ⟨0, 0, 1, 0⟩ := by
    dsimp [q_j_base]
    have h_op : qCast (r := r) (q_ajb * q_bja) = ⟨0, 0, (p : ZMod r), 0⟩ := by
      have h_int : q_ajb * q_bja = ⟨0, 0, (p : ℤ), 0⟩ := by
        apply Quaternion.ext
        · rw [Quaternion.re_mul]; dsimp [q_ajb, q_bja]; ring
        · rw [Quaternion.imI_mul]; dsimp [q_ajb, q_bja]; ring
        · rw [Quaternion.imJ_mul]; dsimp [q_ajb, q_bja]; linear_combination hab_z
        · rw [Quaternion.imK_mul]; dsimp [q_ajb, q_bja]; ring
      rw [h_int, qCast_mk]; apply Quaternion.ext <;> simp
    rw [RingHom.map_mul, hq_p_cast, q_mul_qS, h_op]
    apply Quaternion.ext <;> simp [pi, hp_inv_eq]
  have hqk_cast : qCast (r := r) q_k_base = ⟨0, 0, 0, 1⟩ := by
    dsimp [q_k_base]
    have h_op : qCast (r := r) (q_akb * q_bka) = ⟨0, 0, 0, (p : ZMod r)⟩ := by
      have h_int : q_akb * q_bka = ⟨0, 0, 0, (p : ℤ)⟩ := by
        apply Quaternion.ext
        · rw [Quaternion.re_mul]; dsimp [q_akb, q_bka]; ring
        · rw [Quaternion.imI_mul]; dsimp [q_akb, q_bka]; ring
        · rw [Quaternion.imJ_mul]; dsimp [q_akb, q_bka]; ring
        · rw [Quaternion.imK_mul]; dsimp [q_akb, q_bka]; linear_combination hab_z
      rw [h_int, qCast_mk]; apply Quaternion.ext <;> simp
    rw [RingHom.map_mul, hq_p_cast, q_mul_qS, h_op]
    apply Quaternion.ext <;> simp [pi, hp_inv_eq]
  have h_unit_ns : ∀ {x : Quaternion ℤ}, qCast (r := r) x = ⟨0, 1, 0, 0⟩ ∨
      qCast (r := r) x = ⟨0, 0, 1, 0⟩ ∨ qCast (r := r) x = ⟨0, 0, 0, 1⟩ →
      (qCast (r := r) x).normSq = 1 := by
    intro x hx
    rw [Quaternion.normSq_def']
    rcases hx with h | h | h <;> rw [h] <;> simp
  obtain ⟨qi, hqi_eq⟩ := hdet_q q_i_base hqi_S0 (h_unit_ns (Or.inl hqi_cast))
  obtain ⟨qj, hqj_eq⟩ := hdet_q q_j_base hqj_S0 (h_unit_ns (Or.inr (Or.inl hqj_cast)))
  obtain ⟨qk, hqk_eq⟩ := hdet_q q_k_base hqk_S0 (h_unit_ns (Or.inr (Or.inr hqk_cast)))
  rw [hqi_cast] at hqi_eq
  rw [hqj_cast] at hqj_eq
  rw [hqk_cast] at hqk_eq
  let q_h1 : Quaternion ℤ := q_abi * q_abi * q_p ^ (r - 2)
  let q_h2 : Quaternion ℤ := q_ajb * q_ajb * q_p ^ (r - 2)
  let q_h3 : Quaternion ℤ := q_akb * q_akb * q_p ^ (r - 2)
  have hq_h1_S0 : q_h1 ∈ S0 := S0.mul_mem (S0.mul_mem hq_abi_S0 hq_abi_S0) (S0.pow_mem hq_p_S0 _)
  have hq_h2_S0 : q_h2 ∈ S0 := S0.mul_mem (S0.mul_mem hq_ajb_S0 hq_ajb_S0) (S0.pow_mem hq_p_S0 _)
  have hq_h3_S0 : q_h3 ∈ S0 := S0.mul_mem (S0.mul_mem hq_akb_S0 hq_akb_S0) (S0.pow_mem hq_p_S0 _)
  have h_prod_inv_ns : ∀ u1 u2 : Quaternion ℤ, u1.normSq = (p : ℤ) → u2.normSq = (p : ℤ) →
      (qCast (r := r) (u1 * u2 * q_p ^ (r - 2))).normSq = 1 := by
    intro u1 u2 hu1 hu2
    rw [RingHom.map_mul, RingHom.map_mul, q_normSq_mul, q_normSq_mul,
      normSq_qCast, normSq_qCast, normSq_qCast, hu1, hu2]
    have hp_ns : (q_p ^ (r - 2)).normSq = (p : ℤ) ^ (2 * (r - 2)) := by
      have hp1 : q_p.normSq = (p : ℤ) ^ 2 := by
        rw [Quaternion.normSq_def', hq_p_eq]; simp
      rw [q_normSq_pow, hp1, ← pow_mul]
    rw [hp_ns]
    push_cast
    calc (p : ZMod r) * (p : ZMod r) * (p : ZMod r) ^ (2 * (r - 2))
        = ((p : ZMod r) * (p : ZMod r) ^ (r - 2)) ^ 2 := by ring
      _ = 1 := by rw [hp_inv_eq, one_pow]
  obtain ⟨h1, hh1_eq⟩ := hdet_q q_h1 hq_h1_S0 (h_prod_inv_ns q_abi q_abi hq_abi_ns hq_abi_ns)
  obtain ⟨h2, hh2_eq⟩ := hdet_q q_h2 hq_h2_S0 (h_prod_inv_ns q_ajb q_ajb hq_ajb_ns hq_ajb_ns)
  obtain ⟨h3, hh3_eq⟩ := hdet_q q_h3 hq_h3_S0 (h_prod_inv_ns q_akb q_akb hq_akb_ns hq_akb_ns)
  have hnz_im : (4 : ZMod r) * (a0 : ZMod r) * (b0 : ZMod r) * ((a0 : ZMod r) - b0) *
      ((a0 : ZMod r) + b0) * pi ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h4_ne_r ha0_ne_r) hb0_ne_r)
      hab_diff_ne_r) hab_sum_ne_r) (pow_ne_zero 2 hpi_ne)
  let r_h : ZMod r := ((a0 : ZMod r) ^ 2 - (b0 : ZMod r) ^ 2) * pi
  let v_h : ZMod r := 2 * (a0 : ZMod r) * (b0 : ZMod r) * pi
  have hq_h1_cast : qCast (r := r) q_h1 = ⟨r_h, v_h, 0, 0⟩ := by
    dsimp [q_h1]
    have h_op : qCast (r := r) (q_abi * q_abi) =
        ⟨(a0 : ZMod r) ^ 2 - (b0 : ZMod r) ^ 2, 2 * (a0 : ZMod r) * (b0 : ZMod r), 0, 0⟩ := by
      have h1 : q_abi * q_abi = ⟨(a0 : ℤ) ^ 2 - (b0 : ℤ) ^ 2, 2 * (a0 : ℤ) * b0, 0, 0⟩ := by
        apply Quaternion.ext
        · rw [Quaternion.re_mul]; dsimp [q_abi]; ring
        · rw [Quaternion.imI_mul]; dsimp [q_abi]; ring
        · rw [Quaternion.imJ_mul]; dsimp [q_abi]; ring
        · rw [Quaternion.imK_mul]; dsimp [q_abi]; ring
      rw [h1, qCast_mk]; apply Quaternion.ext <;> simp
    rw [RingHom.map_mul, hq_p_cast, q_mul_qS, h_op]
    apply Quaternion.ext <;> simp [r_h, v_h]
  have hq_h2_cast : qCast (r := r) q_h2 = ⟨r_h, 0, v_h, 0⟩ := by
    dsimp [q_h2]
    have h_op : qCast (r := r) (q_ajb * q_ajb) =
        ⟨(a0 : ZMod r) ^ 2 - (b0 : ZMod r) ^ 2, 0, 2 * (a0 : ZMod r) * (b0 : ZMod r), 0⟩ := by
      have h1 : q_ajb * q_ajb = ⟨(a0 : ℤ) ^ 2 - (b0 : ℤ) ^ 2, 0, 2 * (a0 : ℤ) * b0, 0⟩ := by
        apply Quaternion.ext
        · rw [Quaternion.re_mul]; dsimp [q_ajb]; ring
        · rw [Quaternion.imI_mul]; dsimp [q_ajb]; ring
        · rw [Quaternion.imJ_mul]; dsimp [q_ajb]; ring
        · rw [Quaternion.imK_mul]; dsimp [q_ajb]; ring
      rw [h1, qCast_mk]; apply Quaternion.ext <;> simp
    rw [RingHom.map_mul, hq_p_cast, q_mul_qS, h_op]
    apply Quaternion.ext <;> simp [r_h, v_h]
  have hq_h3_cast : qCast (r := r) q_h3 = ⟨r_h, 0, 0, v_h⟩ := by
    dsimp [q_h3]
    have h_op : qCast (r := r) (q_akb * q_akb) =
        ⟨(a0 : ZMod r) ^ 2 - (b0 : ZMod r) ^ 2, 0, 0, 2 * (a0 : ZMod r) * (b0 : ZMod r)⟩ := by
      have h1 : q_akb * q_akb = ⟨(a0 : ℤ) ^ 2 - (b0 : ℤ) ^ 2, 0, 0, 2 * (a0 : ℤ) * b0⟩ := by
        apply Quaternion.ext
        · rw [Quaternion.re_mul]; dsimp [q_akb]; ring
        · rw [Quaternion.imI_mul]; dsimp [q_akb]; ring
        · rw [Quaternion.imJ_mul]; dsimp [q_akb]; ring
        · rw [Quaternion.imK_mul]; dsimp [q_akb]; ring
      rw [h1, qCast_mk]; apply Quaternion.ext <;> simp
    rw [RingHom.map_mul, hq_p_cast, q_mul_qS, h_op]
    apply Quaternion.ext <;> simp [r_h, v_h]
  have hcomm_toMat : ∀ (a b : H) (qa qb : Quaternion (ZMod r)),
      (a.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) = toMat ir hir qa →
      (b.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) = toMat ir hir qb →
      qa * qb = qb * qa → a * b = b * a := by
    intro a b qa qb ha hb hq
    apply Subtype.ext; apply Matrix.SpecialLinearGroup.ext
    intro i j
    have hM : (a.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * b.1 = b.1 * a.1 := by
      rw [ha, hb, ← RingHom.map_mul, ← RingHom.map_mul, hq]
    exact congrFun (congrFun hM i) j
  have h1c : h1 * qi = qi * h1 := by
    refine hcomm_toMat h1 qi (qCast (r := r) q_h1) ⟨0, 1, 0, 0⟩ hh1_eq hqi_eq ?_
    rw [hq_h1_cast]
    let x : Quaternion (ZMod r) := ⟨r_h, v_h, 0, 0⟩
    let y : Quaternion (ZMod r) := ⟨0, 1, 0, 0⟩
    change x * y = y * x
    apply Quaternion.ext
    · rw [Quaternion.re_mul, Quaternion.re_mul]; dsimp [x, y]; ring
    · rw [Quaternion.imI_mul, Quaternion.imI_mul]; dsimp [x, y]; ring
    · rw [Quaternion.imJ_mul, Quaternion.imJ_mul]; dsimp [x, y]; ring
    · rw [Quaternion.imK_mul, Quaternion.imK_mul]; dsimp [x, y]; ring
  have h2c : h2 * qj = qj * h2 := by
    refine hcomm_toMat h2 qj (qCast (r := r) q_h2) ⟨0, 0, 1, 0⟩ hh2_eq hqj_eq ?_
    rw [hq_h2_cast]
    let x : Quaternion (ZMod r) := ⟨r_h, 0, v_h, 0⟩
    let y : Quaternion (ZMod r) := ⟨0, 0, 1, 0⟩
    change x * y = y * x
    apply Quaternion.ext
    · rw [Quaternion.re_mul, Quaternion.re_mul]; dsimp [x, y]; ring
    · rw [Quaternion.imI_mul, Quaternion.imI_mul]; dsimp [x, y]; ring
    · rw [Quaternion.imJ_mul, Quaternion.imJ_mul]; dsimp [x, y]; ring
    · rw [Quaternion.imK_mul, Quaternion.imK_mul]; dsimp [x, y]; ring
  have h3c : h3 * qk = qk * h3 := by
    refine hcomm_toMat h3 qk (qCast (r := r) q_h3) ⟨0, 0, 0, 1⟩ hh3_eq hqk_eq ?_
    rw [hq_h3_cast]
    let x : Quaternion (ZMod r) := ⟨r_h, 0, 0, v_h⟩
    let y : Quaternion (ZMod r) := ⟨0, 0, 0, 1⟩
    change x * y = y * x
    apply Quaternion.ext
    · rw [Quaternion.re_mul, Quaternion.re_mul]; dsimp [x, y]; ring
    · rw [Quaternion.imI_mul, Quaternion.imI_mul]; dsimp [x, y]; ring
    · rw [Quaternion.imJ_mul, Quaternion.imJ_mul]; dsimp [x, y]; ring
    · rw [Quaternion.imK_mul, Quaternion.imK_mul]; dsimp [x, y]; ring
  have htoMat_inj : Function.Injective (toMat ir hir) :=
    toMat_injective (by omega : r ≠ 2) ir hir
  have h_sq_ne_pm1 : ∀ (x : H) (qx : Quaternion (ZMod r)),
      (x.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) = toMat ir hir qx →
      (qx * qx).imI ≠ 0 ∨ (qx * qx).imJ ≠ 0 ∨ (qx * qx).imK ≠ 0 →
      x.1 ^ 2 ≠ 1 ∧ x.1 ^ 2 ≠ -1 := by
    intro x qx hx him
    have h_sq_M : ((x.1 ^ 2 : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
        Matrix (Fin 2) (Fin 2) (ZMod r)) = toMat ir hir (qx * qx) := by
      rw [sq, Matrix.SpecialLinearGroup.coe_mul, hx, ← RingHom.map_mul]
    have hn1 : qx * qx ≠ 1 := by
      intro h
      rcases him with hi | hj | hk
      · exact hi (by rw [h, Quaternion.imI_one])
      · exact hj (by rw [h, Quaternion.imJ_one])
      · exact hk (by rw [h, Quaternion.imK_one])
    have hnn1 : qx * qx ≠ -1 := by
      intro h
      rcases him with hi | hj | hk
      · exact hi (by rw [h, Quaternion.imI_neg, Quaternion.imI_one, neg_zero])
      · exact hj (by rw [h, Quaternion.imJ_neg, Quaternion.imJ_one, neg_zero])
      · exact hk (by rw [h, Quaternion.imK_neg, Quaternion.imK_one, neg_zero])
    refine ⟨fun heq => hn1 (htoMat_inj ?_), fun heq => hnn1 (htoMat_inj ?_)⟩
    · rw [← h_sq_M, heq, Matrix.SpecialLinearGroup.coe_one, RingHom.map_one]
    · rw [← h_sq_M, heq, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
        RingHom.map_neg, RingHom.map_one]
  have h_2rv_eq : 2 * r_h * v_h = (4 : ZMod r) * (a0 : ZMod r) * (b0 : ZMod r) *
      ((a0 : ZMod r) - b0) * ((a0 : ZMod r) + b0) * pi ^ 2 := by
    dsimp [r_h, v_h]; ring
  have h1sq_n1 : h1.1 ^ 2 ≠ 1 ∧ h1.1 ^ 2 ≠ -1 := by
    refine h_sq_ne_pm1 h1 (qCast (r := r) q_h1) hh1_eq (Or.inl ?_)
    rw [Quaternion.imI_mul, hq_h1_cast]
    change r_h * v_h + v_h * r_h + 0 * 0 - 0 * 0 ≠ 0
    rw [show r_h * v_h + v_h * r_h + 0 * 0 - 0 * 0 = 2 * r_h * v_h by ring, h_2rv_eq]
    exact hnz_im
  have h2sq_n1 : h2.1 ^ 2 ≠ 1 ∧ h2.1 ^ 2 ≠ -1 := by
    refine h_sq_ne_pm1 h2 (qCast (r := r) q_h2) hh2_eq (Or.inr (Or.inl ?_))
    rw [Quaternion.imJ_mul, hq_h2_cast]
    change r_h * v_h - 0 * 0 + v_h * r_h + 0 * 0 ≠ 0
    rw [show r_h * v_h - 0 * 0 + v_h * r_h + 0 * 0 = 2 * r_h * v_h by ring, h_2rv_eq]
    exact hnz_im
  have h3sq_n1 : h3.1 ^ 2 ≠ 1 ∧ h3.1 ^ 2 ≠ -1 := by
    refine h_sq_ne_pm1 h3 (qCast (r := r) q_h3) hh3_eq (Or.inr (Or.inr ?_))
    rw [Quaternion.imK_mul, hq_h3_cast]
    change r_h * v_h + 0 * 0 - 0 * 0 + v_h * r_h ≠ 0
    rw [show r_h * v_h + 0 * 0 - 0 * 0 + v_h * r_h = 2 * r_h * v_h by ring, h_2rv_eq]
    exact hnz_im
  let q_m12 : Quaternion ℤ := q_abi * q_ajb * q_p ^ (r - 2)
  have hq_m12_S0 : q_m12 ∈ S0 := S0.mul_mem (S0.mul_mem hq_abi_S0 hq_ajb_S0) (S0.pow_mem hq_p_S0 _)
  have hq_m12_ns : (qCast (r := r) q_m12).normSq = 1 :=
    h_prod_inv_ns q_abi q_ajb hq_abi_ns hq_ajb_ns
  obtain ⟨m12, hm12_eq⟩ := hdet_q q_m12 hq_m12_S0 hq_m12_ns
  have hm12_inv : (m12⁻¹.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) =
      toMat ir hir (star (qCast (r := r) q_m12)) := by
    have hmul_q : qCast (r := r) q_m12 * star (qCast (r := r) q_m12) = 1 := by
      rw [Quaternion.self_mul_star, hq_m12_ns]
      apply Quaternion.ext <;> simp
    have hmul_M : toMat ir hir (qCast (r := r) q_m12) * toMat ir hir (star (qCast (r := r) q_m12)) = 1 := by
      rw [← RingHom.map_mul, hmul_q, RingHom.map_one]
    have h1' : (m12⁻¹.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * m12.1 = 1 := by
      change ((m12.1⁻¹ * m12.1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
        Matrix (Fin 2) (Fin 2) (ZMod r)) = 1
      rw [inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    calc (m12⁻¹.1 : Matrix (Fin 2) (Fin 2) (ZMod r))
        = (m12⁻¹.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) * 1 := (mul_one _).symm
      _ = (m12⁻¹.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) *
            (m12.1 * toMat ir hir (star (qCast (r := r) q_m12))) := by rw [hm12_eq, hmul_M]
      _ = toMat ir hir (star (qCast (r := r) q_m12)) := by rw [← mul_assoc, h1', one_mul]
  have hm12_q : fromMat ir (((m12 * qi * m12⁻¹).1 :
      Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) : Matrix (Fin 2) (Fin 2) (ZMod r)) =
      qCast (r := r) q_m12 * ⟨0, 1, 0, 0⟩ * star (qCast (r := r) q_m12) := by
    let ei : Quaternion (ZMod r) := ⟨0, 1, 0, 0⟩
    have hqi_eq' : (qi.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) = toMat ir hir ei := hqi_eq
    have hM : (((m12 * qi * m12⁻¹).1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
        Matrix (Fin 2) (Fin 2) (ZMod r)) =
        toMat ir hir (qCast (r := r) q_m12 * ei * star (qCast (r := r) q_m12)) := by
      rw [show (m12 * qi * m12⁻¹).1 = m12.1 * qi.1 * m12⁻¹.1 from rfl,
        Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        hm12_eq, hqi_eq', hm12_inv, (toMat ir hir).map_mul, (toMat ir hir).map_mul]
    change fromMat ir (((m12 * qi * m12⁻¹).1 :
      Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) : Matrix (Fin 2) (Fin 2) (ZMod r)) =
      qCast (r := r) q_m12 * ei * star (qCast (r := r) q_m12)
    rw [hM, fromMat_toMat hr5 hir]
  have hm12_cast : qCast (r := r) q_m12 =
      ⟨(a0 : ZMod r) ^ 2 * pi, (a0 : ZMod r) * b0 * pi, (a0 : ZMod r) * b0 * pi, (b0 : ZMod r) ^ 2 * pi⟩ := by
    dsimp [q_m12]
    have h_op : qCast (r := r) (q_abi * q_ajb) =
        ⟨(a0 : ZMod r) ^ 2, (a0 : ZMod r) * b0, (a0 : ZMod r) * b0, (b0 : ZMod r) ^ 2⟩ := by
      have h1 : q_abi * q_ajb = ⟨(a0 : ℤ) ^ 2, (a0 : ℤ) * b0, (a0 : ℤ) * b0, (b0 : ℤ) ^ 2⟩ := by
        apply Quaternion.ext
        · rw [Quaternion.re_mul]; dsimp [q_abi, q_ajb]; ring
        · rw [Quaternion.imI_mul]; dsimp [q_abi, q_ajb]; ring
        · rw [Quaternion.imJ_mul]; dsimp [q_abi, q_ajb]; ring
        · rw [Quaternion.imK_mul]; dsimp [q_abi, q_ajb]; ring
      rw [h1, qCast_mk]; apply Quaternion.ext <;> simp
    rw [RingHom.map_mul, hq_p_cast, q_mul_qS, h_op]
  have hmJ : (fromMat ir (((m12 * qi * m12⁻¹).1 :
      Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) : Matrix (Fin 2) (Fin 2) (ZMod r))).imJ ≠ 0 := by
    rw [hm12_q]
    let qm : Quaternion (ZMod r) := qCast (r := r) q_m12
    let ei : Quaternion (ZMod r) := ⟨0, 1, 0, 0⟩
    change (qm * ei * star qm).imJ ≠ 0
    rw [Quaternion.imJ_mul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star]
    dsimp only [qm]
    rw [hm12_cast]
    dsimp only [ei]
    have hnz : (4 : ZMod r) * (a0 : ZMod r) ^ 2 * (b0 : ZMod r) ^ 2 * pi ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero h4_ne_r (pow_ne_zero 2 ha0_ne_r))
        (pow_ne_zero 2 hb0_ne_r)) (pow_ne_zero 2 hpi_ne)
    convert hnz using 1
    ring
  have hmK : (fromMat ir (((m12 * qi * m12⁻¹).1 :
      Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) : Matrix (Fin 2) (Fin 2) (ZMod r))).imK ≠ 0 := by
    rw [hm12_q]
    let qm : Quaternion (ZMod r) := qCast (r := r) q_m12
    let ei : Quaternion (ZMod r) := ⟨0, 1, 0, 0⟩
    change (qm * ei * star qm).imK ≠ 0
    rw [Quaternion.imK_mul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star]
    dsimp only [qm]
    rw [hm12_cast]
    dsimp only [ei]
    have hnz : (-2 : ZMod r) * (a0 : ZMod r) * (b0 : ZMod r) * ((a0 : ZMod r) - b0) *
        ((a0 : ZMod r) + b0) * pi ^ 2 ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ha0_ne_r) hb0_ne_r)
        hab_diff_ne_r) hab_sum_ne_r) (pow_ne_zero 2 hpi_ne)
      exact neg_ne_zero.mpr (two_ne_zero_zmod hr5)
    convert hnz using 1
    ring
  have hrdvd : r ∣ Fintype.card H :=
    prime_dvd_card_H hr40 hir H qi qj qk h1 h2 h3 m12 hqi_eq hqj_eq hqk_eq
      h1c h2c h3c h1sq_n1.1 h1sq_n1.2 h2sq_n1.1 h2sq_n1.2 h3sq_n1.1 h3sq_n1.2 hmJ hmK
  obtain ⟨U, hU_ord⟩ := exists_prime_orderOf_dvd_card (r : ℕ) hrdvd
  have hU_ord1 : orderOf U.1 = r := by rw [Subgroup.orderOf_coe]; exact hU_ord
  have hU_tr : Matrix.trace (U.1 : Matrix (Fin 2) (Fin 2) (ZMod r)) = 2 :=
    trace_eq_two_of_orderOf_prime hr5 hir U.1 hU_ord1
  have hH_top : H = ⊤ := sl2_eq_top_of_order_r hr5 hir H U qi qj hU_ord hU_tr hqi_eq hqj_eq
  exact ⟨q_i_base, U.1, hqi_S0, hqi_cast, hU_ord1, hU_tr, hH_top⟩

private lemma quat_lift_main (r s p : ℕ) (hs_sf : Squarefree s) (hr_prime : r.Prime) [Fact r.Prime]
    (hr5 : 5 ≤ r) (ir : ZMod r) (hir : ir ^ 2 = -1) (x0 y0 z0 : ℤ)
    (hxyz0 : x0 ^ 2 + y0 ^ 2 + z0 ^ 2 = ((r * s : ℕ) : ℤ))
    (q_i_base : Quaternion ℤ) (hqi_S0 : q_i_base ∈ S0_monoid p)
    (hqi_cast : qCast (r := r) q_i_base = ⟨0, 1, 0, 0⟩)
    (U : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) (hU_ord : orderOf U = r)
    (hU_tr : Matrix.trace (U : Matrix (Fin 2) (Fin 2) (ZMod r)) = 2)
    (hH_top : H_subgroup p r ir hir = ⊤) :
    ∃ (e : ℕ) (x2 y2 w : ℤ),
      x2 ^ 2 + y2 ^ 2 + (r : ℤ) ^ 4 * w ^ 2 = (r : ℤ) * s * (p ^ e : ℤ) ^ 2 := by
    classical
    let v0 : Quaternion ℤ := ⟨0, x0, y0, z0⟩
    have hv0_ns : v0.normSq = (r : ℤ) * s := by
      rw [Quaternion.normSq_def']; dsimp [v0]
      push_cast at hxyz0
      linear_combination hxyz0
    let S0 : Submonoid (Quaternion ℤ) := S0_monoid p
    have hS0_norm : ∀ q ∈ S0, ∃ e : ℕ, q.normSq = (p ^ e : ℤ) := fun q hq => S0_monoid_norm q hq
    let H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) := H_subgroup p r ir hir
    have htoMat_inj : Function.Injective (toMat ir hir) := toMat_injective (by omega) ir hir
    have hq_mat_lift : ∀ A : Matrix.SpecialLinearGroup (Fin 2) (ZMod r),
        ∃ q ∈ S0, (A : Matrix (Fin 2) (Fin 2) (ZMod r)) = toMat ir hir (qCast q) := by
      intro A
      have hmem : A ∈ H_subgroup p r ir hir := by rw [hH_top]; trivial
      exact hmem
    have hq_inv_mat : ∀ (q : Quaternion ℤ) (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)),
        (A : Matrix (Fin 2) (Fin 2) (ZMod r)) = toMat ir hir (qCast q) →
        ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
          Matrix (Fin 2) (Fin 2) (ZMod r)) = toMat ir hir (star (qCast q)) := by
      intro q A hA
      have hdet : (qCast (r := r) q).normSq = 1 := by
        rw [← det_toMat ir hir, ← hA]; exact A.det_coe
      have hq_star : qCast (r := r) q * star (qCast (r := r) q) = 1 := by
        rw [Quaternion.self_mul_star, hdet]
        apply Quaternion.ext <;> simp
      have hM_star : toMat ir hir (qCast (r := r) q) * toMat ir hir (star (qCast (r := r) q)) = 1 := by
        rw [← RingHom.map_mul, hq_star, RingHom.map_one]
      have hAinv_mul : ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
            Matrix (Fin 2) (Fin 2) (ZMod r)) * (A : Matrix (Fin 2) (Fin 2) (ZMod r)) = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
      calc ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
            Matrix (Fin 2) (Fin 2) (ZMod r))
          = ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
              Matrix (Fin 2) (Fin 2) (ZMod r)) * 1 := (mul_one _).symm
        _ = ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)) :
              Matrix (Fin 2) (Fin 2) (ZMod r)) *
              ((A : Matrix (Fin 2) (Fin 2) (ZMod r)) * toMat ir hir (star (qCast (r := r) q))) := by
                rw [hA, hM_star]
        _ = toMat ir hir (star (qCast (r := r) q)) := by rw [← mul_assoc, hAinv_mul, one_mul]
    by_cases hcast0 : (x0 : ZMod r) = 0 ∧ (y0 : ZMod r) = 0 ∧ (z0 : ZMod r) = 0
    · obtain ⟨x', hx'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x0 r).mp hcast0.1
      obtain ⟨y', hy'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y0 r).mp hcast0.2.1
      obtain ⟨z', hz'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z0 r).mp hcast0.2.2
      have hs_dvd : r ∣ s := by
        have hz_dvd : (r : ℤ) ∣ (s : ℤ) := by
          refine ⟨x' ^ 2 + y' ^ 2 + z' ^ 2, ?_⟩
          have hr0 : (r : ℤ) ≠ 0 := by omega
          apply mul_left_cancel₀ hr0
          exact (calc (r : ℤ) * (r * (x' ^ 2 + y' ^ 2 + z' ^ 2))
              = (r * x') ^ 2 + (r * y') ^ 2 + (r * z') ^ 2 := by ring
            _ = x0 ^ 2 + y0 ^ 2 + z0 ^ 2 := by rw [← hx', ← hy', ← hz']
            _ = ((r * s : ℕ) : ℤ) := hxyz0
            _ = (r : ℤ) * s := by push_cast; rfl).symm
        exact Int.ofNat_dvd.mp hz_dvd
      obtain ⟨s', hs'⟩ := hs_dvd
      have hr_ndvd_s' : ¬ r ∣ s' := by
        intro h
        have hsq : r * r ∣ s := hs' ▸ mul_dvd_mul_left r h
        exact hr_prime.ne_one (isUnit_iff_eq_one.mp (hs_sf r hsq))
      have hc0 : (s' : ZMod r) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]; exact hr_ndvd_s'
      let v' : Quaternion ℤ := ⟨0, x', y', z'⟩
      have hv'_ns : v'.normSq = (s' : ℤ) := by
        rw [Quaternion.normSq_def']; dsimp [v']
        have hr0 : (r : ℤ) ≠ 0 := by omega
        have hmul : (r : ℤ) ^ 2 * (x' ^ 2 + y' ^ 2 + z' ^ 2) = (r : ℤ) ^ 2 * (s' : ℤ) := by
          calc (r : ℤ) ^ 2 * (x' ^ 2 + y' ^ 2 + z' ^ 2)
              = (r * x') ^ 2 + (r * y') ^ 2 + (r * z') ^ 2 := by ring
            _ = x0 ^ 2 + y0 ^ 2 + z0 ^ 2 := by rw [← hx', ← hy', ← hz']
            _ = (r : ℤ) * (r * s' : ℕ) := by rw [hxyz0, hs']; push_cast; rfl
            _ = (r : ℤ) ^ 2 * (s' : ℤ) := by push_cast; ring
        have := mul_left_cancel₀ (pow_ne_zero 2 hr0) hmul
        linear_combination this
      obtain ⟨xx, yy, hxyc⟩ := zmod_exists_sq_add_mul_sq (by omega : 3 ≤ r) one_ne_zero (s' : ZMod r)
      let M1 : Matrix (Fin 2) (Fin 2) (ZMod r) := toMat ir hir (qCast v')
      let qm2 : Quaternion (ZMod r) := ⟨0, xx, yy, 0⟩
      let M2 : Matrix (Fin 2) (Fin 2) (ZMod r) := toMat ir hir qm2
      have htr1 : Matrix.trace M1 = 0 := by
        dsimp [M1]; rw [trace_toMat, qCast_re]; simp [v']
      have htr2 : Matrix.trace M2 = 0 := by
        dsimp [M2]; rw [trace_toMat]; simp [qm2]
      have hdet1 : Matrix.det M1 = (s' : ZMod r) := by
        dsimp [M1]; rw [det_toMat, normSq_qCast, hv'_ns]; simp
      have hdet2 : Matrix.det M2 = (s' : ZMod r) := by
        dsimp [M2]; rw [det_toMat, Quaternion.normSq_def']; dsimp [qm2]; simp; linear_combination hxyc
      obtain ⟨A, hA_conj⟩ := sl2_conj_zero_trace_det hr5 M1 M2 htr1 htr2
        (hdet1.trans hdet2.symm) (by rw [hdet1]; exact hc0)
      obtain ⟨q1, hq1_S0, hq1_eq⟩ := hq_mat_lift A
      obtain ⟨e1, hq1_norm⟩ := hS0_norm q1 hq1_S0
      let u1 : Quaternion ℤ := q1 * v' * star q1
      have hu1_re : u1.re = 0 := q_conj_re_zero q1 v' rfl
      have hu1_ns : u1.normSq = (s' : ℤ) * (p ^ e1 : ℤ) ^ 2 := by
        dsimp [u1]
        rw [q_normSq_mul, q_normSq_mul, Quaternion.normSq_star, hv'_ns, hq1_norm]
        ring
      have hu1_cast : qCast (r := r) u1 = qm2 := by
        apply htoMat_inj
        dsimp [u1]
        rw [RingHom.map_mul, RingHom.map_mul, qCast_star, RingHom.map_mul, RingHom.map_mul,
          ← hq1_eq, ← hq_inv_mat q1 A hq1_eq]
        exact hA_conj
      have hu1_imK_dvd : (r : ℤ) ∣ u1.imK := by
        have h0 : (u1.imK : ZMod r) = 0 := by
          have := congrArg QuaternionAlgebra.imK hu1_cast
          simpa [qCast_imK, qm2] using this
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp h0
      obtain ⟨w, hw⟩ := hu1_imK_dvd
      refine ⟨e1, r * u1.imI, r * u1.imJ, w, ?_⟩
      have hsum_u1 : u1.imI ^ 2 + u1.imJ ^ 2 + u1.imK ^ 2 = (s' : ℤ) * (p ^ e1 : ℤ) ^ 2 := by
        have := hu1_ns
        rw [Quaternion.normSq_def', hu1_re] at this
        linear_combination this
      calc ((r : ℤ) * u1.imI) ^ 2 + ((r : ℤ) * u1.imJ) ^ 2 + (r : ℤ) ^ 4 * w ^ 2
          = (r : ℤ) ^ 2 * (u1.imI ^ 2 + u1.imJ ^ 2 + (r * w) ^ 2) := by ring
        _ = (r : ℤ) ^ 2 * (u1.imI ^ 2 + u1.imJ ^ 2 + u1.imK ^ 2) := by rw [← hw]
        _ = (r : ℤ) ^ 2 * ((s' : ℤ) * (p ^ e1 : ℤ) ^ 2) := by rw [hsum_u1]
        _ = (r : ℤ) * (r * s' : ℕ) * (p ^ e1 : ℤ) ^ 2 := by push_cast; ring
        _ = (r : ℤ) * s * (p ^ e1 : ℤ) ^ 2 := by rw [← hs']
    · have hqv0_ne : qCast (r := r) v0 ≠ 0 := by
        intro h0
        apply hcast0
        refine ⟨?_, ?_, ?_⟩
        · have hI := congrArg QuaternionAlgebra.imI h0; rw [qCast_imI] at hI; exact hI
        · have hJ := congrArg QuaternionAlgebra.imJ h0; rw [qCast_imJ] at hJ; exact hJ
        · have hK := congrArg QuaternionAlgebra.imK h0; rw [qCast_imK] at hK; exact hK
      let M1 : Matrix (Fin 2) (Fin 2) (ZMod r) := toMat ir hir (qCast v0)
      let qm2 : Quaternion (ZMod r) := ⟨0, 1, ir, 0⟩
      let M2 : Matrix (Fin 2) (Fin 2) (ZMod r) := toMat ir hir qm2
      have hM1_ne : M1 ≠ 0 := fun h => hqv0_ne (htoMat_inj (by simpa [M1] using h))
      have hM2_ne : M2 ≠ 0 := fun h => by
        have hq0 : qm2 = 0 := htoMat_inj (by simpa [M2] using h)
        have h1' : (1 : ZMod r) = 0 := congrArg QuaternionAlgebra.imI hq0
        exact one_ne_zero h1'
      have htr1 : Matrix.trace M1 = 0 := by dsimp [M1]; rw [trace_toMat, qCast_re]; simp [v0]
      have htr2 : Matrix.trace M2 = 0 := by dsimp [M2]; rw [trace_toMat]; simp [qm2]
      have hdet1 : Matrix.det M1 = 0 := by
        dsimp [M1]; rw [det_toMat, normSq_qCast, hv0_ns]; simp
      have hdet2 : Matrix.det M2 = 0 := by
        dsimp [M2]; rw [det_toMat, Quaternion.normSq_def']; dsimp [qm2]; simp; linear_combination hir
      obtain ⟨A, μ, hμ_ne, hA_conj⟩ := sl2_conj_nilpotent M1 M2 hM1_ne hM2_ne htr1 htr2 hdet1 hdet2
      obtain ⟨q1, hq1_S0, hq1_eq⟩ := hq_mat_lift A
      obtain ⟨e1, hq1_norm⟩ := hS0_norm q1 hq1_S0
      let v1 : Quaternion ℤ := q1 * v0 * star q1
      have hv1_re : v1.re = 0 := q_conj_re_zero q1 v0 rfl
      have hv1_ns : v1.normSq = (r * s : ℤ) * (p ^ e1 : ℤ) ^ 2 := by
        dsimp [v1]
        rw [q_normSq_mul, q_normSq_mul, Quaternion.normSq_star, hv0_ns, hq1_norm]
        ring
      have hv1_cast : qCast (r := r) v1 = ⟨0, μ, μ * ir, 0⟩ := by
        apply htoMat_inj
        have hL : toMat ir hir (qCast (r := r) v1) =
            A.1 * M1 * (A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (ZMod r)).1 := by
          dsimp [v1, M1]
          rw [RingHom.map_mul, RingHom.map_mul, qCast_star, RingHom.map_mul, RingHom.map_mul,
            ← hq1_eq, ← hq_inv_mat q1 A hq1_eq]
          rfl
        have htoMat_qS : ∀ c : ZMod r, toMat ir hir (qS c) =
            c • (1 : Matrix (Fin 2) (Fin 2) (ZMod r)) := by
          intro c
          ext i j
          fin_cases i <;> fin_cases j <;> simp [toMat, qS]
        have hR : μ • M2 = toMat ir hir ⟨0, μ, μ * ir, 0⟩ := by
          dsimp [M2]
          have hq : (⟨0, μ, μ * ir, 0⟩ : Quaternion (ZMod r)) = qS μ * qm2 := by
            rw [qS_comm μ qm2, q_mul_qS]
            apply Quaternion.ext <;> simp [qm2, mul_comm]
          rw [hq, RingHom.map_mul, htoMat_qS, smul_mul_assoc, one_mul]
        rw [hL, hA_conj, hR]
      have hv1_imI : (v1.imI : ZMod r) ≠ 0 := by
        have hI : (v1.imI : ZMod r) = μ := by
          have h := congrArg QuaternionAlgebra.imI hv1_cast; rw [qCast_imI] at h; exact h
        rw [hI]; exact hμ_ne
      have hv1_imJ : (v1.imJ : ZMod r) ≠ 0 := by
        have hJ : (v1.imJ : ZMod r) = μ * ir := by
          have h := congrArg QuaternionAlgebra.imJ hv1_cast; rw [qCast_imJ] at h; exact h
        have hir0 : ir ≠ 0 := by
          intro h0; rw [h0, zero_pow two_ne_zero] at hir
          exact zero_ne_one (neg_eq_zero.mp hir.symm).symm
        rw [hJ]; exact mul_ne_zero hμ_ne hir0
      have hv1_imK_dvd : (r : ℤ) ∣ v1.imK := by
        have h0 : (v1.imK : ZMod r) = 0 := by
          have h := congrArg QuaternionAlgebra.imK hv1_cast; rw [qCast_imK] at h; exact h
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp h0
      obtain ⟨k1, hk1⟩ := hv1_imK_dvd
      obtain ⟨qU, hqU_S0, hqU_eq⟩ := hq_mat_lift U
      have hqU_re : (qU.re : ZMod r) = 1 := by
        have htr : Matrix.trace (U : Matrix (Fin 2) (Fin 2) (ZMod r)) = 2 * (qU.re : ZMod r) := by
          rw [hqU_eq, trace_toMat]; rfl
        rw [hU_tr] at htr
        have : 2 * ((qU.re : ZMod r) - 1) = 0 := by linear_combination -htr
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (two_ne_zero_zmod hr5))
      have hqU_det : (qCast (r := r) qU).normSq = 1 := by
        rw [← det_toMat ir hir, ← hqU_eq]; exact U.det_coe
      have hqU_ns : ((qU.imI ^ 2 + qU.imJ ^ 2 + qU.imK ^ 2 : ℤ) : ZMod r) = 0 := by
        have h := hqU_det
        rw [Quaternion.normSq_def', qCast_re, qCast_imI, qCast_imJ, qCast_imK, hqU_re] at h
        push_cast; linear_combination h
      have hqU_ne1 : qCast (r := r) qU ≠ 1 := by
        intro h1'
        have hU_ne1 : U ≠ 1 := by
          intro h; rw [h, orderOf_one] at hU_ord; omega
        apply hU_ne1
        apply Matrix.SpecialLinearGroup.ext
        intro i j
        have : (U : Matrix (Fin 2) (Fin 2) (ZMod r)) = 1 := by
          rw [hqU_eq, h1', RingHom.map_one]
        exact congrFun (congrFun this i) j
      have hqU_im_n0 : ¬ ((qU.imI : ZMod r) = 0 ∧ (qU.imJ : ZMod r) = 0) := by
        rintro ⟨hi0, hj0⟩
        have hk2 : (qU.imK : ZMod r) ^ 2 = 0 := by
          have := hqU_ns
          push_cast at this
          rw [hi0, hj0] at this
          linear_combination this
        have hk0 : (qU.imK : ZMod r) = 0 := by
          rw [sq] at hk2
          exact mul_self_eq_zero.mp hk2
        apply hqU_ne1
        apply Quaternion.ext
        · rw [qCast_re, Quaternion.re_one]; exact hqU_re
        · rw [qCast_imI, Quaternion.imI_one]; exact hi0
        · rw [qCast_imJ, Quaternion.imJ_one]; exact hj0
        · rw [qCast_imK, Quaternion.imK_one]; exact hk0
      let q_i3 : Quaternion ℤ := q_i_base ^ 3
      have hqi_inv_cast : qCast (r := r) q_i3 = ⟨0, -1, 0, 0⟩ := by
        dsimp [q_i3]
        rw [RingHom.map_pow, hqi_cast]
        let ei : Quaternion (ZMod r) := ⟨0, 1, 0, 0⟩
        change ei ^ 3 = ⟨0, -1, 0, 0⟩
        have hei2 : ei * ei = -1 := by
          apply Quaternion.ext
          · rw [Quaternion.re_mul, Quaternion.re_neg, Quaternion.re_one]; dsimp [ei]; ring
          · rw [Quaternion.imI_mul, Quaternion.imI_neg, Quaternion.imI_one]; dsimp [ei]; ring
          · rw [Quaternion.imJ_mul, Quaternion.imJ_neg, Quaternion.imJ_one]; dsimp [ei]; ring
          · rw [Quaternion.imK_mul, Quaternion.imK_neg, Quaternion.imK_one]; dsimp [ei]; ring
        rw [pow_succ, pow_two, hei2, neg_one_mul]
        apply Quaternion.ext
        · rw [Quaternion.re_neg]; dsimp [ei]; ring
        · rw [Quaternion.imI_neg]
        · rw [Quaternion.imJ_neg]; dsimp [ei]; ring
        · rw [Quaternion.imK_neg]; dsimp [ei]; ring
      let qU' : Quaternion ℤ := q_i_base * qU * q_i3
      have hqU'_S0 : qU' ∈ S0 := S0.mul_mem (S0.mul_mem hqi_S0 hqU_S0) (S0.pow_mem hqi_S0 3)
      have hqU'_cast : qCast (r := r) qU' =
          ⟨1, (qU.imI : ZMod r), -(qU.imJ : ZMod r), -(qU.imK : ZMod r)⟩ := by
        dsimp [qU']
        rw [RingHom.map_mul, RingHom.map_mul, hqi_cast, hqi_inv_cast]
        have hqU_c : qCast (r := r) qU = ⟨1, (qU.imI : ZMod r), (qU.imJ : ZMod r), (qU.imK : ZMod r)⟩ := by
          apply Quaternion.ext
          · rw [qCast_re, hqU_re]
          · rw [qCast_imI]
          · rw [qCast_imJ]
          · rw [qCast_imK]
        rw [hqU_c]
        let ei : Quaternion (ZMod r) := ⟨0, 1, 0, 0⟩
        let quc : Quaternion (ZMod r) := ⟨1, (qU.imI : ZMod r), (qU.imJ : ZMod r), (qU.imK : ZMod r)⟩
        let eni : Quaternion (ZMod r) := ⟨0, -1, 0, 0⟩
        change ei * quc * eni = ⟨1, (qU.imI : ZMod r), -(qU.imJ : ZMod r), -(qU.imK : ZMod r)⟩
        apply Quaternion.ext
        · rw [Quaternion.re_mul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
            Quaternion.imK_mul]
          dsimp [ei, quc, eni]; ring
        · rw [Quaternion.imI_mul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
            Quaternion.imK_mul]
          dsimp [ei, quc, eni]; ring
        · rw [Quaternion.imJ_mul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
            Quaternion.imK_mul]
          dsimp [ei, quc, eni]; ring
        · rw [Quaternion.imK_mul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
            Quaternion.imK_mul]
          dsimp [ei, quc, eni]; ring
      have hqU'_re : (qU'.re : ZMod r) = 1 := by
        have h := congrArg QuaternionAlgebra.re hqU'_cast; rw [qCast_re] at h; exact h
      have hqU'_ns : ((qU'.imI ^ 2 + qU'.imJ ^ 2 + qU'.imK ^ 2 : ℤ) : ZMod r) = 0 := by
        have h1' : (qU'.imI : ZMod r) = (qU.imI : ZMod r) := by
          have h := congrArg QuaternionAlgebra.imI hqU'_cast; rw [qCast_imI] at h; exact h
        have h2' : (qU'.imJ : ZMod r) = -(qU.imJ : ZMod r) := by
          have h := congrArg QuaternionAlgebra.imJ hqU'_cast; rw [qCast_imJ] at h; exact h
        have h3' : (qU'.imK : ZMod r) = -(qU.imK : ZMod r) := by
          have h := congrArg QuaternionAlgebra.imK hqU'_cast; rw [qCast_imK] at h; exact h
        have hns0 := hqU_ns
        push_cast at hns0 ⊢; rw [h1', h2', h3']; linear_combination hns0
      have h_lift_step : ∀ (Q : Quaternion ℤ), Q ∈ S0 → (Q.re : ZMod r) = 1 →
          ((Q.imI ^ 2 + Q.imJ ^ 2 + Q.imK ^ 2 : ℤ) : ZMod r) = 0 →
          ((Q.imI * v1.imJ - Q.imJ * v1.imI : ℤ) : ZMod r) ≠ 0 →
          ∃ (e : ℕ) (x2 y2 w : ℤ),
            x2 ^ 2 + y2 ^ 2 + (r : ℤ) ^ 4 * w ^ 2 = (r : ℤ) * s * (p ^ e : ℤ) ^ 2 := by
        intro Q hQS0 hQre hQns hΔ
        obtain ⟨t, hv2_imK_eq⟩ := lift_step_imK_mod_r2 hr5 Q v1 k1 hk1 hQre hQns hΔ
        let qR : Quaternion ℤ := Q ^ r
        obtain ⟨e_tot, he_tot⟩ := hS0_norm (qR ^ t * q1)
          (S0.mul_mem (S0.pow_mem (S0.pow_mem hQS0 r) t) hq1_S0)
        obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (r ^ 2)).mp hv2_imK_eq
        exact ⟨e_tot, (qR ^ t * v1 * star (qR ^ t)).imI, (qR ^ t * v1 * star (qR ^ t)).imJ, w,
          lift_step_finish r s p e_tot qR q1 v0 t w rfl hv0_ns he_tot hw⟩
      by_cases hΔ1 : ((qU.imI * v1.imJ - qU.imJ * v1.imI : ℤ) : ZMod r) = 0
      · have hΔ2 : ((qU'.imI * v1.imJ - qU'.imJ * v1.imI : ℤ) : ZMod r) ≠ 0 := by
          have h1' : (qU'.imI : ZMod r) = (qU.imI : ZMod r) := by
            have h := congrArg QuaternionAlgebra.imI hqU'_cast; rw [qCast_imI] at h; exact h
          have h2' : (qU'.imJ : ZMod r) = -(qU.imJ : ZMod r) := by
            have h := congrArg QuaternionAlgebra.imJ hqU'_cast; rw [qCast_imJ] at h; exact h
          push_cast at hΔ1 ⊢
          rw [h1', h2']
          intro hsub0
          exact hqU_im_n0 (zmod_neg_sub_ne_zero hr5 hv1_imJ hv1_imI hΔ1 hsub0)
        exact h_lift_step qU' hqU'_S0 hqU'_re hqU'_ns hΔ2
      · exact h_lift_step qU hqU_S0 hqU_re hqU_ns hΔ1

lemma solve_case (s p : ℕ) (hs_sf : Squarefree s) (hp : p.Prime) (hs8 : s % 8 = 7) (hp8 : p % 8 = 1) :
    ∃ e : ℕ, ∃ S : Multiset ℕ, S.card ≤ 3 ∧ (∀ t ∈ S, Nat.Full 2 t) ∧ s * (p ^ e) ^ 2 = S.sum := by
  classical
  have hp_fact : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr_gt, hr_prime, hr_mod⟩ := Nat.forall_exists_prime_gt_and_modEq (2 * p)
    (by decide : 40 ≠ 0) (by decide : Nat.Coprime 13 40)
  have hr_fact : Fact r.Prime := ⟨hr_prime⟩
  have hr40 : r % 40 = 13 := by simpa [Nat.ModEq] using hr_mod
  have hr5 : 5 ≤ r := by omega
  have hr4 : r % 4 = 1 := by omega
  have hr_sq_n1 : IsSquare (-1 : ZMod r) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  obtain ⟨ir, hir'⟩ := hr_sq_n1
  have hir : ir ^ 2 = -1 := by linear_combination -hir'
  have hs_pos : 0 < s := by omega
  have hrs_pos : 0 < r * s := Nat.mul_pos (by omega) hs_pos
  have hrs8 : (r * s) % 8 = 3 := by
    have hr8 : r % 8 = 5 := by omega
    rw [Nat.mul_mod, hr8, hs8]
  have hrs_form : ∀ u v : ℕ, r * s ≠ 4 ^ u * (8 * v + 7) := by
    intro u v h
    rcases u with _ | u
    · rw [pow_zero, one_mul] at h; omega
    · have h2 : 2 ∣ r * s := ⟨2 * 4 ^ u * (8 * v + 7), by rw [h, pow_succ]; ring⟩
      omega
  obtain ⟨x0, y0, z0, hxyz0⟩ := Ankeny.sum_three_squares (r * s) hrs_pos hrs_form
  obtain ⟨q_i_base, U, hqi_S0, hqi_cast, hU_ord, hU_tr, hH_top⟩ :=
    quat_sl2_top p r hp hp8 hr_gt hr40 ir hir
  obtain ⟨e, x2, y2, w, hfin⟩ :=
    quat_lift_main r s p hs_sf hr_prime hr5 ir hir x0 y0 z0 hxyz0 q_i_base hqi_S0 hqi_cast
      U hU_ord hU_tr hH_top
  let X : ℕ := x2.natAbs
  let Y : ℕ := y2.natAbs
  let W : ℕ := w.natAbs
  have hfin_nat : X ^ 2 + Y ^ 2 + r ^ 4 * W ^ 2 = r * s * (p ^ e) ^ 2 := by
    apply Nat.cast_injective (R := ℤ)
    have hX : (X : ℤ) ^ 2 = x2 ^ 2 := natAbs_sq_cast x2
    have hY : (Y : ℤ) ^ 2 = y2 ^ 2 := natAbs_sq_cast y2
    have hW : (W : ℤ) ^ 2 = w ^ 2 := natAbs_sq_cast w
    push_cast
    rw [hX, hY, hW]
    exact hfin
  have hle : r ^ 3 * W ^ 2 ≤ s * (p ^ e) ^ 2 := by
    have hr0 : 0 < r := by omega
    have hmul_le : r * (r ^ 3 * W ^ 2) ≤ r * (s * (p ^ e) ^ 2) := by
      have : r * (r ^ 3 * W ^ 2) = r ^ 4 * W ^ 2 := by ring
      rw [this, ← mul_assoc]
      omega
    exact Nat.le_of_mul_le_mul_left hmul_le hr0
  let M : ℕ := s * (p ^ e) ^ 2 - r ^ 3 * W ^ 2
  have hM_mul : r * M = X ^ 2 + Y ^ 2 := by
    have : r * M + r ^ 4 * W ^ 2 = r * (s * (p ^ e) ^ 2) := by
      calc r * M + r ^ 4 * W ^ 2 = r * M + r * (r ^ 3 * W ^ 2) := by ring
        _ = r * (M + r ^ 3 * W ^ 2) := by ring
        _ = r * (s * (p ^ e) ^ 2) := by rw [Nat.sub_add_cancel hle]
    rw [← mul_assoc] at this
    omega
  obtain ⟨u, v, huv⟩ := divide_pair hr4 M X Y hM_mul
  refine ⟨e, u ^ 2 ::ₘ v ^ 2 ::ₘ r ^ 3 * W ^ 2 ::ₘ 0, by simp, ?_, ?_⟩
  · intro t ht
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · have h := OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1.full_cube_sq 1 u
      rwa [one_pow, one_mul] at h
    · have h := OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1.full_cube_sq 1 v
      rwa [one_pow, one_mul] at h
    · exact OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1.full_cube_sq r W
  · simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]
    rw [← add_assoc, ← huv]
    exact (Nat.sub_add_cancel hle).symm

end Endgame

end Erdos940H2

theorem OMA.solution : OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1.H2 :=
  fun s p hs hp hs8 hp8 _ => Erdos940H2.solve_case s p hs hp hs8 hp8
