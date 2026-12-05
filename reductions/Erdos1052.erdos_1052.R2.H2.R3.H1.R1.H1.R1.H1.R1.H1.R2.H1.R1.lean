import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1_H1_R2
import Mathlib

-- Credit: @Stefan2git
-- uses note #372777
/-! Large primes on exact unary paths contribute uniformly little to the abundance product:
every binary run of ones in q-1 has even length. Boundedly many remaining primes
cannot bridge a fixed rational product gap. Thus it suffices to treat two kinds
of packing: a prescribed number of bounded path primes in the support, or many
primes which admit no such path. The hypotheses allow independent cutoffs.
The path residue observation comes from @KirAnRumyantsev1, note #372777.
The bounded-product gap below is credited separately. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1
open scoped BigOperators Classical
open Finset Relation
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1 (sigma_power_two_times)

private lemma even_pow (k : ℕ) : 2^(2*k)%3=1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega, pow_add, Nat.mul_mod, ih]
    decide

private lemma odd_pow (k : ℕ) : 2^(2*k+1)%3=2 := by
  rw [pow_succ, Nat.mul_mod, even_pow]

private lemma no_three {x : ℕ} (hp : x.Prime) (hx : 3 < x) : x % 3 ≠ 0 := by
  intro h
  have hdiv := Nat.dvd_of_mod_eq_zero h
  have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hdiv
  omega

/-- Exponential majorant for the number of words at each binary width. -/
private theorem fib_majorant (d : ℕ) : (Nat.fib (d+1) : ℚ) ≤ (5/3 : ℚ)^d := by
  induction d using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num
  | more d h₀ h₁ =>
    have hf : Nat.fib (d+2+1) = Nat.fib (d+1) + Nat.fib (d+1+1) := Nat.fib_add_two
    rw [hf, Nat.cast_add, pow_succ, pow_succ]
    rw [pow_succ] at h₁
    have hn : 0 ≤ (5/3 : ℚ)^d := by positivity
    linarith

private theorem product_deficit (T : Finset ℕ) :
    (1 - ∑ q ∈ T, 1/(q:ℚ))*(∏ q ∈ T, (1 + 1/(q:ℚ))) ≤ 1 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [sum_insert ha, prod_insert ha]
    let r : ℚ := 1/(a:ℚ)
    let R : ℚ := ∑ q ∈ T, 1/(q:ℚ)
    let V : ℚ := ∏ q ∈ T, (1 + 1/(q:ℚ))
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hV : 0 ≤ V := by dsimp [V]; positivity
    change (1-(r+R))*((1+r)*V) ≤ 1
    change (1-R)*V ≤ 1 at ih
    have hstep : (1-(r+R))*(1+r) ≤ 1-R := by nlinarith [mul_nonneg hr hR, sq_nonneg r]
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hstep hV).trans ih

/- The next two private lemmas are from @joshuadc11 (upstream PR 42023),
as reproduced by @cbastean in Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R3. -/
private lemma one_add_pow_upper_q {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    (1 + x) ^ k ≤ 1 + ((2 : ℚ) ^ k - 1) * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hC : 0 ≤ (2 : ℚ) ^ k - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num) (n := k))
    rw [pow_succ, pow_succ (2 : ℚ)]
    refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
    nlinarith [mul_nonneg hC (mul_nonneg hx0 (sub_nonneg.mpr hx1))]

private lemma rational_gap_bound : ∀ (K : ℕ) (X : ℚ), 1 < X →
    ∃ δ : ℚ, 0 < δ ∧ ∀ P : Finset ℕ, (∀ p ∈ P, 1 ≤ p) → P.card ≤ K →
      (∏ p ∈ P, (1 + (1 : ℚ) / p)) < X → (∏ p ∈ P, (1 + (1 : ℚ) / p)) ≤ X - δ := by
  intro K
  induction K with
  | zero =>
    intro X hX
    refine ⟨X - 1, sub_pos.mpr hX, fun P _ hcard _ => ?_⟩
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard), Finset.prod_empty]
    linarith
  | succ K ih =>
    intro X hX
    have hboundM : ∀ M : ℕ, ∃ δ > 0, ∀ P : Finset ℕ, (∀ p ∈ P, 1 ≤ p) → P.card ≤ K + 1 →
        (∃ p ∈ P, p ≤ M) → (∏ p ∈ P, (1 + (1 : ℚ) / p)) < X →
        (∏ p ∈ P, (1 + (1 : ℚ) / p)) ≤ X - δ := by
      intro M
      induction M with
      | zero =>
        refine ⟨1, one_pos, fun P h1 _ ⟨p, hp, hp0⟩ _ => ?_⟩
        have := h1 p hp
        omega
      | succ M ihM =>
        obtain ⟨δ₁, hδ₁, hM1⟩ := ihM
        by_cases hXm : 1 < X / (1 + (1 : ℚ) / ((M : ℚ) + 1))
        · obtain ⟨δ₂, hδ₂, hK⟩ := ih (X / (1 + (1 : ℚ) / ((M : ℚ) + 1))) hXm
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun P h1 hcard ⟨p, hp, hple⟩ hlt => ?_⟩
          by_cases hleM : p ≤ M
          · exact (hM1 P h1 hcard ⟨p, hp, hleM⟩ hlt).trans (sub_le_sub_left (min_le_left _ _) X)
          · have hpeq : p = M + 1 := by omega
            subst hpeq
            have hcard' : (P.erase (M + 1)).card ≤ K := by
              have := Finset.card_erase_add_one hp
              omega
            have h1' : ∀ q ∈ P.erase (M + 1), 1 ≤ q := fun q hq => h1 q (Finset.mem_of_mem_erase hq)
            have hfac_pos : (0 : ℚ) < 1 + (1 : ℚ) / ((M : ℚ) + 1) := by positivity
            have hfac_ge1 : (1 : ℚ) ≤ 1 + (1 : ℚ) / ((M : ℚ) + 1) := by
              have : (0 : ℚ) ≤ 1 / ((M : ℚ) + 1) := by positivity
              linarith
            have hprod_eq : ∏ q ∈ P, (1 + (1 : ℚ) / q) =
                (1 + (1 : ℚ) / ((M : ℚ) + 1)) * ∏ q ∈ P.erase (M + 1), (1 + (1 : ℚ) / q) := by
              rw [← Finset.mul_prod_erase P (fun q => 1 + (1 : ℚ) / q) hp]
              push_cast
              rfl
            have hlt' : ∏ q ∈ P.erase (M + 1), (1 + (1 : ℚ) / q) <
                X / (1 + (1 : ℚ) / ((M : ℚ) + 1)) := by
              rw [lt_div_iff₀ hfac_pos, mul_comm, ← hprod_eq]
              exact hlt
            have hle' := hK (P.erase (M + 1)) h1' hcard' hlt'
            have hmul : ∏ q ∈ P, (1 + (1 : ℚ) / q) ≤
                (1 + (1 : ℚ) / ((M : ℚ) + 1)) *
                  (X / (1 + (1 : ℚ) / ((M : ℚ) + 1)) - δ₂) := by
              rw [hprod_eq]
              exact mul_le_mul_of_nonneg_left hle' hfac_pos.le
            have hsim : (1 + (1 : ℚ) / ((M : ℚ) + 1)) *
                (X / (1 + (1 : ℚ) / ((M : ℚ) + 1)) - δ₂) =
                X - (1 + (1 : ℚ) / ((M : ℚ) + 1)) * δ₂ := by
              have hne : (1 + (1 : ℚ) / ((M : ℚ) + 1)) ≠ 0 := by positivity
              field_simp [hne]
            rw [hsim] at hmul
            have hδ2' : min δ₁ δ₂ ≤ (1 + (1 : ℚ) / ((M : ℚ) + 1)) * δ₂ :=
              (min_le_right δ₁ δ₂).trans (le_mul_of_one_le_left hδ₂.le hfac_ge1)
            linarith
        · refine ⟨δ₁, hδ₁, fun P h1 hcard ⟨p, hp, hple⟩ hlt => ?_⟩
          by_cases hleM : p ≤ M
          · exact hM1 P h1 hcard ⟨p, hp, hleM⟩ hlt
          · exfalso
            have hpeq : p = M + 1 := by omega
            subst hpeq
            have hfac_pos : (0 : ℚ) < 1 + (1 : ℚ) / ((M : ℚ) + 1) := by positivity
            have hrest : (1 : ℚ) ≤ ∏ q ∈ P.erase (M + 1), (1 + (1 : ℚ) / q) :=
              Finset.one_le_prod fun q _ => by
                have : (0 : ℚ) ≤ 1 / q := by positivity
                linarith
            have hprod_ge : 1 + (1 : ℚ) / ((M : ℚ) + 1) ≤ ∏ q ∈ P, (1 + (1 : ℚ) / q) := by
              rw [← Finset.mul_prod_erase P (fun q => 1 + (1 : ℚ) / q) hp]
              push_cast
              exact le_mul_of_one_le_right hfac_pos.le hrest
            have hXle : X ≤ 1 + (1 : ℚ) / ((M : ℚ) + 1) := by
              rw [not_lt, div_le_one hfac_pos] at hXm
              exact hXm
            linarith
    let C : ℚ := (2 : ℚ) ^ (K + 1) - 1
    have hCpos : 0 < C := by
      have : (2 : ℚ) ≤ (2 : ℚ) ^ (K + 1) := by
        calc (2 : ℚ) = (2 : ℚ) ^ 1 := by ring
          _ ≤ (2 : ℚ) ^ (K + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      dsimp [C]; linarith
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * C / (X - 1))
    have hMpos : (0 : ℚ) < (M : ℚ) + 1 := by positivity
    have hx_le : (1 : ℚ) / ((M : ℚ) + 1) ≤ (X - 1) / (2 * C) := by
      have hX1 : 0 < X - 1 := sub_pos.mpr hX
      rw [div_le_div_iff₀ hMpos (by positivity)]
      have h1 : 2 * C / (X - 1) < (M : ℚ) + 1 := hM.trans (by linarith)
      rw [div_lt_iff₀ hX1] at h1
      linarith
    have hx1 : (1 : ℚ) / ((M : ℚ) + 1) ≤ 1 := by
      rw [div_le_one hMpos]
      linarith [show (0 : ℚ) ≤ M from by positivity]
    have htail : (1 + (1 : ℚ) / ((M : ℚ) + 1)) ^ (K + 1) ≤ (1 + X) / 2 := by
      calc (1 + (1 : ℚ) / ((M : ℚ) + 1)) ^ (K + 1)
          ≤ 1 + C * ((1 : ℚ) / ((M : ℚ) + 1)) :=
            one_add_pow_upper_q (by positivity) hx1 (K + 1)
        _ ≤ 1 + C * ((X - 1) / (2 * C)) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hx_le hCpos.le) 1
        _ = (1 + X) / 2 := by field_simp [hCpos.ne']; ring
    obtain ⟨δ₁, hδ₁, hMbound⟩ := hboundM M
    refine ⟨min δ₁ ((X - 1) / 2), lt_min hδ₁ (by linarith), fun P h1 hcard hlt => ?_⟩
    by_cases hsmall : ∃ p ∈ P, p ≤ M
    · exact (hMbound P h1 hcard hsmall hlt).trans (sub_le_sub_left (min_le_left _ _) X)
    · push Not at hsmall
      have hprod_le : ∏ p ∈ P, (1 + (1 : ℚ) / p) ≤
          (1 + (1 : ℚ) / ((M : ℚ) + 1)) ^ P.card := by
        rw [← Finset.prod_const]
        refine Finset.prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
        have hpM : (M : ℚ) + 1 ≤ p := by exact_mod_cast hsmall p hp
        exact add_le_add_right (one_div_le_one_div_of_le hMpos hpM) 1
      have hcard_le : (1 + (1 : ℚ) / ((M : ℚ) + 1)) ^ P.card ≤
          (1 + (1 : ℚ) / ((M : ℚ) + 1)) ^ (K + 1) :=
        pow_le_pow_right₀ (by
          have : (0 : ℚ) ≤ 1 / ((M : ℚ) + 1) := by positivity
          linarith) hcard
      have h1X : (1 + X) / 2 = X - (X - 1) / 2 := by ring
      calc ∏ p ∈ P, (1 + (1 : ℚ) / p)
          ≤ (1 + (1 : ℚ) / ((M : ℚ) + 1)) ^ (K + 1) := hprod_le.trans hcard_le
        _ ≤ X - (X - 1) / 2 := htail.trans_eq h1X
        _ ≤ X - min δ₁ ((X - 1) / 2) := sub_le_sub_left (min_le_right _ _) X


/-- A fixed cap on the complement of sufficiently large linear-chain vertices
implies a uniform exponent bound, even with arbitrarily many terminals. -/
theorem bounded_residual (L : ℚ) (hL : 1 < L) (K : ℕ) :
    ∃ D A : ℕ, ∀ (S T : Finset ℕ) (a : ℕ), T ⊆ S →
      (∀ q ∈ S, 1 ≤ q) → (S \ T).card ≤ K →
      (∀ q ∈ T, ∃ m : ℕ, m.Prime ∧ 3 < m ∧ ordCompl[2] (1+m)=1 ∧
        ReflTransGen (fun x y : ℕ => x.Prime ∧ 3 < x ∧ ordCompl[2] (1+x)=y) q m) → (∀ q ∈ T, 2^(D+1) ≤ q-1) →
      (∏ q ∈ S, (1 + 1/(q:ℚ))) = L*(2:ℚ)^a/((2:ℚ)^a+1) → a ≤ A  := by
  let pairs : ℕ → Finset ℕ × Finset ℕ := Nat.rec ({3}, {6}) fun _ z =>
    (z.2, z.2.image (fun n => 2*n) ∪ z.1.image (fun n => 4*n+3))
  let layer (d : ℕ) := (pairs d).1
  let Bits (d n : ℕ) := n ∈ layer d
  have startBits : Bits 0 3 := by simp [Bits,layer,pairs]
  have zw {d n : ℕ} (h : Bits d n) : Bits (d+1) (2*n) := by
    cases d with
    | zero =>
      have : n=3 := by simpa [Bits,layer,pairs] using h
      simp [Bits,layer,pairs,this]
    | succ d => exact mem_union_left _ (mem_image_of_mem _ h)
  have pw {d n : ℕ} (h : Bits d n) : Bits (d+2) (4*n+3) :=
    mem_union_right _ (mem_image_of_mem _ h)
  have width {d n : ℕ} (h : Bits d n) : 2^(d+1) ≤ n ∧ n < 2^(d+2) := by
    induction d using Nat.twoStepInduction generalizing n with
    | zero =>
      have : n=3 := by simpa [Bits,layer,pairs] using h
      omega
    | one =>
      have : n=6 := by simpa [Bits,layer,pairs] using h
      omega
    | more d h1 h2 =>
      change n ∈ ((layer (d+1)).image (fun n => 2*n)) ∪ ((layer d).image (fun n => 4*n+3)) at h
      rcases mem_union.mp h with he | he
      · obtain ⟨m,hm,rfl⟩ := mem_image.mp he
        have z := h2 hm
        simp only [Nat.pow_succ] at z ⊢
        omega
      · obtain ⟨m,hm,rfl⟩ := mem_image.mp he
        have z := h1 hm
        simp only [Nat.pow_succ] at z ⊢
        omega
  have layer_count (d : ℕ) : (layer d).card ≤ Nat.fib (d+1) := by
    induction d using Nat.twoStepInduction with
    | zero => norm_num [layer,pairs]
    | one => norm_num [layer,pairs]
    | more d h1 h2 =>
      calc (layer (d+2)).card ≤ _ := card_union_le _ _
           _ ≤ (layer (d+1)).card+(layer d).card := Nat.add_le_add card_image_le card_image_le
           _ ≤ _ := Nat.add_le_add h2 h1
           _ = Nat.fib (d+2+1) := (Nat.add_comm _ _).trans Nat.fib_add_two.symm

  have append_odd {d n : ℕ} (hn : Bits d n) (k : ℕ) :
      ∃ D, Bits D (2^(2*k+1)*(n+1)-2) := by
    induction k generalizing d n with
    | zero =>
      refine ⟨d+1, ?_⟩
      simpa [Nat.mul_add] using zw hn
    | succ k ih =>
      obtain ⟨D,hD⟩ := @ih (d+2) (4*n+3) (@pw d n hn)
      refine ⟨D, ?_⟩
      have hpow : 2^(2*(k+1)+1) = 2^(2*k+1)*4 := by
        rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add]
        rfl
      have hmul : 2^(2*k+1)*4*(n+1) = 2^(2*k+1)*(4*n+3+1) := by ring
      rw [hpow, hmul]
      exact hD

  have terminal_bits {m : ℕ} (hprime : m.Prime) (hm : 3 < m) (hend : ordCompl[2] (1+m)=1) :
      m%3=1 ∧ ∃ d, Bits d (m-1) := by
    let j := (1+m).factorization 2
    have hfac := Nat.ordProj_mul_ordCompl_eq_self (1+m) 2
    change 2^j * ordCompl[2] (1+m) = 1+m at hfac
    rw [hend,mul_one] at hfac
    rcases Nat.even_or_odd j with ⟨k,hk⟩ | ⟨k,hk⟩
    · have hpow : 2^j%3=1 := by rw [show j=2*k by omega]; exact even_pow k
      have := no_three hprime hm
      omega
    · have hmod : 2^j%3=2 := by rw [hk]; exact odd_pow k
      have hkpos : 0 < k := by
        by_contra! h
        have : j=1 := by omega
        rw [this] at hfac
        omega
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
      obtain ⟨D,hD⟩ := @append_odd 0 3 startBits l
      refine ⟨by omega, D, ?_⟩
      have heq : 2^j = 2^(2*l+1)*4 := by
        rw [hk,show 2*(l+1)+1=(2*l+1)+2 by omega,pow_add]
        rfl
      have : m-1=2^(2*l+1)*(3+1)-2 := by omega
      rw [this]
      exact hD

  have lift_edge {x y : ℕ} (hx : x.Prime) (hbig : 3 < x)
      (he : ordCompl[2] (1+x) = y) (hy3 : y%3=1) (hBits : ∃ d, Bits d (y-1)) :
      x%3=1 ∧ ∃ d, Bits d (x-1) := by
    obtain ⟨d,hb⟩ := hBits
    let j := (1+x).factorization 2
    have hfac := Nat.ordProj_mul_ordCompl_eq_self (1+x) 2
    change 2^j * ordCompl[2] (1+x) = 1+x at hfac
    rw [he] at hfac
    have hmod := congrArg (fun n : ℕ => n%3) hfac
    change (2^j*y)%3=(1+x)%3 at hmod
    rw [Nat.mul_mod, hy3] at hmod
    rcases Nat.even_or_odd j with ⟨k,hk⟩ | ⟨k,hk⟩
    · rw [show j=2*k by omega, even_pow] at hmod
      have := no_three hx hbig
      omega
    · rw [hk, odd_pow] at hmod
      obtain ⟨D,hD⟩ := @append_odd d (y-1) hb k
      rw [show y-1+1=y by omega, ← hk, hfac] at hD
      exact ⟨by omega, D, by simpa [show 1+x-2=x-1 by omega] using hD⟩

  have linear_path {q m : ℕ} (pm : m.Prime) (hm : 3 < m) (hend : ordCompl[2] (1+m)=1)
      (path : ReflTransGen (fun x y : ℕ => x.Prime ∧ 3 < x ∧ ordCompl[2] (1+x)=y) q m) :
      q%3=1 ∧ ∃ d, Bits d (q-1) := by
    have transfer {a b : ℕ} (p : ReflTransGen (fun x y : ℕ => x.Prime ∧ 3 < x ∧ ordCompl[2] (1+x)=y) a b) :
        (b%3=1 ∧ ∃ d, Bits d (b-1)) → a%3=1 ∧ ∃ d, Bits d (a-1) := by
      induction p with
      | refl => exact id
      | tail _ edge ih => intro hb; exact ih (lift_edge edge.1 edge.2.1 edge.2.2 hb.1 hb.2)
    exact transfer path (terminal_bits pm hm hend)

  have width_mass (T : Finset ℕ) (d : ℕ) (h : ∀ q ∈ T, Bits d (q-1)) :
      (∑ q ∈ T, 1/(q:ℚ)) ≤ (1/2 : ℚ)*(5/6 : ℚ)^d := by
    have hs : T ⊆ (layer d).image (fun n => n+1) := by
      intro q hq
      have w := h q hq
      have lower := (width w).1
      have : 0 < 2^(d+1) := by positivity
      exact mem_image.mpr ⟨q-1, w, by omega⟩
    have hc : T.card ≤ Nat.fib (d+1) := (card_le_card hs).trans (card_image_le.trans (layer_count d))
    calc
      (∑ q ∈ T, 1/(q:ℚ)) ≤ ∑ _q ∈ T, 1/(2:ℚ)^(d+1) := by
        apply Finset.sum_le_sum
        intro q hq
        have l := (width (h q hq)).1
        have hn : 2^(d+1) ≤ q := by omega
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)
      _ = (T.card : ℚ)/(2:ℚ)^(d+1) := by simp [div_eq_mul_inv]
      _ ≤ (5/3 : ℚ)^d/(2:ℚ)^(d+1) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact (show (T.card : ℚ) ≤ (Nat.fib (d+1) : ℚ) by exact_mod_cast hc).trans (fib_majorant d)
      _ = (1/2 : ℚ)*(5/6 : ℚ)^d := by
        calc
          _ = ((5/3 : ℚ)^d/2^d)/2 := by rw [pow_succ, div_div]
          _ = _ := by rw [← div_pow]; norm_num; ring

  have finite_width_tail (len start : ℕ) (T : Finset ℕ)
      (h : ∀ q ∈ T, ∃ k, Bits k (q-1) ∧ start ≤ k ∧ k < start+len) :
      (∑ q ∈ T, 1/(q:ℚ)) ≤ 3*(5/6 : ℚ)^start := by
    classical
    induction len generalizing start T with
    | zero =>
      have ht : T = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro q hq
        obtain ⟨k,_,_,_⟩ := h q hq
        omega
      rw [ht, sum_empty]
      positivity
    | succ len ih =>
      let P (q : ℕ) := Bits start (q-1)
      have hlow := width_mass (T.filter P) start (fun q hq => (mem_filter.mp hq).2)
      have hhigh := ih (start+1) (T.filter fun q => ¬ P q) (by
        intro q hq
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hq
        obtain ⟨k,hk,lo,hi⟩ := h q h₁
        have hne : k ≠ start := by rintro rfl; exact h₂ hk
        exact ⟨k,hk,by omega,by omega⟩)
      have hsplit := Finset.sum_filter_add_sum_filter_not T P (fun q => 1/(q:ℚ))
      rw [← hsplit, pow_succ] at *
      linarith

  /- Every finite set of eligible path vertices above this threshold has a
  uniformly small reciprocal sum, regardless of the number of paths. -/
  have vertex_tail (T : Finset ℕ) (D : ℕ) (words : ∀ q ∈ T, ∃ k, Bits k (q-1))
      (cut : ∀ q ∈ T, 2^(D+1) ≤ q-1) :
      (∑ q ∈ T, 1/(q:ℚ)) ≤ 3*(5/6 : ℚ)^D := by
    apply finite_width_tail (T.sup id + 1) D
    intro q hq
    obtain ⟨k,hk⟩ := words q hq
    obtain ⟨lo,hi⟩ := width hk
    have kD : D ≤ k := by
      by_contra! h
      have hn := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+2 ≤ D+1 by omega)
      have := cut q hq
      omega
    have hkq := Nat.lt_two_pow_self (n := k+1)
    have hmax : q ≤ T.sup id := Finset.le_sup (f := id) hq
    exact ⟨k,hk,kD,by omega⟩


  have residual_product (S T : Finset ℕ) (D : ℕ) (hTS : T ⊆ S)
      (words : ∀ q ∈ T, ∃ k, Bits k (q-1)) (cut : ∀ q ∈ T, 2^(D+1) ≤ q-1) :
      (1 - 3*(5/6 : ℚ)^D)*(∏ q ∈ S, (1 + 1/(q:ℚ))) ≤
        ∏ q ∈ S \ T, (1 + 1/(q:ℚ)) := by
    let f (q : ℕ) := 1 + 1/(q:ℚ)
    have htail := vertex_tail T D words cut
    have hdef := product_deficit T
    have hn : 0 ≤ ∏ q ∈ T, f q := by dsimp [f]; positivity
    have hr : 0 ≤ ∏ q ∈ S \ T, f q := by dsimp [f]; positivity
    have hfactor : (1-3*(5/6 : ℚ)^D)*(∏ q ∈ T, f q) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (sub_le_sub_left htail 1) hn).trans hdef
    change (1-3*(5/6 : ℚ)^D)*(∏ q ∈ S, f q) ≤ ∏ q ∈ S \ T, f q
    rw [← Finset.prod_sdiff (f := f) hTS]
    calc
      _ = ((1-3*(5/6 : ℚ)^D)*(∏ q ∈ T, f q))*(∏ q ∈ S \ T, f q) := by ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hfactor hr
  obtain ⟨δ,hδ,gap⟩ := rational_gap_bound K L hL
  have Lpos : 0 < L := by linarith
  obtain ⟨D,hD⟩ := exists_pow_lt_of_lt_one (show 0 < δ/(6*L) by positivity)
    (by norm_num : (5/6 : ℚ) < 1)
  rw [lt_div_iff₀ (by positivity)] at hD
  obtain ⟨A,hA⟩ := exists_nat_gt (2*L/δ)
  refine ⟨D,A,?_⟩
  intro S T a sub pos count words cut balance
  have encoded : ∀ q ∈ T, ∃ k, Bits k (q-1) := by
    intro q hq
    obtain ⟨m,pm,hm,last,path⟩ := words q hq
    exact (linear_path pm hm last path).2
  by_contra! large
  let f (q : ℕ) := 1 + 1/(q:ℚ)
  let V : ℚ := ∏ q ∈ S, f q
  let W : ℚ := ∏ q ∈ S \ T, f q
  let ε : ℚ := 3*(5/6 : ℚ)^D
  have ep : 0 ≤ ε := by dsimp [ε]; positivity
  have sm : ε*L < δ/2 := by dsimp [ε]; linarith
  have pp : 0 < (2:ℚ)^a+1 := by positivity
  have vform : V = L-L/((2:ℚ)^a+1) := by change (∏ q ∈ S, (1+1/(q:ℚ))) = _; rw [balance]; field_simp; ring
  have vlt : V < L := by rw [vform]; linarith [div_pos Lpos pp]
  have Tprod : 1 ≤ ∏ q ∈ T, f q := one_le_prod (fun q _ => by dsimp [f]; linarith [show (0:ℚ) ≤ 1/(q:ℚ) by positivity])
  have Wnonneg : 0 ≤ W := by dsimp [W,f]; positivity
  have spl : W*(∏ q ∈ T, f q) = V := Finset.prod_sdiff sub
  have Wlt : W < L := (calc W ≤ W*(∏ q ∈ T, f q) := le_mul_of_one_le_right Wnonneg Tprod
                            _ = V := spl).trans_lt vlt
  have upper : W ≤ L-δ := gap _ (fun q hq => pos q (mem_sdiff.mp hq).1) count Wlt
  have lower : (1-ε)*V ≤ W := residual_product S T D sub encoded cut
  have ha : (A:ℚ) ≤ (2:ℚ)^a := by
    exact_mod_cast (show A ≤ 2^a by have := Nat.lt_two_pow_self (n := a); omega)
  rw [div_lt_iff₀ hδ] at hA
  have tiny : L/((2:ℚ)^a+1) < δ/2 := by
    rw [div_lt_iff₀ pp]
    nlinarith [mul_le_mul_of_nonneg_right ha hδ.le]
  linarith [mul_le_mul_of_nonneg_left vlt.le ep]


private theorem rational_balance (a c U : ℕ) (S : Finset ℕ) (hU : 0 < U)
    (pos : ∀ p ∈ S, 1 ≤ p)
    (bal : (2^a+1)*U*(∏ p ∈ S, (1+p))=(2*(2^a*c))*(∏ p ∈ S, p)) :
    1 < (2*c:ℚ)/U ∧ (∏ p ∈ S, (1+1/(p:ℚ))) =
       ((2*c:ℚ)/U)*(2:ℚ)^a/((2:ℚ)^a+1) := by
  let V : ℚ := ∏ p ∈ S, (1+1/(p:ℚ))
  have nonzero : (∏ p ∈ S, (p:ℚ)) ≠ 0 := prod_ne_zero_iff.mpr (fun p hp => by
    have := pos p hp
    exact_mod_cast (by omega : p ≠ 0))
  have hvprod : V*(∏ p ∈ S, (p:ℚ)) = ∏ p ∈ S, (1+(p:ℚ)) := by
    dsimp only [V]
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have := pos p hp
    have nz : (p:ℚ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    field_simp
    ring
  have hid : ((2:ℚ)^a+1)*U*V=2*((2:ℚ)^a*c) := by
    apply mul_right_cancel₀ nonzero
    rw [mul_assoc, hvprod]
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_prod] using congrArg (fun n : ℕ => (n:ℚ)) bal
  have up : (0:ℚ) < U := by exact_mod_cast hU
  have pp : 0 < (2:ℚ)^a+1 := by positivity
  have heq : V = ((2*c:ℚ)/U)*(2:ℚ)^a/((2:ℚ)^a+1) := by
    field_simp [up.ne',pp.ne']
    linear_combination hid
  refine ⟨?_,heq⟩
  have one : 1 ≤ V := one_le_prod fun p _ => by linarith [show (0:ℚ) ≤ 1/(p:ℚ) by positivity]
  rw [heq, le_div_iff₀ pp] at one
  by_contra! h
  nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ (2:ℚ)^a by positivity)]

/-- Pack clear roots when a prescribed number of path primes come from a fixed interval. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ r : ℕ, ∀ N : ℕ, ∃ B₀ K : ℕ, ∀ B : ℕ, B₀ ≤ B → ∀ (a : ℕ) (S : Finset ℕ),
      (let b := 2^a*c
        let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
        5 ≤ a ∧ 1 ≤ a.factorization 2 ∧ 4 ≤ S.card ∧ S ⊆ Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) ∧
          u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p)) →
      (let C (q : ℕ) : Prop := ∃ m : ℕ, m.Prime ∧ 3 < m ∧ ordCompl[2] (1+m)=1 ∧
          ReflTransGen (fun x y : ℕ => x.Prime ∧ 3 < x ∧ ordCompl[2] (1+x)=y) q m
       r ≤ (S.filter fun q => q ≤ N ∧ C q).card) →
      let shift (x : ℕ) := ordCompl[2] (1+x)
      let Edge (S : Finset ℕ) (x y : ℕ) := x ∈ S ∧ y ∈ S ∧ y ∣ shift x
      let Path (S : Finset ℕ) := ReflTransGen (Edge S)
      let UnaryRoot (a c : ℕ) (S : Finset ℕ) (q : ℕ) : Prop :=
        let h := (1+q)/2
        q ∣ 2 ^ (2 ^ a.factorization 2) + 1 ∧
          1+q = 2*h ∧ Squarefree h ∧
          (∀ p ∈ h.primeFactors, max c 0 < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            ∀ r ∈ S, r ≠ q → ¬ p ∣ ordCompl[2] (1+r)) ∧ h.Prime
      let Clear (S : Finset ℕ) (c B q : ℕ) := ∀ x, Path S q x →
        B < x ∧ ∀ p ∈ (shift x).primeFactors, c < p
      let LinearEnd (S : Finset ℕ) (q : ℕ) := ∃ m ∈ S, shift m = 1 ∧
        ReflTransGen (fun x y => Edge S x y ∧ shift x = y) q m
      (S.filter fun q => UnaryRoot a c S q ∧ Clear S c B q ∧ LinearEnd S q).card ≤ K

/-- Pack clear roots when many support primes have no exact prime path to a Mersenne terminal. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ j B₀ K : ℕ, ∀ B : ℕ, B₀ ≤ B → ∀ (a : ℕ) (S : Finset ℕ),
      (let b := 2^a*c
        let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
        5 ≤ a ∧ 1 ≤ a.factorization 2 ∧ 4 ≤ S.card ∧ S ⊆ Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) ∧
          u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p)) →
      (let C (q : ℕ) : Prop := ∃ m : ℕ, m.Prime ∧ 3 < m ∧ ordCompl[2] (1+m)=1 ∧
          ReflTransGen (fun x y : ℕ => x.Prime ∧ 3 < x ∧ ordCompl[2] (1+x)=y) q m
       j ≤ (S.filter fun q => ¬ C q).card) →
      let shift (x : ℕ) := ordCompl[2] (1+x)
      let Edge (S : Finset ℕ) (x y : ℕ) := x ∈ S ∧ y ∈ S ∧ y ∣ shift x
      let Path (S : Finset ℕ) := ReflTransGen (Edge S)
      let UnaryRoot (a c : ℕ) (S : Finset ℕ) (q : ℕ) : Prop :=
        let h := (1+q)/2
        q ∣ 2 ^ (2 ^ a.factorization 2) + 1 ∧
          1+q = 2*h ∧ Squarefree h ∧
          (∀ p ∈ h.primeFactors, max c 0 < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            ∀ r ∈ S, r ≠ q → ¬ p ∣ ordCompl[2] (1+r)) ∧ h.Prime
      let Clear (S : Finset ℕ) (c B q : ℕ) := ∀ x, Path S q x →
        B < x ∧ ∀ p ∈ (shift x).primeFactors, c < p
      let LinearEnd (S : Finset ℕ) (q : ℕ) := ∃ m ∈ S, shift m = 1 ∧
        ReflTransGen (fun x y => Edge S x y ∧ shift x = y) q m
      (S.filter fun q => UnaryRoot a c S q ∧ Clear S c B q ∧ LinearEnd S q).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1_H1_R2.H1 := by
  classical
  intro small irregular c hc hsq
  let U := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let L : ℚ := 2*(c:ℚ)/U
  have up : 0 < U := by dsimp [U]; positivity
  let C (q : ℕ) : Prop := ∃ m : ℕ, m.Prime ∧ 3 < m ∧ ordCompl[2] (1+m)=1 ∧
          ReflTransGen (fun x y : ℕ => x.Prime ∧ 3 < x ∧ ordCompl[2] (1+x)=y) q m
  obtain ⟨r,hs⟩ := small c hc hsq
  obtain ⟨j,b₂,k₂,hj⟩ := irregular c hc hsq
  by_cases hL : 1 < L
  · obtain ⟨D,A,bounded⟩ := bounded_residual L hL (r+j)
    let N := 2^(D+1)
    obtain ⟨b₁,k₁,h₁⟩ := hs N
    let B := max b₁ b₂
    refine ⟨B,max (max k₁ k₂) ((2^A+1)*U+1),?_⟩
    intro a S hdata
    obtain ⟨ha,hv,hnS,hinc,hp,hbal⟩ := hdata
    have fact := sigma_power_two_times (by omega : 0<a) hc
    have hu : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) = (2^a+1)*U := fact
    have pos : ∀ p ∈ S, 1 ≤ p := fun p h => (hp p h).1.pos
    have rat := (rational_balance a c U S up pos (hu ▸ hbal)).2
    by_cases hsml : r ≤ (S.filter fun q => q ≤ N ∧ C q).card
    · exact (h₁ B (le_max_left ..) a S ⟨ha,hv,hnS,hinc,hp,hbal⟩ hsml).trans
        ((le_max_left ..).trans (le_max_left ..))
    by_cases hirr : j ≤ (S.filter fun q => ¬ C q).card
    · exact (hj B (le_max_right ..) a S ⟨ha,hv,hnS,hinc,hp,hbal⟩ hirr).trans
        ((le_max_right ..).trans (le_max_left ..))
    let T := S.filter fun q => N < q ∧ C q
    have ht : T ⊆ S := filter_subset _ _
    have sub : S \ T ⊆ (S.filter fun q => q ≤ N ∧ C q) ∪ (S.filter fun q => ¬ C q) := by
      intro q hq
      obtain ⟨qs,qt⟩ := mem_sdiff.mp hq
      by_cases h : C q
      · apply mem_union_left
        exact mem_filter.mpr ⟨qs, by by_contra! hh; exact qt (mem_filter.mpr ⟨qs,hh,h⟩), h⟩
      · exact mem_union_right _ (mem_filter.mpr ⟨qs,h⟩)
    have cnt : (S \ T).card ≤ r+j := (card_le_card sub).trans ((card_union_le ..).trans
      (Nat.add_le_add (by omega) (by omega)))
    have haA := bounded S T a ht pos cnt (fun q h => (mem_filter.mp h).2.2)
      (fun q h => by have := (mem_filter.mp h).2.1; change N ≤ q-1; omega) rat
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) haA
    have hS : S ⊆ range ((2^A+1)*U+1) := by
      intro p hp
      have hi := (mem_Icc.mp (hinc hp)).2
      rw [hu] at hi
      have hmult := Nat.mul_le_mul_right U (Nat.add_le_add_right hpow 1)
      exact mem_range.mpr (by omega)
    exact (card_filter_le ..).trans ((card_le_card hS).trans
      ((Nat.le_of_eq (card_range _)).trans (le_max_right ..)))
  · refine ⟨0,0,?_⟩
    intro a S hdata
    obtain ⟨ha,_,_,_,hp,hbal⟩ := hdata
    rw [sigma_power_two_times (by omega : 0<a) hc] at hbal
    exact (hL (rational_balance a c U S up (fun p h => (hp p h).1.pos) hbal).1).elim

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1