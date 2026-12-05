import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1
import Mathlib.GroupTheory.Solvable
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Reduce the large-deficit solvable bound `R2.H2.R1.H3.R1.H1.R1.H1` to:
* `H1`: relative cubic growth on powers of two with quadratic slack;
* `H2`: elementary pc-presentation bound for prime powers;
* `H3`: prescribed-Sylow bound for solvable groups below `2^m`.
-/

open Filter Finset CategoryTheory Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1

/-- Cubic comparison on powers of two with quadratic slack. -/
def H1 : Prop := ∃ C : ℕ, ∀ a m : ℕ, 3 ≤ m → a ≤ m →
  2^(2*m^3) * g (2^a)^27 ≤ g (2^m)^27 * 2^(2*a^3 + C*(m+1)^2)

/-- Elementary pc-presentation bound for prime powers. -/
def H2 : Prop := ∀ p a : ℕ, p.Prime → g (p^a)^6 * p^a ≤ p^(a^3)

/-- Prescribed-Sylow bound for solvable groups. -/
def H3 : Prop := ∃ E : ℕ, ∀ n m : ℕ, 0 < n → n < 2^m →
  (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬Group.IsSolvable G}).ncard ≤
    2^(E*(m+1)^2) * ∏ p ∈ n.primeFactors, g (p^n.factorization p)

lemma g_one_pos : 1 ≤ g 1 := by
  have hmem : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of (Equiv.Perm (Fin 1))) ∈
      Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = 1} :=
    ⟨FiniteGrp.of (Equiv.Perm (Fin 1)), by change Nat.card (Equiv.Perm (Fin 1)) = 1; simp, rfl⟩
  have hfin : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 1}).Finite := by
    classical
    let S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = 1}
    have hcard : ∀ x : S, Nat.card (Quotient.out x.1 : FiniteGrp.{0}) = 1 := by
      rintro ⟨_, G, hG, rfl⟩
      obtain ⟨i⟩ := Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) G
      let e : (Quotient.out (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G) : FiniteGrp.{0}) ≃* G :=
        Iso.groupIsoToMulEquiv ((inducedFunctor FiniteGrp.toGrp).mapIso i)
      exact (Nat.card_congr e.toEquiv).trans hG
    let e : ∀ x : S, (Quotient.out x.1 : FiniteGrp.{0}) ≃ Fin 1 := fun x =>
      (Finite.equivFin _).trans (finCongr (hcard x))
    let tab : S → Fin 1 → Fin 1 → Fin 1 := fun x a b => e x ((e x).symm a * (e x).symm b)
    have hinj : Function.Injective tab := by
      intro x y hxy
      let f : (Quotient.out x.1 : FiniteGrp.{0}) ≃* (Quotient.out y.1 : FiniteGrp.{0}) :=
        { toEquiv := (e x).trans (e y).symm
          map_mul' := fun a b => by
            have h := congrFun (congrFun hxy (e x a)) (e x b)
            simp only [tab, Equiv.symm_apply_apply] at h
            show (e y).symm (e x (a * b)) = (e y).symm (e x a) * (e y).symm (e x b)
            rw [h, Equiv.symm_apply_apply] }
      apply Subtype.ext
      calc x.1 = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out x.1) :=
            (Quotient.out_eq _).symm
        _ = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out y.1) :=
            Quotient.sound ⟨InducedCategory.isoMk (MulEquiv.toGrpIso
              (X := (Quotient.out x.1).toGrp) (Y := (Quotient.out y.1).toGrp) f)⟩
        _ = y.1 := Quotient.out_eq _
    have : Finite S := Finite.of_injective tab hinj
    exact Set.toFinite S
  exact Set.ncard_pos hfin |>.mpr ⟨_, hmem⟩

lemma profile_mul_le (a q : ℕ) (hq : Odd q) :
    (∏ p ∈ (2^a * q).primeFactors, g (p ^ (2^a * q).factorization p)) ≤
      g (2^a) * ∏ p ∈ q.primeFactors, g (p ^ q.factorization p) := by
  have hqpos : 0 < q := by obtain ⟨u, hu⟩ := hq; omega
  have hcop : (2^a).Coprime q := hq.coprime_two_left.pow_left a
  have htwo : (2^a) ≠ 0 := (Nat.two_pow_pos a).ne'
  rw [Nat.primeFactors_mul htwo hqpos.ne', Finset.prod_union hcop.disjoint_primeFactors]
  have side {u v : ℕ} (hv : v ≠ 0) (huv : u.Coprime v) :
      ∀ p ∈ u.primeFactors, (u * v).factorization p = u.factorization p := by
    intro p hp
    have hnd : ¬ p ∣ v := fun hd => Finset.disjoint_left.mp huv.disjoint_primeFactors hp
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hv⟩)
    rw [Nat.factorization_mul_of_coprime huv, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, Nat.add_zero]
  have hright : (∏ p ∈ q.primeFactors, g (p ^ (2^a * q).factorization p)) =
      ∏ p ∈ q.primeFactors, g (p ^ q.factorization p) :=
    Finset.prod_congr rfl fun p hp => by
      rw [Nat.mul_comm (2^a) q, side htwo hcop.symm p hp]
  rw [hright]
  apply Nat.mul_le_mul_right
  cases a with
  | zero =>
    simp only [pow_zero, Nat.primeFactors_one, Finset.prod_empty]
    exact g_one_pos
  | succ k =>
    have hpf : (2^(k+1)).primeFactors = {2} := Nat.primeFactors_prime_pow (by omega) (by decide)
    rw [hpf, Finset.prod_singleton]
    have h2 : (2^(k+1) * q).factorization 2 = k + 1 := by
      rw [side hqpos.ne' hcop 2 (by simp [hpf]), Nat.Prime.factorization_pow (by decide)]
      simp
    rw [h2]

lemma odd_prime_pow_bound (hpc : H2) {p e t : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hle : p^e ≤ 2^t) :
    g (p^e)^162 ≤ (p^e)^(11 * t^2) := by
  have hx : 11 * e ≤ 7 * t := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc (2:ℕ)^(11*e) = (2^11)^e := pow_mul ..
      _ ≤ (p^7)^e := Nat.pow_le_pow_left
          ((by decide : 2^11 ≤ 3^7).trans (Nat.pow_le_pow_left hp3 7)) _
      _ = (p^e)^7 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ (2^t)^7 := Nat.pow_le_pow_left hle _
      _ = 2^(7*t) := by rw [← pow_mul, Nat.mul_comm]
  have hs : 27 * e^2 ≤ 11 * t^2 := by
    nlinarith only [Nat.pow_le_pow_left hx 2, Nat.zero_le (t^2)]
  have hb : g (p^e)^6 ≤ p^(e^3) :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp.pos)).trans (hpc p e hp)
  calc g (p^e)^162 = (g (p^e)^6)^27 := by rw [← pow_mul]
    _ ≤ (p^(e^3))^27 := Nat.pow_le_pow_left hb 27
    _ = (p^e)^(27 * e^2) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ (p^e)^(11 * t^2) := Nat.pow_le_pow_right (Nat.pow_pos hp.pos) hs

lemma odd_profile_bound (hpc : H2) {q t : ℕ} (ho : Odd q) (hq : q < 2^t) :
    (∏ p ∈ q.primeFactors, g (p ^ q.factorization p))^162 ≤ 2^(11 * t^3) := by
  classical
  have hqpos : 0 < q := by obtain ⟨u, hu⟩ := ho; omega
  have hlocal : ∀ p ∈ q.primeFactors, g (p ^ q.factorization p)^162 ≤ (p ^ q.factorization p)^(11 * t^2) := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hp3 : 3 ≤ p := by
      have hn2 : p ≠ 2 := fun h => ho.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hp)
      have := hprime.two_le
      omega
    have hle : p ^ q.factorization p ≤ 2^t :=
      (Nat.le_of_dvd hqpos (Nat.ordProj_dvd q p)).trans hq.le
    exact odd_prime_pow_bound hpc hprime hp3 hle
  calc (∏ p ∈ q.primeFactors, g (p ^ q.factorization p))^162
      = ∏ p ∈ q.primeFactors, g (p ^ q.factorization p)^162 := (Finset.prod_pow ..).symm
    _ ≤ ∏ p ∈ q.primeFactors, (p ^ q.factorization p)^(11 * t^2) := Finset.prod_le_prod' hlocal
    _ = q^(11 * t^2) := by
        have he : (∏ p ∈ q.primeFactors, p ^ q.factorization p) = q :=
          Nat.prod_factorization_pow_eq_self hqpos.ne'
        rw [Finset.prod_pow, he]
    _ ≤ (2^t)^(11 * t^2) := Nat.pow_le_pow_left hq.le _
    _ = 2^(11 * t^3) := by rw [← pow_mul]; congr 1; ring

lemma large_deficit_exponent {a d C E : ℕ} (hm3 : 3 ≤ a + d)
    (hd : 286 + 24 * C + 648 * E ≤ d) :
    12 * a^3 + 6 * C * (a + d + 1)^2 + 11 * (d + 2)^3 + 162 * E * (a + d + 3)^2 ≤
      12 * (a + d)^3 := by
  have hm1_sq : (a + d + 1)^2 ≤ 4 * (a + d)^2 := by nlinarith only [hm3]
  have hm3_sq : (a + d + 3)^2 ≤ 4 * (a + d)^2 := by nlinarith only [hm3]
  have hd_sq : d^2 ≤ (a + d)^2 := by nlinarith only [Nat.zero_le a, Nat.zero_le d]
  have hd_lin : d ≤ (a + d)^2 := by nlinarith only [hm3, Nat.zero_le a]
  have hone : 1 ≤ (a + d)^2 := by nlinarith only [hm3]
  have hbig := Nat.mul_le_mul_right ((a + d)^2) hd
  have hC := Nat.mul_le_mul_left (6 * C) hm1_sq
  have hE := Nat.mul_le_mul_left (162 * E) hm3_sq
  nlinarith only [hbig, hC, hE, hd_sq, hd_lin, hone,
    Nat.zero_le (a^2 * d), Nat.zero_le (a * d^2)]

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1.H1 := by
  rintro ⟨C, hcubic⟩ hpc ⟨E, hsolv⟩
  let r := 287 + 24 * C + 648 * E
  refine ⟨r, by dsimp [r]; omega, eventually_atTop.mpr ⟨r + 5, ?_⟩⟩
  intro m hm n hn hndvd
  obtain ⟨hnpos, hnlt⟩ := Finset.mem_Ico.mp hn
  obtain ⟨a, q, hodd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have ha : a < m - r := by
    by_contra! hle
    exact hndvd ((Nat.pow_dvd_pow 2 hle).trans (dvd_mul_right _ _))
  let m' := m - 2
  let d := m' - a
  have hm'3 : 3 ≤ m' := by dsimp [m', r] at *; omega
  have had : a + d = m' := by dsimp [d, m']; omega
  have hm_eq : m = a + d + 2 := by dsimp [d, m']; omega
  have hd_ge : 286 + 24 * C + 648 * E ≤ d := by dsimp [d, m', r] at *; omega
  have hqlt : q < 2^(d + 2) := by
    have hpow : 2^m = 2^a * 2^(d + 2) := by rw [← pow_add, hm_eq, add_assoc]
    rw [hpow] at hnlt
    exact Nat.lt_of_mul_lt_mul_left hnlt
  let S := (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2^a * q ∧ ¬Group.IsSolvable G}).ncard
  let oddProd := ∏ p ∈ q.primeFactors, g (p ^ q.factorization p)
  have hS : S ≤ 2^(E * (m + 1)^2) * (g (2^a) * oddProd) :=
    (hsolv (2^a * q) m hnpos hnlt).trans
      (Nat.mul_le_mul_left _ (profile_mul_le a q hodd))
  have hodd162 : oddProd^162 ≤ 2^(11 * (d + 2)^3) := odd_profile_bound hpc hodd hqlt
  have hcub6 := Nat.pow_le_pow_left (hcubic a m' hm'3 (by omega)) 6
  have hcub162 : 2^(12 * m'^3) * g (2^a)^162 ≤ g (2^m')^162 * 2^(12 * a^3 + 6 * C * (m' + 1)^2) := by
    convert hcub6 using 1 <;> rw [mul_pow, ← pow_mul, ← pow_mul] <;> ring_nf
  have hexp : 12 * a^3 + 6 * C * (m' + 1)^2 + 11 * (d + 2)^3 + 162 * E * (m + 1)^2 ≤
      12 * m'^3 := by
    rw [← had, show m + 1 = a + d + 3 by omega]
    exact large_deficit_exponent (by omega) hd_ge
  have hpow162 : 2^(12 * m'^3) * S^162 ≤ 2^(12 * m'^3) * g (2^m')^162 := calc
    2^(12 * m'^3) * S^162
      ≤ 2^(12 * m'^3) * (2^(E * (m + 1)^2) * (g (2^a) * oddProd))^162 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS 162)
    _ = (2^(12 * m'^3) * g (2^a)^162) * oddProd^162 * 2^(162 * E * (m + 1)^2) := by
        simp only [mul_pow, ← pow_mul]; ring
    _ ≤ (g (2^m')^162 * 2^(12 * a^3 + 6 * C * (m' + 1)^2)) * 2^(11 * (d + 2)^3) *
          2^(162 * E * (m + 1)^2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hcub162 hodd162)
    _ = g (2^m')^162 * 2^(12 * a^3 + 6 * C * (m' + 1)^2 + 11 * (d + 2)^3 + 162 * E * (m + 1)^2) := by
        rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]; congr 2; ring
    _ ≤ g (2^m')^162 * 2^(12 * m'^3) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hexp)
    _ = 2^(12 * m'^3) * g (2^m')^162 := Nat.mul_comm _ _
  have hSle : S ≤ g (2^m') :=
    (Nat.pow_le_pow_iff_left (by decide : 162 ≠ 0)).mp
      (Nat.le_of_mul_le_mul_left hpow162 (Nat.two_pow_pos _))
  exact hSle.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos (m - 3)))

end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1
