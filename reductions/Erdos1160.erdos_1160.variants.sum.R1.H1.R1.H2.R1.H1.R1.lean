import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1
import Mathlib.GroupTheory.Solvable
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Reduction Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1
-- Reduces the large-deficit sum bound in R1 to four modular ingredients:
-- H1: dyadic cubic comparison on powers of two (already proved in R3 via W(0,a) + Higman)
-- H2: elementary pc-presentation bound for prime powers (already proved in R3.H1.R1.H2.R1.H1)
-- H3: solvable prescribed-Sylow bound (already proved by chief-series argument)
-- H4: non-solvable prescribed-Sylow bound (the sole CFSG-dependent piece)

open Filter Finset CategoryTheory Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1

/-- Cubic comparison on powers of two with quadratic slack. -/
def H1 : Prop := ∃ C : ℕ, ∀ a m : ℕ, 3 ≤ m → a ≤ m →
  2^(2*m^3) * g (2^a)^27 ≤ g (2^m)^27 * 2^(2*a^3 + C*(m+1)^2)

/-- Elementary pc-presentation bound for prime powers. -/
def H2 : Prop := ∀ p a : ℕ, p.Prime → g (p^a)^6 * p^a ≤ p^(a^3)

/-- Prescribed-Sylow bound for solvable groups. -/
def H3 : Prop := ∃ E : ℕ, ∀ n m : ℕ, 0 < n → n < 2^m →
  (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsSolvable G}).ncard ≤
    2^(E*(m+1)^2) * ∏ p ∈ n.primeFactors, g (p^n.factorization p)

/-- Prescribed-Sylow bound for non-solvable groups. -/
def H4 : Prop := ∃ E : ℕ, ∀ n m : ℕ, 0 < n → n < 2^m →
  (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G}).ncard ≤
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

lemma exponent_budget {a s C E : ℕ} (hs : 9 * (6 * C + 162 * E + 162 + 80) + 100 ≤ s) :
    162 * (a + s + 3) + 12 * a^3 + 6 * C * (a + s + 1)^2 + 162 * E * (a + s + 2)^2 + 11 * (s + 1)^3 ≤
      12 * (a + s)^3 := by
  have h1 : 1 ≤ a + s := by omega
  have h2 : (a + s + 1)^2 ≤ 9 * (a + s)^2 := by
    have : a + s + 1 ≤ 3 * (a + s) := by omega
    have hsq := Nat.pow_le_pow_left this 2
    linarith [show (3 * (a + s))^2 = 9 * (a + s)^2 by ring]
  have h3 : (a + s + 2)^2 ≤ 9 * (a + s)^2 := by
    have : a + s + 2 ≤ 3 * (a + s) := by omega
    have hsq := Nat.pow_le_pow_left this 2
    linarith [show (3 * (a + s))^2 = 9 * (a + s)^2 by ring]
  have h4 : a + s + 3 ≤ 9 * (a + s)^2 := by
    have hsq : a + s ≤ (a + s)^2 := by simpa only [pow_two] using Nat.le_mul_self (a + s)
    linarith
  have h5 : 33 * s^2 + 33 * s + 11 ≤ 80 * (a + s)^2 := by
    have hs1 : 1 ≤ s := by omega
    have hssq : s ≤ s^2 := by simpa only [pow_two] using Nat.le_mul_self s
    have hle : s^2 ≤ (a + s)^2 := Nat.pow_le_pow_left (Nat.le_add_left s a) 2
    linarith
  have h6 : 9 * (6 * C + 162 * E + 162 + 80) * (a + s)^2 ≤ s * (a + s)^2 :=
    Nat.mul_le_mul_right _ (by linarith)
  have hcub : 12 * (a + s)^3 = 12 * a^3 + 36 * a^2 * s + 36 * a * s^2 + 12 * s^3 := by ring
  have hsq : s * (a + s)^2 = a^2 * s + 2 * a * s^2 + s^3 := by ring
  have hsp : 11 * (s + 1)^3 = 11 * s^3 + 33 * s^2 + 33 * s + 11 := by ring
  have hC := Nat.mul_le_mul_left (6 * C) h2
  have hE := Nat.mul_le_mul_left (162 * E) h3
  have h162 := Nat.mul_le_mul_left 162 h4
  have hdist : 9 * (6 * C + 162 * E + 162 + 80) * (a + s)^2 =
      6 * C * (9 * (a + s)^2) + 162 * E * (9 * (a + s)^2) + 162 * (9 * (a + s)^2) + 720 * (a + s)^2 := by
    ring
  linarith [Nat.zero_le (a^2 * s), Nat.zero_le (a * s^2), Nat.zero_le ((a + s)^2)]

lemma sub_ge_of_lt_sub {a m r : ℕ} (hm : r + 4 ≤ m) (ha : a < m - r) : r ≤ m - 1 - a := by
  omega

lemma mul_rearrange (A B D1 D2 X2 : ℕ) :
    B * (A * (D1 * X2 * D2)) = (B * D1 * D2) * (A * X2) := by
  ring

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨C, hdyadic⟩ hpc ⟨E₁, hsolv⟩ ⟨E₂, hnonsolv⟩
  let E := max E₁ E₂ + 1
  have htotal : ∀ n m : ℕ, 0 < n → n < 2^m →
      g n ≤ 2^(E * (m + 1)^2) * ∏ p ∈ n.primeFactors, g (p ^ n.factorization p) := by
    intro n m hn hlt
    classical
    let A := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsSolvable G}
    let B := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G}
    have hcov : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = n} = A ∪ B := by
      ext x
      constructor
      · rintro ⟨G, hG, rfl⟩
        by_cases hs : Group.IsSolvable G
        · exact Or.inl ⟨G, ⟨hG, hs⟩, rfl⟩
        · exact Or.inr ⟨G, ⟨hG, hs⟩, rfl⟩
      · rintro (⟨G, ⟨hG, _⟩, rfl⟩ | ⟨G, ⟨hG, _⟩, rfl⟩) <;> exact ⟨G, hG, rfl⟩
    change (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}).ncard ≤ _
    rw [hcov]
    have hA := (hsolv n m hn hlt).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_left E₁ E₂))))
    have hB := (hnonsolv n m hn hlt).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_right E₁ E₂))))
    have hsq : 1 ≤ (m + 1)^2 := Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)
    calc (A ∪ B).ncard ≤ A.ncard + B.ncard := Set.ncard_union_le A B
      _ ≤ 2^(max E₁ E₂ * (m + 1)^2) * (∏ p ∈ n.primeFactors, g (p ^ n.factorization p)) +
          2^(max E₁ E₂ * (m + 1)^2) * (∏ p ∈ n.primeFactors, g (p ^ n.factorization p)) :=
            Nat.add_le_add hA hB
      _ = 2^(max E₁ E₂ * (m + 1)^2 + 1) * (∏ p ∈ n.primeFactors, g (p ^ n.factorization p)) := by
            rw [← two_mul, ← mul_assoc, ← pow_succ']
      _ ≤ 2^(E * (m + 1)^2) * (∏ p ∈ n.primeFactors, g (p ^ n.factorization p)) := by
            apply Nat.mul_le_mul_right
            apply Nat.pow_le_pow_right (by decide)
            dsimp only [E]
            nlinarith
  let r := 9 * (6 * C + 162 * E + 162 + 80) + 100
  refine ⟨r, by dsimp only [r]; omega, eventually_atTop.mpr ⟨r + 4, fun m hm => ?_⟩⟩
  set S := (Finset.Ico 1 (2^m)).filter (fun n => ¬ 2^(m - r) ∣ n)
  have hpointwise : ∀ n ∈ S, 2^(m + 2) * g n ≤ g (2^(m - 1)) := by
    intro n hn
    obtain ⟨hnIco, hndvd⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnpos, hnlt⟩ := Finset.mem_Ico.mp hnIco
    obtain ⟨a, q, hodd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
    have ha : a < m - r := by
      by_contra h
      push Not at h
      exact hndvd ((Nat.pow_dvd_pow 2 h).trans (dvd_mul_right _ _))
    let m' := m - 1
    let s := m' - a
    have hm_eq : m = a + s + 1 := by dsimp only [m', s]; omega
    have hm'_eq : m' = a + s := by dsimp only [m', s]; omega
    have hs_ge : r ≤ s := sub_ge_of_lt_sub hm ha
    have hqlt : q < 2^(s + 1) := by
      have : 2^a * q < 2^a * 2^(s + 1) := by
        rw [← pow_add, show a + (s + 1) = m by omega]
        exact hnlt
      exact Nat.lt_of_mul_lt_mul_left this
    have hdy := hdyadic a m' (by dsimp only [m']; omega) (by dsimp only [m']; omega)
    have hdy6 : 2^(12 * m'^3) * g (2^a)^162 ≤ g (2^m')^162 * 2^(12 * a^3 + 6 * C * (m' + 1)^2) := by
      have h6 := Nat.pow_le_pow_left hdy 6
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at h6
      have he1 : 2 * m'^3 * 6 = 12 * m'^3 := by ring
      have he2 : 27 * 6 = 162 := by decide
      have he3 : (2 * a^3 + C * (m' + 1)^2) * 6 = 12 * a^3 + 6 * C * (m' + 1)^2 := by ring
      rw [he1, he2, he3] at h6
      exact h6
    have hodd_b := odd_profile_bound hpc hodd hqlt
    have hmix := (htotal (2^a * q) m hnpos hnlt).trans
      (Nat.mul_le_mul_left _ (profile_mul_le a q hodd))
    have hmix162 : g (2^a * q)^162 ≤
        2^(162 * E * (m + 1)^2) * g (2^a)^162 * 2^(11 * (s + 1)^3) := by
      have h1 := Nat.pow_le_pow_left hmix 162
      rw [mul_pow, mul_pow, ← pow_mul, ← mul_assoc] at h1
      have he : E * (m + 1)^2 * 162 = 162 * E * (m + 1)^2 := by ring
      rw [he] at h1
      exact h1.trans (Nat.mul_le_mul_left _ hodd_b)
    have hbud : 162 * (m + 2) + 12 * a^3 + 6 * C * (m' + 1)^2 + 162 * E * (m + 1)^2 + 11 * (s + 1)^3 ≤
        12 * m'^3 := by
      rw [hm_eq, hm'_eq]
      exact exponent_budget hs_ge
    have hbound : 2^(12 * m'^3) * (2^(m + 2) * g (2^a * q))^162 ≤ 2^(12 * m'^3) * g (2^m')^162 := by
      set A := 2^(12 * m'^3)
      set B := 2^(162 * (m + 2))
      set D1 := 2^(162 * E * (m + 1)^2)
      set D2 := 2^(11 * (s + 1)^3)
      set D3 := 2^(12 * a^3 + 6 * C * (m' + 1)^2)
      set X1 := g (2^a * q)^162
      set X2 := g (2^a)^162
      set X3 := g (2^m')^162
      have hpow_split : (2^(m + 2) * g (2^a * q))^162 = B * X1 := by
        dsimp only [B, X1]
        rw [mul_pow, ← pow_mul, Nat.mul_comm (m + 2) 162]
      have hmul_pow : B * D1 * D2 * D3 =
          2^(162 * (m + 2) + 12 * a^3 + 6 * C * (m' + 1)^2 + 162 * E * (m + 1)^2 + 11 * (s + 1)^3) := by
        dsimp only [B, D1, D2, D3]
        rw [← pow_add, ← pow_add, ← pow_add]
        congr 1; ring
      calc A * (2^(m + 2) * g (2^a * q))^162
          = A * (B * X1) := by rw [hpow_split]
        _ = B * (A * X1) := by rw [← mul_assoc, mul_comm A B, mul_assoc]
        _ ≤ B * (A * (D1 * X2 * D2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmix162)
        _ = (B * D1 * D2) * (A * X2) := mul_rearrange A B D1 D2 X2
        _ ≤ (B * D1 * D2) * (X3 * D3) := Nat.mul_le_mul_left _ hdy6
        _ = (B * D1 * D2 * D3) * X3 := by
            rw [mul_comm X3 D3, ← mul_assoc]
        _ = 2^(162 * (m + 2) + 12 * a^3 + 6 * C * (m' + 1)^2 + 162 * E * (m + 1)^2 + 11 * (s + 1)^3) * X3 := by
            rw [hmul_pow]
        _ ≤ A * X3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hbud)
    exact (Nat.pow_le_pow_iff_left (by decide : 162 ≠ 0)).mp
      (Nat.le_of_mul_le_mul_left hbound (Nat.two_pow_pos _))
  have hcard : S.card ≤ 2^m := by
    calc S.card ≤ (Finset.Ico 1 (2^m)).card := Finset.card_filter_le _ _
      _ = 2^m - 1 := Nat.card_Ico 1 (2^m)
      _ ≤ 2^m := Nat.sub_le _ _
  have hmul : 2^m * (4 * ∑ n ∈ S, g n) ≤ 2^m * g (2^(m - 1)) := by
    calc 2^m * (4 * ∑ n ∈ S, g n)
        = 2^(m + 2) * ∑ n ∈ S, g n := by rw [pow_add]; ring
      _ = ∑ n ∈ S, 2^(m + 2) * g n := Finset.mul_sum ..
      _ ≤ ∑ _n ∈ S, g (2^(m - 1)) := Finset.sum_le_sum hpointwise
      _ = S.card * g (2^(m - 1)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2^m * g (2^(m - 1)) := Nat.mul_le_mul_right _ hcard
  exact Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos m)

end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1
