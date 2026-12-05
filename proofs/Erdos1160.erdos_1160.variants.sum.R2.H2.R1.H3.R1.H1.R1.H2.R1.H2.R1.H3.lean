import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Proof of `Erdos1160.erdos_1160.variants.sum.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H3`:
For every `p ∈ {3, 5, 7}` and every finite 2-group `G` of order `2^b`, the number of conjugacy
classes of nontrivial automorphisms of `G` of order dividing `p` is at most `2^(3 * b)`.

1. Every conjugacy class of order-`p` automorphisms meets a fixed Sylow `p`-subgroup `S` of
   `MulAut G`.
2. By Hall's Frattini-faithfulness argument (using orbit sizes of a cyclic `p`-group action on
   `frattini G`, whose cardinality `2^_` is not divisible by `p`), `S` injects into
   `MulAut (G ⧸ frattini G) ≃ GL_d(𝔽_2)` for some `d ≤ b`.
3. Lifting-the-Exponent on `2^k - 1` for `p ∈ {3, 5, 7}` bounds `padicValNat p |GL_d(𝔽_2)| ≤ d`,
   so `|S| ≤ p^d ≤ 7^b ≤ 8^b = 2^(3 * b)`.
-/

open scoped BigOperators Pointwise

namespace OMA.OddPrimeAutClasses

/-- An iterate-`p` map (`p` prime) on a finite set `X` with `¬ p ∣ Nat.card X` has a fixed point. -/
lemma exists_fixed_of_iterate_prime {X : Type*} [Finite X] {p : ℕ} (hp : p.Prime)
    (f : X → X) (hf : f^[p] = id) (hcard : ¬ p ∣ Nat.card X) :
    ∃ x : X, f x = x := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  letI : Fintype X := Fintype.ofFinite X
  have hp1 : 1 ≤ p := hp.one_le
  let invf : X → X := f^[p - 1]
  have hleft : Function.LeftInverse invf f := by
    intro x
    change f^[p - 1] (f x) = x
    rw [← Function.iterate_succ_apply f (p - 1) x, Nat.succ_eq_add_one, Nat.sub_add_cancel hp1, hf]
    rfl
  have hright : Function.RightInverse invf f := by
    intro x
    change f (f^[p - 1] x) = x
    rw [← Function.iterate_succ_apply' f (p - 1) x, Nat.succ_eq_add_one, Nat.sub_add_cancel hp1, hf]
    rfl
  let σ : Equiv.Perm X := ⟨f, invf, hleft, hright⟩
  have hσ_pow : ∀ k x, (σ ^ k) x = f^[k] x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ih]
      rfl
  have hσp : σ ^ p = 1 := by
    ext x
    rw [hσ_pow p x, hf]
    rfl
  let H : Subgroup (Equiv.Perm X) := Subgroup.zpowers σ
  have hH_dvd : Nat.card H ∣ p := by
    rw [Nat.card_zpowers]
    exact orderOf_dvd_of_pow_eq_one hσp
  by_contra hno
  push_neg at hno
  have horb : ∀ q : MulAction.orbitRel.Quotient H X,
      Nat.card {x : X // Quotient.mk (MulAction.orbitRel H X) x = q} = p := by
    intro q
    obtain ⟨x₀, rfl⟩ := Quotient.exists_rep q
    have hset : {x : X | Quotient.mk (MulAction.orbitRel H X) x =
        Quotient.mk (MulAction.orbitRel H X) x₀} = MulAction.orbit H x₀ := by
      ext x
      simp only [Set.mem_setOf_eq, Quotient.eq]
      exact ⟨fun ⟨h, hh⟩ => ⟨h, hh⟩, fun ⟨h, hh⟩ => ⟨h, hh⟩⟩
    have hcard_eq : Nat.card {x : X // Quotient.mk (MulAction.orbitRel H X) x =
        Quotient.mk (MulAction.orbitRel H X) x₀} = Nat.card (MulAction.orbit H x₀) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun x => Set.ext_iff.mp hset x)
    rw [hcard_eq]
    have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H x₀
    have hdvd_p : Fintype.card (MulAction.orbit H x₀) ∣ p := by
      have hd1 : Fintype.card (MulAction.orbit H x₀) ∣ Fintype.card H := ⟨_, hmul.symm⟩
      rw [← Nat.card_eq_fintype_card (α := H)] at hd1
      exact hd1.trans hH_dvd
    rw [Nat.card_eq_fintype_card]
    rcases (Nat.dvd_prime hp).mp hdvd_p with h1 | hp_eq
    · exfalso
      have hsub : Subsingleton (MulAction.orbit H x₀) :=
        Fintype.card_le_one_iff_subsingleton.mp h1.le
      have hmem1 : (⟨x₀, MulAction.mem_orbit_self x₀⟩ : MulAction.orbit H x₀) =
          ⟨f x₀, ⟨⟨σ, Subgroup.mem_zpowers σ⟩, rfl⟩⟩ := Subsingleton.elim _ _
      exact hno x₀ (congrArg Subtype.val hmem1).symm
    · exact hp_eq
  letI : Fintype (MulAction.orbitRel.Quotient H X) := Fintype.ofFinite _
  have htot : Nat.card X = p * Nat.card (MulAction.orbitRel.Quotient H X) := by
    have heq := (Equiv.sigmaFiberEquiv (Quotient.mk (MulAction.orbitRel H X))).symm
    rw [Nat.card_congr heq, Nat.card_sigma]
    simp only [horb, Finset.sum_const, smul_eq_mul, Finset.card_univ,
      Nat.card_eq_fintype_card, mul_comm]
  exact hcard ⟨_, htot⟩

/-- Hall's Frattini-faithfulness for an automorphism of odd prime order `p` on a finite 2-group. -/
lemma frattini_aut_trivial_of_odd_prime {G : Type*} [Group G] [Finite G] {b p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hG : Nat.card G = 2 ^ b) (α : MulAut G) (hαp : α ^ p = 1)
    (hquot : ∀ g : G, (QuotientGroup.mk (α g) : G ⧸ frattini G) = QuotientGroup.mk g) :
    α = 1 := by
  have hchar : ∀ y ∈ frattini G, α y ∈ frattini G := by
    intro y hy
    have hmap : (frattini G).map α.toMonoidHom = frattini G :=
      (Subgroup.map_equiv_eq_comap_symm α (frattini G)).trans
        ((frattini_characteristic (G := G)).fixed α.symm)
    rw [← hmap]
    exact ⟨y, hy, rfl⟩
  let H : Subgroup G :=
    { carrier := {x : G | α x = x}
      mul_mem' := fun {x y} hx hy => by simp only [Set.mem_setOf_eq] at hx hy ⊢; rw [map_mul, hx, hy]
      one_mem' := by simp only [Set.mem_setOf_eq, map_one]
      inv_mem' := fun {x} hx => by simp only [Set.mem_setOf_eq] at hx ⊢; rw [map_inv, hx] }
  have hsup : H ⊔ frattini G = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have hcos : g⁻¹ * α g ∈ frattini G := by
      have h := QuotientGroup.eq.mp (hquot g).symm
      simpa using h
    let f : frattini G → frattini G := fun y =>
      ⟨g⁻¹ * α (g * y.1), by
        rw [map_mul, ← mul_assoc]
        exact (frattini G).mul_mem hcos (hchar y.1 y.2)⟩
    have hiter : ∀ k (y : frattini G), g * (f^[k] y).1 = (α ^ k) (g * y.1) := by
      intro k
      induction k with
      | zero => intro y; simp
      | succ k ih =>
        intro y
        rw [Function.iterate_succ_apply', pow_succ', MulAut.mul_apply]
        have hf1 : g * (f (f^[k] y)).1 = α (g * (f^[k] y).1) := by simp [f]
        rw [hf1, ih y]
    have hfp : f^[p] = id := by
      ext y
      have h := hiter p y
      rw [hαp, MulAut.one_apply] at h
      exact mul_left_cancel h
    have hndvd : ¬ p ∣ Nat.card (frattini G) := by
      intro hdvd
      have hsub : Nat.card (frattini G) ∣ 2 ^ b := by
        rw [← hG]; exact Subgroup.card_subgroup_dvd_card (frattini G)
      exact hp2 ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow (hdvd.trans hsub))
        |>.resolve_left hp.ne_one)
    obtain ⟨y, hy⟩ := exists_fixed_of_iterate_prime hp f hfp hndvd
    have hfix : α (g * y.1) = g * y.1 := by
      have := congrArg Subtype.val hy
      dsimp only [f] at this
      exact inv_mul_eq_iff_eq_mul.mp this
    have hg : g = (g * y.1) * y.1⁻¹ := by group
    rw [hg]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hfix)
      (Subgroup.mem_sup_right ((frattini G).inv_mem y.2))
  have hHtop : H = ⊤ := frattini_nongenerating hsup
  ext g
  have : g ∈ H := hHtop ▸ Subgroup.mem_top g
  exact this

lemma padicValNat_prod_p {ι : Type*} (p : ℕ) [Fact p.Prime] (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [padicValNat.mul ha0 hs0, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma padicValNat_factorial_le_p (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    padicValNat p n.factorial ≤ n := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp1 : 1 < p := hp.out.one_lt
  have hlt : Nat.log p n < n + 1 := (Nat.log_le_self p n).trans_lt (Nat.lt_succ_self n)
  rw [padicValNat_factorial hlt]
  have hgeo : ∀ m : ℕ, (p - 1) * ∑ i ∈ Finset.Ico 1 (m + 1), n / p ^ i ≤ n - n / p ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), Nat.mul_add]
      have hdiv : p * (n / p ^ (m + 1)) ≤ n / p ^ m := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]
        exact Nat.mul_div_le _ p
      have hle1 : n / p ^ m ≤ n := Nat.div_le_self n _
      have hle2 : (p - 1) * (n / p ^ (m + 1)) + n / p ^ (m + 1) = p * (n / p ^ (m + 1)) := by
        have hsub : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_le
        calc (p - 1) * (n / p ^ (m + 1)) + n / p ^ (m + 1)
            = (p - 1 + 1) * (n / p ^ (m + 1)) := by ring
          _ = p * (n / p ^ (m + 1)) := by rw [hsub]
      omega
  have h1 : 1 ≤ p - 1 := by omega
  calc ∑ i ∈ Finset.Ico 1 (n + 1), n / p ^ i
      ≤ (p - 1) * ∑ i ∈ Finset.Ico 1 (n + 1), n / p ^ i := Nat.le_mul_of_pos_left _ h1
    _ ≤ n - n / p ^ n := hgeo n
    _ ≤ n := Nat.sub_le n _

lemma pow_mod_period (B p M : ℕ) (hp_pos : 0 < p) (hper : B ^ p % M = 1) (k : ℕ) :
    B ^ k % M = B ^ (k % p) % M := by
  have hstep : ∀ u : ℕ, B ^ (u + p) % M = B ^ u % M := by
    intro u
    rw [pow_add, Nat.mul_mod, hper, mul_one, Nat.mod_mod]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < p
    · rw [Nat.mod_eq_of_lt hk]
    · have hsub : k = (k - p) + p := by omega
      have hmod : (k - p) % p = k % p := (Nat.mod_eq_sub_mod (by omega : p ≤ k)).symm
      calc B ^ k % M = B ^ ((k - p) + p) % M := by rw [← hsub]
        _ = B ^ (k - p) % M := hstep (k - p)
        _ = B ^ ((k - p) % p) % M := ih (k - p) (by omega)
        _ = B ^ (k % p) % M := by rw [hmod]

/-- Exact 3-adic valuation of `4^j - 1` for `1 ≤ j`. -/
lemma padicValNat_four_sub_one : ∀ j : ℕ, 1 ≤ j →
    padicValNat 3 (4 ^ j - 1) = 1 + padicValNat 3 j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hpos : ∀ k : ℕ, 1 ≤ 4 ^ k := fun k => Nat.one_le_pow k 4 (by decide)
    have hper : ∀ k : ℕ, 4 ^ k % 9 = 4 ^ (k % 3) % 9 :=
      pow_mod_period 4 3 9 (by decide) (by decide)
    by_cases h3j : 3 ∣ j
    · obtain ⟨m, rfl⟩ := h3j
      have hm1 : 1 ≤ m := by omega
      have hfac : 4 ^ (3 * m) - 1 = (4 ^ m - 1) * (4 ^ (2 * m) + 4 ^ m + 1) := by
        have h1 : 4 ^ (3 * m) = (4 ^ m) ^ 3 := by rw [← pow_mul, Nat.mul_comm]
        have h2 : 4 ^ (2 * m) = (4 ^ m) ^ 2 := by rw [← pow_mul, Nat.mul_comm]
        rw [h1, h2]
        zify [hpos m, Nat.one_le_pow 3 (4 ^ m) (hpos m)]
        ring
      have hne1 : 4 ^ m - 1 ≠ 0 := by
        have : 4 ^ 1 ≤ 4 ^ m := Nat.pow_le_pow_right (by decide) hm1
        omega
      have hne2 : 4 ^ (2 * m) + 4 ^ m + 1 ≠ 0 := by positivity
      have hmod9 : (4 ^ (2 * m) + 4 ^ m + 1) % 9 = 3 := by
        have hm9 := hper m
        have h2 : 4 ^ (2 * m) = (4 ^ m) ^ 2 := by rw [mul_comm, pow_mul]
        have hr : m % 3 < 3 := Nat.mod_lt m (by decide)
        rw [h2, Nat.add_mod, Nat.add_mod ((4 ^ m) ^ 2), Nat.pow_mod, hm9]
        interval_cases (m % 3) <;> norm_num
      have hval2 : padicValNat 3 (4 ^ (2 * m) + 4 ^ m + 1) = 1 := by
        have hge : 1 ≤ padicValNat 3 (4 ^ (2 * m) + 4 ^ m + 1) :=
          one_le_padicValNat_of_dvd hne2 (by omega)
        have hnd9 : ¬ 3 ^ 2 ∣ 4 ^ (2 * m) + 4 ^ m + 1 := by omega
        have hlt : padicValNat 3 (4 ^ (2 * m) + 4 ^ m + 1) < 2 := by
          by_contra h; push Not at h
          exact hnd9 ((Nat.pow_dvd_pow 3 h).trans pow_padicValNat_dvd)
        omega
      rw [hfac, padicValNat.mul hne1 hne2, hval2, ih m (by omega) hm1,
        padicValNat.mul (by decide : (3 : ℕ) ≠ 0) (by omega : m ≠ 0),
        padicValNat.self (by decide : 1 < 3)]
      omega
    · have hvj : padicValNat 3 j = 0 := padicValNat.eq_zero_of_not_dvd h3j
      have hne : 4 ^ j - 1 ≠ 0 := by
        have : 4 ^ 1 ≤ 4 ^ j := Nat.pow_le_pow_right (by decide) hj; omega
      have hm9 := hper j
      have hr : j % 3 = 1 ∨ j % 3 = 2 := by omega
      have hge1 : 1 ≤ 4 ^ j := hpos j
      have hd3 : 3 ∣ 4 ^ j - 1 := by
        rcases hr with h | h <;> rw [h] at hm9 <;> norm_num at hm9 <;> omega
      have hnd9 : ¬ 3 ^ 2 ∣ 4 ^ j - 1 := by
        rcases hr with h | h <;> rw [h] at hm9 <;> norm_num at hm9 <;> omega
      have hge : 1 ≤ padicValNat 3 (4 ^ j - 1) := one_le_padicValNat_of_dvd hne hd3
      have hlt : padicValNat 3 (4 ^ j - 1) < 2 := by
        by_contra h; push Not at h
        exact hnd9 ((Nat.pow_dvd_pow 3 h).trans pow_padicValNat_dvd)
      omega

/-- Exact 5-adic valuation of `16^j - 1` for `1 ≤ j`. -/
lemma padicValNat_sixteen_sub_one : ∀ j : ℕ, 1 ≤ j →
    padicValNat 5 (16 ^ j - 1) = 1 + padicValNat 5 j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hpos : ∀ k : ℕ, 1 ≤ 16 ^ k := fun k => Nat.one_le_pow k 16 (by decide)
    have hper : ∀ k : ℕ, 16 ^ k % 25 = 16 ^ (k % 5) % 25 :=
      pow_mod_period 16 5 25 (by decide) (by decide)
    by_cases h5j : 5 ∣ j
    · obtain ⟨m, rfl⟩ := h5j
      have hm1 : 1 ≤ m := by omega
      let S := (16 ^ m) ^ 4 + (16 ^ m) ^ 3 + (16 ^ m) ^ 2 + 16 ^ m + 1
      have hfac : 16 ^ (5 * m) - 1 = (16 ^ m - 1) * S := by
        have h1 : 16 ^ (5 * m) = (16 ^ m) ^ 5 := by rw [← pow_mul, Nat.mul_comm]
        rw [h1]
        dsimp only [S]
        zify [hpos m, Nat.one_le_pow 5 (16 ^ m) (hpos m)]
        ring
      have hne1 : 16 ^ m - 1 ≠ 0 := by
        have : 16 ^ 1 ≤ 16 ^ m := Nat.pow_le_pow_right (by decide) hm1; omega
      have hne2 : S ≠ 0 := by dsimp only [S]; positivity
      have hmod25 : S % 25 = 5 := by
        dsimp only [S]
        have hm25 := hper m
        have h2 : (16 ^ m) ^ 2 % 25 = (16 ^ (m % 5) % 25) ^ 2 % 25 := by rw [Nat.pow_mod, hm25]
        have h3 : (16 ^ m) ^ 3 % 25 = (16 ^ (m % 5) % 25) ^ 3 % 25 := by rw [Nat.pow_mod, hm25]
        have h4 : (16 ^ m) ^ 4 % 25 = (16 ^ (m % 5) % 25) ^ 4 % 25 := by rw [Nat.pow_mod, hm25]
        have hr : m % 5 < 5 := Nat.mod_lt m (by decide)
        interval_cases (m % 5) <;> (norm_num at hm25 h2 h3 h4; omega)
      have hval2 : padicValNat 5 S = 1 := by
        have hge : 1 ≤ padicValNat 5 S := one_le_padicValNat_of_dvd hne2 (by omega)
        have hnd25 : ¬ 5 ^ 2 ∣ S := by omega
        have hlt : padicValNat 5 S < 2 := by
          by_contra h; push Not at h
          exact hnd25 ((Nat.pow_dvd_pow 5 h).trans pow_padicValNat_dvd)
        omega
      rw [hfac, padicValNat.mul hne1 hne2, hval2, ih m (by omega) hm1,
        padicValNat.mul (by decide : (5 : ℕ) ≠ 0) (by omega : m ≠ 0),
        padicValNat.self (by decide : 1 < 5)]
      omega
    · have hvj : padicValNat 5 j = 0 := padicValNat.eq_zero_of_not_dvd h5j
      have hne : 16 ^ j - 1 ≠ 0 := by
        have : 16 ^ 1 ≤ 16 ^ j := Nat.pow_le_pow_right (by decide) hj; omega
      have hm25 := hper j
      have hr0 : j % 5 ≠ 0 := fun h => h5j (Nat.dvd_of_mod_eq_zero h)
      have hr : j % 5 < 5 := Nat.mod_lt j (by decide)
      have hge1 : 1 ≤ 16 ^ j := hpos j
      have hd5 : 5 ∣ 16 ^ j - 1 := by
        interval_cases (j % 5)
        · exact absurd rfl hr0
        all_goals norm_num at hm25; omega
      have hnd25 : ¬ 5 ^ 2 ∣ 16 ^ j - 1 := by
        interval_cases (j % 5)
        · exact absurd rfl hr0
        all_goals norm_num at hm25; omega
      have hge : 1 ≤ padicValNat 5 (16 ^ j - 1) := one_le_padicValNat_of_dvd hne hd5
      have hlt : padicValNat 5 (16 ^ j - 1) < 2 := by
        by_contra h; push Not at h
        exact hnd25 ((Nat.pow_dvd_pow 5 h).trans pow_padicValNat_dvd)
      omega

/-- Exact 7-adic valuation of `8^j - 1` for `1 ≤ j`. -/
lemma padicValNat_eight_sub_one : ∀ j : ℕ, 1 ≤ j →
    padicValNat 7 (8 ^ j - 1) = 1 + padicValNat 7 j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
    have hpos : ∀ k : ℕ, 1 ≤ 8 ^ k := fun k => Nat.one_le_pow k 8 (by decide)
    have hper : ∀ k : ℕ, 8 ^ k % 49 = 8 ^ (k % 7) % 49 :=
      pow_mod_period 8 7 49 (by decide) (by decide)
    by_cases h7j : 7 ∣ j
    · obtain ⟨m, rfl⟩ := h7j
      have hm1 : 1 ≤ m := by omega
      let S := (8 ^ m) ^ 6 + (8 ^ m) ^ 5 + (8 ^ m) ^ 4 + (8 ^ m) ^ 3 +
        (8 ^ m) ^ 2 + 8 ^ m + 1
      have hfac : 8 ^ (7 * m) - 1 = (8 ^ m - 1) * S := by
        have h1 : 8 ^ (7 * m) = (8 ^ m) ^ 7 := by rw [← pow_mul, Nat.mul_comm]
        rw [h1]
        dsimp only [S]
        zify [hpos m, Nat.one_le_pow 7 (8 ^ m) (hpos m)]
        ring
      have hne1 : 8 ^ m - 1 ≠ 0 := by
        have : 8 ^ 1 ≤ 8 ^ m := Nat.pow_le_pow_right (by decide) hm1; omega
      have hne2 : S ≠ 0 := by dsimp only [S]; positivity
      have hmod49 : S % 49 = 7 := by
        dsimp only [S]
        have hm49 := hper m
        have h2 : (8 ^ m) ^ 2 % 49 = (8 ^ (m % 7) % 49) ^ 2 % 49 := by rw [Nat.pow_mod, hm49]
        have h3 : (8 ^ m) ^ 3 % 49 = (8 ^ (m % 7) % 49) ^ 3 % 49 := by rw [Nat.pow_mod, hm49]
        have h4 : (8 ^ m) ^ 4 % 49 = (8 ^ (m % 7) % 49) ^ 4 % 49 := by rw [Nat.pow_mod, hm49]
        have h5 : (8 ^ m) ^ 5 % 49 = (8 ^ (m % 7) % 49) ^ 5 % 49 := by rw [Nat.pow_mod, hm49]
        have h6 : (8 ^ m) ^ 6 % 49 = (8 ^ (m % 7) % 49) ^ 6 % 49 := by rw [Nat.pow_mod, hm49]
        have hr : m % 7 < 7 := Nat.mod_lt m (by decide)
        interval_cases (m % 7) <;> (norm_num at hm49 h2 h3 h4 h5 h6; omega)
      have hval2 : padicValNat 7 S = 1 := by
        have hge : 1 ≤ padicValNat 7 S := one_le_padicValNat_of_dvd hne2 (by omega)
        have hnd49 : ¬ 7 ^ 2 ∣ S := by omega
        have hlt : padicValNat 7 S < 2 := by
          by_contra h; push Not at h
          exact hnd49 ((Nat.pow_dvd_pow 7 h).trans pow_padicValNat_dvd)
        omega
      rw [hfac, padicValNat.mul hne1 hne2, hval2, ih m (by omega) hm1,
        padicValNat.mul (by decide : (7 : ℕ) ≠ 0) (by omega : m ≠ 0),
        padicValNat.self (by decide : 1 < 7)]
      omega
    · have hvj : padicValNat 7 j = 0 := padicValNat.eq_zero_of_not_dvd h7j
      have hne : 8 ^ j - 1 ≠ 0 := by
        have : 8 ^ 1 ≤ 8 ^ j := Nat.pow_le_pow_right (by decide) hj; omega
      have hm49 := hper j
      have hr0 : j % 7 ≠ 0 := fun h => h7j (Nat.dvd_of_mod_eq_zero h)
      have hr : j % 7 < 7 := Nat.mod_lt j (by decide)
      have hge1 : 1 ≤ 8 ^ j := hpos j
      have hd7 : 7 ∣ 8 ^ j - 1 := by
        interval_cases (j % 7)
        · exact absurd rfl hr0
        all_goals norm_num at hm49; omega
      have hnd49 : ¬ 7 ^ 2 ∣ 8 ^ j - 1 := by
        interval_cases (j % 7)
        · exact absurd rfl hr0
        all_goals norm_num at hm49; omega
      have hge : 1 ≤ padicValNat 7 (8 ^ j - 1) := one_le_padicValNat_of_dvd hne hd7
      have hlt : padicValNat 7 (8 ^ j - 1) < 2 := by
        by_contra h; push Not at h
        exact hnd49 ((Nat.pow_dvd_pow 7 h).trans pow_padicValNat_dvd)
      omega

/-- Unified valuation bound `padicValNat p |GL_d(𝔽_2)| ≤ d` for `p ∈ {3, 5, 7}`. -/
lemma padicValNat_gl_le_of_mem (p d : ℕ) (hp_mem : p = 3 ∨ p = 5 ∨ p = 7) :
    padicValNat p (∏ i : Fin d, (2 ^ d - 2 ^ (i : ℕ))) ≤ d := by
  have hp : p.Prime := by rcases hp_mem with rfl | rfl | rfl <;> decide
  have hp2 : p ≠ 2 := by rcases hp_mem with rfl | rfl | rfl <;> decide
  haveI : Fact p.Prime := ⟨hp⟩
  have hne : ∀ i : Fin d, 2 ^ d - 2 ^ (i : ℕ) ≠ 0 := by
    intro i
    have : 2 ^ (i : ℕ) < 2 ^ d := Nat.pow_lt_pow_right (by decide) i.2
    omega
  rw [padicValNat_prod_p p _ _ (fun i _ => hne i)]
  have hterm : ∀ i : Fin d,
      padicValNat p (2 ^ d - 2 ^ (i : ℕ)) = padicValNat p (2 ^ (d - (i : ℕ)) - 1) := by
    intro i
    have hfac : 2 ^ d - 2 ^ (i : ℕ) = 2 ^ (i : ℕ) * (2 ^ (d - (i : ℕ)) - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le i.2.le]
    have hpos : 2 ^ (d - (i : ℕ)) - 1 ≠ 0 := by
      have : 1 < 2 ^ (d - (i : ℕ)) := Nat.one_lt_pow (by omega) (by decide); omega
    rw [hfac, padicValNat.mul (Nat.two_pow_pos _).ne' hpos]
    have hnd : ¬ p ∣ 2 ^ (i : ℕ) := fun hd =>
      hp2 ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hd) |>.resolve_left hp.ne_one)
    rw [padicValNat.eq_zero_of_not_dvd hnd, zero_add]
  simp_rw [hterm]
  have hbij : ∑ i : Fin d, padicValNat p (2 ^ (d - (i : ℕ)) - 1) =
      ∑ k ∈ Finset.Icc 1 d, padicValNat p (2 ^ k - 1) := by
    refine Finset.sum_bij (fun i _ => d - (i : ℕ)) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i _ j _ hij; exact Fin.ext (by omega)
    · intro k hk
      obtain ⟨hk1, hkd⟩ := Finset.mem_Icc.mp hk
      exact ⟨⟨d - k, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro _ _; rfl
  rw [hbij]
  have hfold_ord : ∀ (r : ℕ), 0 < r →
      (∀ k, ¬ r ∣ k → padicValNat p (2 ^ k - 1) = 0) →
      (∀ j, 1 ≤ j → padicValNat p ((2 ^ r) ^ j - 1) = 1 + padicValNat p j) →
      ∑ k ∈ Finset.Icc 1 d, padicValNat p (2 ^ k - 1) ≤ d := by
    intro r hr hzero_ndvd hlte
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 d) (fun k => r ∣ k)]
    have hz : ∑ k ∈ (Finset.Icc 1 d).filter (fun k => ¬ r ∣ k), padicValNat p (2 ^ k - 1) = 0 :=
      Finset.sum_eq_zero fun k hk => hzero_ndvd k (Finset.mem_filter.mp hk).2
    rw [hz, add_zero]
    have hsub_sum : ∑ k ∈ (Finset.Icc 1 d).filter (fun k => r ∣ k), padicValNat p (2 ^ k - 1) =
        ∑ j ∈ Finset.Icc 1 (d / r), padicValNat p ((2 ^ r) ^ j - 1) := by
      refine Finset.sum_bij (fun k _ => k / r) ?_ ?_ ?_ ?_
      · intro k hk
        obtain ⟨hk1, hkd⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
        obtain ⟨j, rfl⟩ := (Finset.mem_filter.mp hk).2
        have hj0 : j ≠ 0 := by rintro rfl; simp at hk1
        rw [Nat.mul_div_cancel_left j hr]
        refine Finset.mem_Icc.mpr ⟨by omega, Nat.le_div_iff_mul_le hr |>.mpr (by rwa [mul_comm])⟩
      · intro k₁ hk₁ k₂ hk₂ hdiv
        obtain ⟨j₁, rfl⟩ := (Finset.mem_filter.mp hk₁).2
        obtain ⟨j₂, rfl⟩ := (Finset.mem_filter.mp hk₂).2
        rw [Nat.mul_div_cancel_left _ hr, Nat.mul_div_cancel_left _ hr] at hdiv
        rw [hdiv]
      · intro j hj
        obtain ⟨hj1, hjd⟩ := Finset.mem_Icc.mp hj
        have hrj_le : r * j ≤ d := by
          have := (Nat.le_div_iff_mul_le hr).mp hjd
          rwa [mul_comm] at this
        exact ⟨r * j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hrj_le⟩,
          ⟨j, rfl⟩⟩, Nat.mul_div_cancel_left j hr⟩
      · intro k hk
        obtain ⟨j, rfl⟩ := (Finset.mem_filter.mp hk).2
        rw [Nat.mul_div_cancel_left j hr, ← pow_mul]
    rw [hsub_sum]
    have hval : ∑ j ∈ Finset.Icc 1 (d / r), padicValNat p ((2 ^ r) ^ j - 1) =
        ∑ j ∈ Finset.Icc 1 (d / r), (1 + padicValNat p j) :=
      Finset.sum_congr rfl fun j hj => hlte j (Finset.mem_Icc.mp hj).1
    rw [hval, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
    have hfac_eq : (d / r).factorial = ∏ j ∈ Finset.Icc 1 (d / r), j := by
      induction (d / r) with
      | zero => simp
      | succ n ih =>
        rw [Nat.factorial_succ, ih, Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), mul_comm]
    have hsum_fac : ∑ j ∈ Finset.Icc 1 (d / r), padicValNat p j = padicValNat p (d / r).factorial := by
      rw [hfac_eq, padicValNat_prod_p p _ _ (fun j hj => by have := (Finset.mem_Icc.mp hj).1; omega)]
    rw [hsum_fac]
    have hle_fac := padicValNat_factorial_le_p p (d / r)
    have hr2 : 2 ≤ r := by
      by_contra hr1
      have hreq : r = 1 := by omega
      subst hreq
      rcases hp_mem with rfl | rfl | rfl <;>
        { have h0 := hlte 1 le_rfl; norm_num at h0 }
    have hmul_le : 2 * (d / r) ≤ d :=
      (Nat.mul_le_mul_right (d / r) hr2).trans (Nat.mul_div_le d r)
    omega
  rcases hp_mem with rfl | rfl | rfl
  · refine hfold_ord 2 (by decide) (fun k hk => ?_) padicValNat_four_sub_one
    apply padicValNat.eq_zero_of_not_dvd
    intro hdvd
    have hper2 := pow_mod_period 2 2 3 (by decide) (by decide) k
    have hkmod : k % 2 = 1 := by omega
    rw [hkmod] at hper2
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  · refine hfold_ord 4 (by decide) (fun k hk => ?_) padicValNat_sixteen_sub_one
    apply padicValNat.eq_zero_of_not_dvd
    intro hdvd
    have hper4 := pow_mod_period 2 4 5 (by decide) (by decide) k
    have hk0 : k % 4 ≠ 0 := fun h => hk (Nat.dvd_of_mod_eq_zero h)
    have hklt : k % 4 < 4 := Nat.mod_lt k (by decide)
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    interval_cases (k % 4)
    · exact absurd rfl hk0
    all_goals norm_num at hper4; omega
  · refine hfold_ord 3 (by decide) (fun k hk => ?_) padicValNat_eight_sub_one
    apply padicValNat.eq_zero_of_not_dvd
    intro hdvd
    have hper3 := pow_mod_period 2 3 7 (by decide) (by decide) k
    have hk0 : k % 3 ≠ 0 := fun h => hk (Nat.dvd_of_mod_eq_zero h)
    have hklt : k % 3 < 3 := Nat.mod_lt k (by decide)
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    interval_cases (k % 3)
    · exact absurd rfl hk0
    all_goals norm_num at hper3; omega

lemma coatom_normal_and_card_two {G : Type*} [Group G] [Finite G] {b : ℕ}
    (hG : Nat.card G = 2 ^ b) {M : Subgroup G} (hM : IsCoatom M) :
    M.Normal ∧ Nat.card (G ⧸ M) = 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hP : IsPGroup 2 G := IsPGroup.of_card hG
  have hnil : Group.IsNilpotent G := hP.isNilpotent
  have hnorm : M.Normal := by
    rw [← Subgroup.normalizer_eq_top_iff]
    exact hM.2 (Subgroup.normalizer (M : Set G))
      (Group.normalizerCondition_of_isNilpotent M (lt_top_iff_ne_top.mpr hM.1))
  refine ⟨hnorm, ?_⟩
  have hQp : IsPGroup 2 (G ⧸ M) := hP.to_quotient M
  have hQne1 : Nat.card (G ⧸ M) ≠ 1 := by
    intro h1
    exact hM.1 (by rw [← Subgroup.index_eq_one, Subgroup.index_eq_card]; exact h1)
  obtain ⟨k, hk⟩ := hQp.exists_card_eq
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => hQne1 (by simp [h0] at hk; exact hk)
  have hdvd2 : 2 ∣ Nat.card (G ⧸ M) := by rw [hk]; exact dvd_pow_self 2 (by omega)
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 2 hdvd2
  have hz1 : z ≠ 1 := by intro h; rw [h, orderOf_one] at hz; omega
  let K : Subgroup G := (Subgroup.zpowers z).comap (QuotientGroup.mk' M)
  have hMK : M < K := by
    refine lt_of_le_of_ne ?_ ?_
    · intro x hx
      change QuotientGroup.mk x ∈ Subgroup.zpowers z
      rw [(QuotientGroup.eq_one_iff x).mpr hx]; exact Subgroup.one_mem _
    · intro heq
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective z
      have hgK : g ∈ K := by
        show QuotientGroup.mk' M g ∈ Subgroup.zpowers z
        rw [show QuotientGroup.mk' M g = QuotientGroup.mk g from rfl, hg]
        exact Subgroup.mem_zpowers z
      rw [← heq] at hgK
      exact hz1 (hg ▸ (QuotientGroup.eq_one_iff g).mpr hgK)
  have hKtop : K = ⊤ := hM.2 K hMK
  have hztop : Subgroup.zpowers z = ⊤ := by
    rw [eq_top_iff]; intro q _; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hgK : g ∈ K := by rw [hKtop]; trivial
    exact hgK
  calc Nat.card (G ⧸ M) = Nat.card (⊤ : Subgroup (G ⧸ M)) := (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
    _ = Nat.card (Subgroup.zpowers z) := by rw [hztop]
    _ = orderOf z := Nat.card_zpowers z
    _ = 2 := hz

lemma card_mulAut_frattini_quot {G : Type*} [Group G] [Finite G] {b : ℕ}
    (hG : Nat.card G = 2 ^ b) :
    ∃ d ≤ b, Nat.card (MulAut (G ⧸ frattini G)) = ∏ i : Fin d, (2 ^ d - 2 ^ (i : ℕ)) := by
  classical
  let Q := G ⧸ frattini G
  have hQdvd : Nat.card Q ∣ 2 ^ b := by
    rw [← hG]
    exact ⟨Nat.card (frattini G), Subgroup.card_eq_card_quotient_mul_card_subgroup (frattini G)⟩
  obtain ⟨d, hdle, hQcard⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hQdvd
  refine ⟨d, hdle, ?_⟩
  have hsq : ∀ x : G, x * x ∈ frattini G := by
    intro x
    rw [frattini, Order.radical, Subgroup.mem_iInf]
    intro M; rw [Subgroup.mem_iInf]; intro hM
    obtain ⟨hnorm, hcardM⟩ := coatom_normal_and_card_two hG hM
    haveI : M.Normal := hnorm
    letI : Fintype (G ⧸ M) := Fintype.ofFinite _
    have hpow : (QuotientGroup.mk x : G ⧸ M) ^ 2 = 1 := by
      rw [← hcardM, Nat.card_eq_fintype_card]; exact pow_card_eq_one
    exact (QuotientGroup.eq_one_iff _).mp (by simpa [sq] using hpow)
  have hcomm : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ frattini G := by
    intro x y
    rw [frattini, Order.radical, Subgroup.mem_iInf]
    intro M; rw [Subgroup.mem_iInf]; intro hM
    obtain ⟨hnorm, hcardM⟩ := coatom_normal_and_card_two hG hM
    haveI : M.Normal := hnorm
    letI : Fintype (G ⧸ M) := Fintype.ofFinite _
    have hsqM : ∀ z : G ⧸ M, z * z = 1 := fun z => by
      have hpow : z ^ 2 = 1 := by
        rw [← hcardM, Nat.card_eq_fintype_card]; exact pow_card_eq_one
      simpa [sq] using hpow
    have hinvM : ∀ z : G ⧸ M, z⁻¹ = z := fun z => inv_eq_of_mul_eq_one_right (hsqM z)
    have hcommM : ∀ a b : G ⧸ M, a * b = b * a := fun a b => by
      rw [← hinvM (a * b), mul_inv_rev, hinvM, hinvM]
    have hq : (QuotientGroup.mk (x * y * x⁻¹ * y⁻¹) : G ⧸ M) = 1 := by
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      rw [hcommM (QuotientGroup.mk x) (QuotientGroup.mk y)]; group
    exact (QuotientGroup.eq_one_iff _).mp hq
  have hQsq : ∀ q : Q, q * q = 1 := by
    intro q; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact (QuotientGroup.eq_one_iff _).mpr (hsq x)
  have hQcomm : ∀ q₁ q₂ : Q, q₁ * q₂ = q₂ * q₁ := by
    intro q₁ q₂
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q₂
    have h1 : (QuotientGroup.mk (x * y * x⁻¹ * y⁻¹) : Q) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hcomm x y)
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
    exact mul_inv_eq_one.mp (by simpa [mul_assoc] using h1)
  letI : CommGroup Q := { QuotientGroup.Quotient.group (frattini G) with mul_comm := hQcomm }
  letI : Module (ZMod 2) (Additive Q) :=
    { smul := fun c v => if c = 0 then 0 else v
      one_smul := fun v => by show (if (1 : ZMod 2) = 0 then 0 else v) = v; simp
      mul_smul := fun a b v => by
        show (if a * b = 0 then 0 else v) = (if a = 0 then 0 else (if b = 0 then 0 else v))
        by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
      smul_zero := fun a => by
        show (if a = 0 then (0 : Additive Q) else 0) = 0; by_cases ha : a = 0 <;> simp [ha]
      smul_add := fun a u v => by
        show (if a = 0 then 0 else u + v) = (if a = 0 then 0 else u) + (if a = 0 then 0 else v)
        by_cases ha : a = 0 <;> simp [ha]
      add_smul := fun a b v => by
        show (if a + b = 0 then 0 else v) = (if a = 0 then 0 else v) + (if b = 0 then 0 else v)
        by_cases ha : a = 0
        · subst ha; simp
        · by_cases hb : b = 0
          · subst hb; simp
          · have ha1 : a = 1 := by revert a ha; decide
            have hb1 : b = 1 := by revert b hb; decide
            subst ha1; subst hb1
            rw [if_pos (by decide : (1 : ZMod 2) + 1 = 0), if_neg (by decide : (1 : ZMod 2) ≠ 0)]
            exact (hQsq (Additive.toMul v)).symm
      zero_smul := fun v => by show (if (0 : ZMod 2) = 0 then 0 else v) = 0; simp }
  letI : Fintype (Additive Q) := Fintype.ofFinite _
  have hcard_eq : Fintype.card (Additive Q) = 2 ^ Module.finrank (ZMod 2) (Additive Q) := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := Additive Q)
  have hfinrank : Module.finrank (ZMod 2) (Additive Q) = d := by
    apply Nat.pow_right_injective (by decide : 1 < 2)
    dsimp only
    rw [← hcard_eq, ← Nat.card_eq_fintype_card, Nat.card_congr Additive.toMul, hQcard]
  let eGL : MulAut Q ≃ Matrix.GeneralLinearGroup (Fin d) (ZMod 2) :=
    let eLin : MulAut Q ≃ (Additive Q ≃ₗ[ZMod 2] Additive Q) :=
      { toFun := fun f =>
          { toFun := fun v => Additive.ofMul (f (Additive.toMul v))
            invFun := fun v => Additive.ofMul (f.symm (Additive.toMul v))
            left_inv := fun _ => by simp
            right_inv := fun _ => by simp
            map_add' := fun u v => map_mul f _ _
            map_smul' := fun c v => by
              fin_cases c
              · change Additive.ofMul (f (Additive.toMul (if (0 : ZMod 2) = 0 then 0 else v))) =
                  (if (0 : ZMod 2) = 0 then 0 else Additive.ofMul (f (Additive.toMul v))); simp
              · change Additive.ofMul (f (Additive.toMul (if (1 : ZMod 2) = 0 then 0 else v))) =
                  (if (1 : ZMod 2) = 0 then 0 else Additive.ofMul (f (Additive.toMul v))); simp }
        invFun := fun L =>
          { toFun := fun x => Additive.toMul (L (Additive.ofMul x))
            invFun := fun x => Additive.toMul (L.symm (Additive.ofMul x))
            left_inv := fun _ => by simp
            right_inv := fun _ => by simp
            map_mul' := fun x y => L.map_add (Additive.ofMul x) (Additive.ofMul y) }
        left_inv := fun _ => by ext; rfl
        right_inv := fun _ => by ext; rfl }
    let bQ : Module.Basis (Fin d) (ZMod 2) (Additive Q) :=
      (Module.finBasis (ZMod 2) (Additive Q)).reindex (finCongr hfinrank)
    let eEnd : (Additive Q ≃ₗ[ZMod 2] Additive Q) ≃ (Module.End (ZMod 2) (Additive Q))ˣ :=
      LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Additive Q) |>.toEquiv.symm
    let eMat : (Module.End (ZMod 2) (Additive Q))ˣ ≃ Matrix.GeneralLinearGroup (Fin d) (ZMod 2) :=
      (Units.mapEquiv (LinearMap.toMatrixAlgEquiv bQ).toMulEquiv).toEquiv
    eLin.trans (eEnd.trans eMat)
  rw [Nat.card_congr eGL, Matrix.card_GL_field]
  simp [ZMod.card]

theorem card_conjClasses_order_p_le (p : ℕ) (hp_mem : p = 3 ∨ p = 5 ∨ p = 7)
    (G : FiniteGrp.{0}) (b : ℕ) (hG : Nat.card G = 2 ^ b) :
    Nat.card {c : ConjClasses (MulAut G) //
      ∃ α : MulAut G, ConjClasses.mk α = c ∧ α ≠ 1 ∧ α ^ p = 1} ≤ 2 ^ (3 * b) := by
  classical
  have hp : p.Prime := by rcases hp_mem with rfl | rfl | rfl <;> decide
  have hp2 : p ≠ 2 := by rcases hp_mem with rfl | rfl | rfl <;> decide
  have hp_le8 : p ≤ 2 ^ 3 := by rcases hp_mem with rfl | rfl | rfl <;> decide
  haveI : Fact p.Prime := ⟨hp⟩
  letI : Finite (MulAut G) :=
    Finite.of_injective (fun f : MulAut G => (f : G → G)) DFunLike.coe_injective
  let S : Sylow p (MulAut G) := Classical.arbitrary _
  let T := {c : ConjClasses (MulAut G) //
    ∃ α : MulAut G, ConjClasses.mk α = c ∧ α ≠ 1 ∧ α ^ p = 1}
  have hcover : ∀ c : T, ∃ s : S, ConjClasses.mk (s : MulAut G) = c.1 := by
    rintro ⟨c, α, rfl, hne, hp_pow⟩
    have hord : orderOf α = p := by
      have hdvd : orderOf α ∣ p := orderOf_dvd_of_pow_eq_one hp_pow
      have hne1 : orderOf α ≠ 1 := fun h => hne (orderOf_eq_one_iff.mp h)
      exact (Nat.dvd_prime hp).mp hdvd |>.resolve_left hne1
    have hPp : IsPGroup p (Subgroup.zpowers α) :=
      IsPGroup.of_card (by rw [Nat.card_zpowers, hord, pow_one])
    obtain ⟨P, hle⟩ := hPp.exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (MulAut G) P S
    have hmem : g * α * g⁻¹ ∈ (S : Subgroup (MulAut G)) := by
      have hαP : α ∈ (P : Set (MulAut G)) := hle (Subgroup.mem_zpowers α)
      have h1 : MulAut.conj g α ∈ MulAut.conj g • (P : Set (MulAut G)) :=
        Set.smul_mem_smul_set hαP
      rw [← Sylow.coe_smul, hg] at h1
      exact h1
    refine ⟨⟨g * α * g⁻¹, hmem⟩, ?_⟩
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g⁻¹, by group⟩)
  let pick : T → S := fun c => (hcover c).choose
  have hpick_inj : Function.Injective pick := by
    intro c₁ c₂ h
    apply Subtype.ext
    rw [← (hcover c₁).choose_spec, ← (hcover c₂).choose_spec]
    exact congrArg (fun s : S => ConjClasses.mk (s : MulAut G)) h
  have hleS : Nat.card T ≤ Nat.card S := Nat.card_le_card_of_injective pick hpick_inj
  let Q := G ⧸ frattini G
  let toQuot : MulAut G →* MulAut Q :=
    { toFun := fun α =>
        QuotientGroup.congr (frattini G) (frattini G) α
          ((Subgroup.map_equiv_eq_comap_symm α (frattini G)).trans
            ((frattini_characteristic (G := G)).fixed α.symm))
      map_one' := by ext q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; rfl
      map_mul' := fun _ _ => by ext q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; rfl }
  have hinjS : Function.Injective (toQuot.comp S.toSubgroup.subtype) := by
    rw [injective_iff_map_eq_one]
    intro ⟨α, hαS⟩ hmap
    apply Subtype.ext
    by_contra hne
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp S.isPGroup') ⟨α, hαS⟩
    have hkpos : 1 ≤ k := by
      by_contra h0; have hk0 : k = 0 := by omega
      rw [hk0, pow_zero] at hk
      exact hne (congrArg Subtype.val (orderOf_eq_one_iff.mp hk))
    let β : MulAut G := α ^ (p ^ (k - 1))
    have hβp : β ^ p = 1 := by
      dsimp only [β]
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hkpos]
      have := pow_orderOf_eq_one (⟨α, hαS⟩ : S)
      rw [hk] at this
      exact congrArg Subtype.val this
    have hβne : β ≠ 1 := by
      intro h1
      have hdvd : orderOf (⟨α, hαS⟩ : S) ∣ p ^ (k - 1) :=
        orderOf_dvd_of_pow_eq_one (Subtype.ext h1)
      rw [hk] at hdvd
      have hle : p ^ k ≤ p ^ (k - 1) := Nat.le_of_dvd (Nat.pow_pos hp.pos) hdvd
      have := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
      omega
    exact hβne (frattini_aut_trivial_of_odd_prime hp hp2 hG β hβp (fun g => by
      have h1 : toQuot β = 1 := by
        dsimp only [β]; rw [map_pow]; have hmap' : toQuot α = 1 := hmap; rw [hmap', one_pow]
      exact MulEquiv.congr_fun h1 (QuotientGroup.mk g)))
  obtain ⟨d, hdb, hQaut⟩ := card_mulAut_frattini_quot hG
  have hSdvd : Nat.card S ∣ Nat.card (MulAut Q) := by
    let φ := toQuot.comp S.toSubgroup.subtype
    have hcard_range : Nat.card φ.range = Nat.card S :=
      Nat.card_congr (Equiv.ofBijective φ.rangeRestrict
        ⟨fun a b h => hinjS (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩).symm
    rw [← hcard_range]
    exact Subgroup.card_subgroup_dvd_card _
  obtain ⟨e, he⟩ := S.isPGroup'.exists_card_eq
  have hQne : Nat.card (MulAut Q) ≠ 0 := Nat.card_pos.ne'
  have he_le : e ≤ padicValNat p (Nat.card (MulAut Q)) := by
    rw [← padicValNat_dvd_iff_le hQne]; rwa [← he]
  have hval_le : padicValNat p (Nat.card (MulAut Q)) ≤ d := by
    rw [hQaut]; exact padicValNat_gl_le_of_mem p d hp_mem
  calc Nat.card T ≤ Nat.card S := hleS
    _ = p ^ e := he
    _ ≤ p ^ b := Nat.pow_le_pow_right hp.pos (he_le.trans (hval_le.trans hdb))
    _ ≤ (2 ^ 3) ^ b := Nat.pow_le_pow_left hp_le8 b
    _ = 2 ^ (3 * b) := by rw [← pow_mul]

end OMA.OddPrimeAutClasses

theorem OMA.solution :
    OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 :=
  OMA.OddPrimeAutClasses.card_conjClasses_order_p_le
