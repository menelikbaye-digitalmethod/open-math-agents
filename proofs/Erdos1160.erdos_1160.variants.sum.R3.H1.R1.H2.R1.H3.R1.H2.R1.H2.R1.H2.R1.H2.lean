import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finite.Sigma
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Proof of `Erdos1160.erdos_1160.variants.sum.R3.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2`:
Assuming the Wolf–Pyber bound on `m`-tuples generating an irreducible solvable subgroup of
`MulAut V` for an elementary abelian `p`-group `V`, we prove the `p`-group automorphism tuple
bound for `K` of order `p^f` (`f ≤ e`) with a prescribed `p`-subgroup `S ≤ MulAut K` of order
dividing `p^e`:

`Nat.card {u : Fin m → MulAut K // ...} ≤ p ^ (C₂ * e * m + D₂ * e ^ 2)`.

We induct strongly on `f` with the sharp invariant
`|S|^m * p^(C₁ * f * m + (D₁ + 3) * f^2)`:
1. Every nontrivial `p`-group `K` has a nontrivial elementary abelian `p`-subgroup inside its
   center `Z(K)` fixed setwise by all of `MulAut K`, so any `u : Fin m → MulAut K` admits a
   minimal nontrivial `u`-invariant central elementary abelian subgroup `A ≤ Z(K)` of order
   `p^d` (`1 ≤ d ≤ f`), on which `u` acts irreducibly.
2. For fixed `A`, the kernel `U` of `autStab A →* MulAut (K ⧸ A) × MulAut A` is an elementary
   abelian `p`-group of order at most `p^(d * (f - d))`.
3. For a fixed pair of quotient and central actions `(u_Q, u_V)`, every valid subgroup `L`
   meets `U` in `N = S_B ⊓ U`, lies in the normalizer `H` of `N`, and corresponds to a section
   modulo `N` agreeing on the `p`-Sylow image `S̄`, so coset averaging over `L̄ ⧸ S̄` bounds
   subgroup choices by `|U| ≤ p^(d * (f - d))` and generator lifts inside `L` by `|N|^m`.
4. Combining `|S_Q| * |N| ≤ |S|` with `|SubCentral d| ≤ p^(f * d)` and summing over `1 ≤ d ≤ f`
   absorbs all overhead into `(D₁ + 3) * f^2`.
-/

open scoped BigOperators
open Finset Erdos1160 CategoryTheory

namespace OMA.PGroupAutTuple

lemma subgroup_map_closure {G H : Type*} [Group G] [Group H] (f : G →* H) (s : Set G) :
    (Subgroup.closure s).map f = Subgroup.closure (f '' s) := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    intro x hx
    exact Subgroup.subset_closure ⟨x, hx, rfl⟩
  · rw [Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, Subgroup.subset_closure hx, rfl⟩

lemma isPGroup_of_injective {G H : Type*} [Group G] [Group H] {p : ℕ}
    (f : G →* H) (hf : Function.Injective f) (hpH : IsPGroup p H) :
    IsPGroup p G := by
  intro g
  obtain ⟨k, hk⟩ := hpH (f g)
  exact ⟨k, hf (by rw [map_pow, hk, map_one])⟩

lemma isPGroup_subgroupOf {G : Type*} [Group G] {p : ℕ} {S L : Subgroup G}
    (hpS : IsPGroup p S) : IsPGroup p (S.subgroupOf L) := by
  rintro ⟨⟨x, _⟩, hx⟩
  obtain ⟨k, hk⟩ := hpS ⟨x, hx⟩
  refine ⟨k, Subtype.ext (Subtype.ext ?_)⟩
  change x ^ p ^ k = 1
  exact congrArg (Subtype.val : S → G) hk

lemma index_eq_of_mulEquiv {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (e : G ≃* H) (S : Subgroup G) :
    (S.map e.toMonoidHom).index = S.index := by
  have hG : S.index * Nat.card S = Nat.card G := Subgroup.index_mul_card S
  have hH : (S.map e.toMonoidHom).index * Nat.card (S.map e.toMonoidHom) = Nat.card H :=
    Subgroup.index_mul_card (S.map e.toMonoidHom)
  have hGH : Nat.card G = Nat.card H := Nat.card_congr e.toEquiv
  have hS : Nat.card (S.map e.toMonoidHom) = Nat.card S := by
    let eS : S ≃* S.map e.toMonoidHom :=
      { toFun := fun s => ⟨e s.1, ⟨s.1, s.2, rfl⟩⟩
        invFun := fun t => ⟨e.symm t.1, by
          obtain ⟨s, hs, hst⟩ := t.2
          have h1 : e.symm t.1 = s := by rw [← hst]; exact e.symm_apply_apply s
          rwa [h1]⟩
        left_inv := fun s => Subtype.ext (e.symm_apply_apply s.1)
        right_inv := fun t => Subtype.ext (e.apply_symm_apply t.1)
        map_mul' := fun a b => Subtype.ext (map_mul e a.1 b.1) }
    exact (Nat.card_congr eS.toEquiv).symm
  rw [hS, ← hGH, ← hG] at hH
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hH

lemma card_le_one_of_subsingleton (α : Type*) [Subsingleton α] : Nat.card α ≤ 1 :=
  (Nat.card_le_card_of_injective (fun _ : α => ()) fun _ _ _ => Subsingleton.elim _ _).trans
    (by simp)

lemma card_eq_sum_fibers {α β : Type*} [Finite α] [Fintype β] (f : α → β) :
    Nat.card α = ∑ b : β, Nat.card {a : α // f a = b} := by
  classical
  let _ : ∀ b : β, Finite {a : α // f a = b} := fun b =>
    Finite.of_injective (Subtype.val : {a : α // f a = b} → α) Subtype.val_injective
  let iso : α ≃ Σ b : β, {a : α // f a = b} :=
    { toFun := fun a => ⟨f a, a, rfl⟩
      invFun := fun s => s.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _, rfl⟩ => rfl }
  exact (Nat.card_congr iso).trans Nat.card_sigma

lemma card_le_mul_of_fiber_le {α β : Type*} [Finite α] [Finite β] (f : α → β) (B : ℕ)
    (hf : ∀ b : β, Nat.card {a : α // f a = b} ≤ B) :
    Nat.card α ≤ Nat.card β * B := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  calc Nat.card α
      = ∑ b : β, Nat.card {a : α // f a = b} := card_eq_sum_fibers f
    _ ≤ ∑ _b : β, B := Finset.sum_le_sum fun b _ => hf b
    _ = Nat.card β * B := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]

/-- Relative generation when the subgroup index divides `p^b`. -/
lemma exists_gen_prime_pow_aux {P : Type*} [Group P] [Finite P] {p : ℕ} (hp : p.Prime) :
    ∀ (b : ℕ) (K : Subgroup P), K.index ∣ p ^ b → ∀ m : ℕ, b ≤ m →
      ∃ gen : Fin m → P, K ⊔ Subgroup.closure (Set.range gen) = ⊤ := by
  intro b
  induction b with
  | zero =>
    intro K hK m _
    have hK1 : K.index = 1 := Nat.dvd_one.mp (by simpa using hK)
    have hKt : K = ⊤ := Subgroup.index_eq_one.mp hK1
    exact ⟨fun _ => 1, by rw [hKt]; exact top_sup_eq _⟩
  | succ b ih =>
    intro K hK m hm
    by_cases hKt : K = ⊤
    · exact ⟨fun _ => 1, by rw [hKt]; exact top_sup_eq _⟩
    · obtain ⟨x, hx⟩ : ∃ x, x ∉ K := by
        by_contra h
        exact hKt (eq_top_iff.mpr fun y _ => by_contra fun hy => h ⟨y, hy⟩)
      set K' : Subgroup P := K ⊔ Subgroup.zpowers x
      have hmul : K.relIndex K' * K'.index = K.index := Subgroup.relIndex_mul_index le_sup_left
      have hrel_ne1 : K.relIndex K' ≠ 1 := by
        rw [Ne, Subgroup.relIndex_eq_one]
        intro hle
        exact hx (hle (le_sup_right (a := K) (Subgroup.mem_zpowers x)))
      let q := (K.relIndex K').minFac
      have hq : q.Prime := Nat.minFac_prime hrel_ne1
      have hq_dvd_pb : q ∣ p ^ (b + 1) :=
        (Nat.minFac_dvd _).trans ((Dvd.intro K'.index hmul).trans hK)
      have hqp : q = p :=
        (Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hq_dvd_pb) |>.resolve_left hq.ne_one
      obtain ⟨d, hd⟩ : p ∣ K.relIndex K' := hqp ▸ Nat.minFac_dvd _
      have hdvd' : K'.index ∣ p ^ b := by
        have h1 : p * (d * K'.index) ∣ p * p ^ b := by
          have heq1 : p * (d * K'.index) = K.index := by
            calc p * (d * K'.index) = (p * d) * K'.index := (mul_assoc p d _).symm
              _ = K.relIndex K' * K'.index := by rw [← hd]
              _ = K.index := hmul
          rw [heq1, ← pow_succ' p b]
          exact hK
        exact (Dvd.intro_left d rfl).trans (Nat.dvd_of_mul_dvd_mul_left hp.pos h1)
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨gen', hgen'⟩ := ih K' hdvd' m' (by omega)
      refine ⟨Fin.cons x gen', ?_⟩
      rw [eq_top_iff, ← hgen']
      refine sup_le (sup_le le_sup_left ?_) ?_
      · rw [Subgroup.zpowers_le]
        exact le_sup_right (a := K) (Subgroup.subset_closure ⟨0, rfl⟩)
      · refine le_sup_of_le_right (Subgroup.closure_mono ?_)
        rintro _ ⟨i, rfl⟩
        exact ⟨i.succ, rfl⟩

lemma exists_gen_prime_pow {P : Type*} [Group P] [Finite P] {p b m : ℕ} (hp : p.Prime)
    (hcard : Nat.card P = p ^ b) (hm : b ≤ m) :
    ∃ gen : Fin m → P, Subgroup.closure (Set.range gen) = ⊤ := by
  obtain ⟨gen, hgen⟩ := exists_gen_prime_pow_aux hp b (⊥ : Subgroup P)
    (by rw [Subgroup.index_bot, hcard]) m hm
  exact ⟨gen, by simpa using hgen⟩

/-- Number of subgroups of `K` of order `p^d` is at most `|K|^d`. -/
lemma card_subgroups_prime_pow_le (K : Type*) [Group K] [Finite K] {p d : ℕ} (hp : p.Prime) :
    Nat.card {A : Subgroup K // Nat.card A = p ^ d} ≤ (Nat.card K) ^ d := by
  classical
  let T := {A : Subgroup K // Nat.card A = p ^ d}
  have hex : ∀ A : T, ∃ v : Fin d → K, Subgroup.closure (Set.range v) = A.1 := by
    intro A
    obtain ⟨gen, hgen⟩ := exists_gen_prime_pow hp A.2 le_rfl
    refine ⟨fun i => (gen i : K), ?_⟩
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact (gen i).2
    · intro x hx
      have hx' : (⟨x, hx⟩ : A.1) ∈ (⊤ : Subgroup A.1) := Subgroup.mem_top _
      rw [← hgen] at hx'
      have hmap := Subgroup.mem_map_of_mem A.1.subtype hx'
      rw [subgroup_map_closure] at hmap
      refine Subgroup.closure_mono ?_ hmap
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  choose code hcode using hex
  have hinj : Function.Injective code := by
    intro A B h
    apply Subtype.ext
    rw [← hcode A, ← hcode B, h]
  calc Nat.card T
      ≤ Nat.card (Fin d → K) := Nat.card_le_card_of_injective code hinj
    _ = (Nat.card K) ^ d := by simp [Nat.card_fun]

/-- Recovering an element of exponent `p` from its `m`-th power when `¬ p ∣ m`. -/
lemma eq_of_pow_eq_of_exp_prime {M : Type*} [Group M] {p m : ℕ} (hp : p.Prime)
    (hnotdvd : ¬ p ∣ m) {a b : M} (ha : a ^ p = 1) (hb : b ^ p = 1) (heq : a ^ m = b ^ m) :
    a = b := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have hm0 : (m : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff m p).not.mpr hnotdvd
  let k : ℕ := ((m : ZMod p)⁻¹).val
  have hmk_zmod : ((m * k : ℕ) : ZMod p) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ hm0]
  have hmod : (m * k) % p = 1 := by
    have hv := congrArg ZMod.val hmk_zmod
    rwa [ZMod.val_natCast, ZMod.val_one] at hv
  have hdiv : m * k = p * (m * k / p) + 1 := by
    have h := (Nat.div_add_mod (m * k) p).symm
    rwa [hmod] at h
  have hpow_self : ∀ {x : M}, x ^ p = 1 → (x ^ m) ^ k = x := by
    intro x hx
    rw [← pow_mul, hdiv, pow_add, pow_mul, hx, one_pow, one_mul, pow_one]
  calc a = (a ^ m) ^ k := (hpow_self ha).symm
    _ = (b ^ m) ^ k := by rw [heq]
    _ = b := hpow_self hb

/-- Stabilizer of a subgroup `A ≤ K` inside `MulAut K`. -/
def autStab {K : Type*} [Group K] (A : Subgroup K) : Subgroup (MulAut K) where
  carrier := {φ : MulAut K | A.map φ.toMonoidHom = A}
  one_mem' := by
    change A.map (MonoidHom.id K) = A
    exact Subgroup.map_id A
  mul_mem' := by
    intro φ ψ hφ hψ
    change A.map (φ.toMonoidHom.comp ψ.toMonoidHom) = A
    rw [← Subgroup.map_map, hψ, hφ]
  inv_mem' := by
    intro φ hφ
    apply le_antisymm
    · rintro _ ⟨a, ha, rfl⟩
      have ha' : a ∈ A.map φ.toMonoidHom := hφ.symm ▸ ha
      obtain ⟨b, hb, rfl⟩ := ha'
      change φ.symm (φ b) ∈ A
      simpa using hb
    · intro a ha
      refine ⟨φ a, ?_, by simp⟩
      rw [← hφ]
      exact ⟨a, ha, rfl⟩

/-- Restriction of `autStab A` to `MulAut A`. -/
def restrictAut {K : Type*} [Group K] (A : Subgroup K) : autStab A →* MulAut A where
  toFun φ :=
    { toFun := fun a => ⟨φ.1 a.1, by
        have h : φ.1 a.1 ∈ A.map φ.1.toMonoidHom := ⟨a.1, a.2, rfl⟩
        rwa [φ.2] at h⟩
      invFun := fun a => ⟨φ.1.symm a.1, by
        have hinv : A.map φ.1⁻¹.toMonoidHom = A := (autStab A).inv_mem φ.2
        have h : φ.1⁻¹ a.1 ∈ A.map φ.1⁻¹.toMonoidHom := ⟨a.1, a.2, rfl⟩
        rwa [hinv] at h⟩
      left_inv := fun a => Subtype.ext (φ.1.symm_apply_apply a.1)
      right_inv := fun a => Subtype.ext (φ.1.apply_symm_apply a.1)
      map_mul' := fun a b => Subtype.ext (map_mul φ.1 a.1 b.1) }
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- Induced action of `autStab A` on `K ⧸ A` when `A` is normal. -/
noncomputable def quotientAut {K : Type*} [Group K] (A : Subgroup K) [A.Normal] :
    autStab A →* MulAut (K ⧸ A) where
  toFun φ := QuotientGroup.congr A A φ.1 φ.2
  map_one' := by
    ext q
    refine QuotientGroup.induction_on q fun _ => rfl
  map_mul' _ _ := by
    ext q
    refine QuotientGroup.induction_on q fun _ => rfl

lemma normal_of_le_center {K : Type*} [Group K] {A : Subgroup K} (hAc : A ≤ Subgroup.center K) :
    A.Normal := by
  refine ⟨fun a ha g => ?_⟩
  have hc : g * a = a * g := (Subgroup.mem_center_iff.mp (hAc ha)) g
  have h1 : g * a * g⁻¹ = a := by
    calc g * a * g⁻¹ = a * g * g⁻¹ := by rw [hc]
      _ = a := by group
  rwa [h1]

lemma comm_of_le_center {K : Type*} [Group K] {A : Subgroup K} (hAc : A ≤ Subgroup.center K) :
    IsMulCommutative A := by
  refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
  change a.1 * b.1 = b.1 * a.1
  exact (Subgroup.mem_center_iff.mp (hAc b.2)) a.1

/-- Minimal nontrivial `u`-invariant central elementary abelian subgroup of `K`. -/
lemma exists_min_central_elem_inv {K : Type*} [Group K] [Finite K] {p f m : ℕ}
    (hp : p.Prime) (hf : 1 ≤ f) (hK : Nat.card K = p ^ f) (u : Fin m → MulAut K) :
    ∃ (A : Subgroup K) (d : ℕ) (hu : ∀ i, u i ∈ autStab A),
      1 ≤ d ∧ d ≤ f ∧ Nat.card A = p ^ d ∧ A ≤ Subgroup.center K ∧
      (∀ a : A, a ^ p = 1) ∧
      (∀ W : Subgroup A,
        (∀ i, W.map (restrictAut A ⟨u i, hu i⟩).toMonoidHom = W) → W = ⊥ ∨ W = ⊤) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p K := IsPGroup.of_card hK
  have : Group.IsNilpotent K := hpg.isNilpotent
  have hKgt1 : 1 < Nat.card K := by
    rw [hK]
    exact one_lt_pow₀ hp.one_lt (by omega)
  have : Nontrivial K := (Finite.one_lt_card_iff_nontrivial).mp hKgt1
  have hZne : Subgroup.center K ≠ ⊥ := @Group.IsNilpotent.center_ne_bot K _ _ _
  let E₀ : Subgroup K :=
    { carrier := {x : K | x ∈ Subgroup.center K ∧ x ^ p = 1}
      one_mem' := ⟨(Subgroup.center K).one_mem, one_pow p⟩
      mul_mem' := by
        rintro x y ⟨hxZ, hxp⟩ ⟨hyZ, hyp⟩
        refine ⟨(Subgroup.center K).mul_mem hxZ hyZ, ?_⟩
        have hc : Commute x y := (Subgroup.mem_center_iff.mp hyZ) x
        rw [hc.mul_pow, hxp, hyp, mul_one]
      inv_mem' := by
        rintro x ⟨hxZ, hxp⟩
        exact ⟨(Subgroup.center K).inv_mem hxZ, by rw [inv_pow, hxp, inv_one]⟩ }
  have hE₀_ne : E₀ ≠ ⊥ := by
    have hZpg : IsPGroup p (Subgroup.center K) := hpg.to_subgroup _
    have hpdvd : p ∣ Nat.card (Subgroup.center K) :=
      hZpg.card_eq_or_dvd.resolve_left fun hc1 =>
        hZne (Subgroup.eq_bot_of_card_eq _ hc1)
    let _ : Fintype (Subgroup.center K) := Fintype.ofFinite _
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card (G := Subgroup.center K) p
      (by rwa [← Nat.card_eq_fintype_card])
    have hzp : (z : K) ^ p = 1 := congrArg Subtype.val (hz ▸ pow_orderOf_eq_one z)
    have hzne : (z : K) ≠ 1 := by
      intro h1
      have hz1 : z = 1 := Subtype.ext h1
      rw [hz1, orderOf_one] at hz
      exact hp.ne_one hz.symm
    intro hEb
    have hm : (z : K) ∈ E₀ := ⟨z.2, hzp⟩
    rw [hEb, Subgroup.mem_bot] at hm
    exact hzne hm
  have hE₀_char : ∀ φ : MulAut K, φ ∈ autStab E₀ := by
    have hle : ∀ φ : MulAut K, E₀.map φ.toMonoidHom ≤ E₀ := by
      rintro φ _ ⟨x, ⟨hxZ, hxp⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [Subgroup.mem_center_iff]
        intro g
        calc g * φ x = φ (φ.symm g * x) := by simp
          _ = φ (x * φ.symm g) := by rw [(Subgroup.mem_center_iff.mp hxZ) (φ.symm g)]
          _ = φ x * g := by simp
      · change φ x ^ p = 1
        rw [← map_pow, hxp, map_one]
    intro φ
    apply le_antisymm (hle φ)
    intro x hx
    refine ⟨φ.symm x, hle φ⁻¹ ⟨x, hx, rfl⟩, by simp⟩
  let _ : Finite (Subgroup K) :=
    Finite.of_injective (fun B : Subgroup K => (B : Set K)) SetLike.coe_injective
  have wf : WellFounded ((· < ·) : Subgroup K → Subgroup K → Prop) :=
    Finite.wellFounded_of_trans_of_irrefl _
  let S_set := {B : Subgroup K | B ≤ Subgroup.center K ∧ B ≠ ⊥ ∧
    (∀ b : B, b ^ p = 1) ∧ ∀ i, u i ∈ autStab B}
  have hE₀_mem : E₀ ∈ S_set :=
    ⟨fun _ hx => hx.1, hE₀_ne, fun b => Subtype.ext b.2.2, fun i => hE₀_char (u i)⟩
  obtain ⟨A, ⟨hAc, hAne, hAexp, huA⟩, hmin⟩ := wf.has_min S_set ⟨E₀, hE₀_mem⟩
  obtain ⟨d, hAd⟩ := (hpg.to_subgroup A).exists_card_eq
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    rw [hd_eq, pow_zero] at hAd
    exact hAne (Subgroup.eq_bot_of_card_eq A hAd)
  have hdf : d ≤ f := by
    have hdvd : p ^ d ∣ p ^ f := hAd ▸ hK ▸ A.card_subgroup_dvd_card
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  refine ⟨A, d, huA, hd1, hdf, hAd, hAc, hAexp, ?_⟩
  intro W hWinv
  let W' : Subgroup K := W.map A.subtype
  have hW'le : W' ≤ A := by
    rintro _ ⟨w, _, rfl⟩
    exact w.2
  rcases eq_or_ne W' ⊥ with hWb | hWne
  · left
    rw [eq_bot_iff]
    intro w hw
    have hm : (w : K) ∈ W' := ⟨w, hw, rfl⟩
    rw [hWb, Subgroup.mem_bot] at hm
    exact Subgroup.mem_bot.mpr (Subtype.ext hm)
  · right
    have hW'_mem : W' ∈ S_set := by
      refine ⟨hW'le.trans hAc, hWne, ?_, ?_⟩
      · rintro ⟨_, w, _, rfl⟩
        apply Subtype.ext
        change (w : K) ^ p = 1
        exact congrArg Subtype.val (hAexp w)
      · intro i
        change W'.map (u i).toMonoidHom = W'
        have hmap_eq : W'.map (u i).toMonoidHom =
            (W.map (restrictAut A ⟨u i, huA i⟩).toMonoidHom).map A.subtype := by
          ext x
          simp only [W', Subgroup.mem_map]
          constructor
          · rintro ⟨_, ⟨a, haW, rfl⟩, rfl⟩
            exact ⟨⟨u i a.1, by
              have h : u i a.1 ∈ A.map (u i).toMonoidHom := ⟨a.1, a.2, rfl⟩
              rwa [huA i] at h⟩, ⟨a, haW, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨a, haW, rfl⟩, rfl⟩
            exact ⟨a.1, ⟨a, haW, rfl⟩, rfl⟩
        rw [hmap_eq, hWinv i]
    have hWA_eq : W' = A := by
      by_contra hne
      exact hmin W' hW'_mem (lt_of_le_of_ne hW'le hne)
    rw [eq_top_iff]
    intro a _
    have haW' : (a : K) ∈ W' := hWA_eq.symm ▸ a.2
    obtain ⟨w, hwW, hweq⟩ := haW'
    have hwa : w = a := Subtype.ext hweq
    exact hwa ▸ hwW

/-- Properties of the kernel `U = ker(autStab A →* MulAut (K ⧸ A) × MulAut A)` when `A ≤ Z(K)`. -/
lemma stab_ker_props {K : Type*} [Group K] [Finite K] {p f d : ℕ}
    (hp : p.Prime) (hdf : d ≤ f) (hK : Nat.card K = p ^ f)
    (A : Subgroup K) (hAc : A ≤ Subgroup.center K) (hAd : Nat.card A = p ^ d)
    (hAexp : ∀ a : A, a ^ p = 1) :
    letI : A.Normal := normal_of_le_center hAc
    let π : autStab A →* MulAut (K ⧸ A) × MulAut A :=
      (quotientAut A).prod (restrictAut A)
    IsMulCommutative π.ker ∧ (∀ τ : π.ker, τ ^ p = 1) ∧
      Nat.card π.ker ≤ p ^ (d * (f - d)) ∧ IsPGroup p π.ker := by
  classical
  let _ : A.Normal := normal_of_le_center hAc
  let π : autStab A →* MulAut (K ⧸ A) × MulAut A :=
    (quotientAut A).prod (restrictAut A)
  have hdisp_mem : ∀ (τ : π.ker) (x : K), τ.1.1 x * x⁻¹ ∈ A := by
    intro τ x
    have hq : quotientAut A τ.1 = 1 := congrArg Prod.fst τ.2
    have hqx : quotientAut A τ.1 (QuotientGroup.mk' A x) = QuotientGroup.mk' A x :=
      congrFun (congrArg DFunLike.coe hq) (QuotientGroup.mk' A x)
    change QuotientGroup.mk' A (τ.1.1 x) = QuotientGroup.mk' A x at hqx
    refine (QuotientGroup.eq_one_iff (τ.1.1 x * x⁻¹)).mp ?_
    change QuotientGroup.mk' A (τ.1.1 x * x⁻¹) = 1
    rw [map_mul, map_inv, hqx, mul_inv_cancel]
  have hfix_A : ∀ (τ : π.ker) {a : K}, a ∈ A → τ.1.1 a = a := by
    intro τ a ha
    have hr : restrictAut A τ.1 = 1 := congrArg Prod.snd τ.2
    have hra : restrictAut A τ.1 ⟨a, ha⟩ = ⟨a, ha⟩ :=
      congrFun (congrArg DFunLike.coe hr) ⟨a, ha⟩
    exact congrArg Subtype.val hra
  have hcomm_U : IsMulCommutative π.ker := by
    refine ⟨⟨fun τ₁ τ₂ => ?_⟩⟩
    apply Subtype.ext
    apply Subtype.ext
    ext x
    obtain ⟨a₁, ha₁, hx₁⟩ : ∃ a₁ ∈ A, τ₁.1.1 x = a₁ * x :=
      ⟨τ₁.1.1 x * x⁻¹, hdisp_mem τ₁ x, by group⟩
    obtain ⟨a₂, ha₂, hx₂⟩ : ∃ a₂ ∈ A, τ₂.1.1 x = a₂ * x :=
      ⟨τ₂.1.1 x * x⁻¹, hdisp_mem τ₂ x, by group⟩
    have hc12 : a₂ * a₁ = a₁ * a₂ := (Subgroup.mem_center_iff.mp (hAc ha₁)) a₂
    change τ₁.1.1 (τ₂.1.1 x) = τ₂.1.1 (τ₁.1.1 x)
    calc τ₁.1.1 (τ₂.1.1 x)
        = τ₁.1.1 (a₂ * x) := congrArg _ hx₂
      _ = a₂ * (a₁ * x) := by rw [map_mul, hfix_A τ₁ ha₂, hx₁]
      _ = a₁ * (a₂ * x) := by rw [← mul_assoc, ← mul_assoc, hc12]
      _ = τ₂.1.1 (τ₁.1.1 x) := by rw [hx₁, map_mul, hfix_A τ₂ ha₁, hx₂]
  have hexp_U : ∀ τ : π.ker, τ ^ p = 1 := by
    intro τ
    apply Subtype.ext
    apply Subtype.ext
    ext x
    let a : K := τ.1.1 x * x⁻¹
    have ha : a ∈ A := hdisp_mem τ x
    have hap : a ^ p = 1 := congrArg Subtype.val (hAexp ⟨a, ha⟩)
    have hiter : ∀ k : ℕ, ((τ ^ k : π.ker).1.1 x) = a ^ k * x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Subgroup.coe_mul, Subgroup.coe_mul, MulAut.mul_apply, ih,
          map_mul, hfix_A τ (A.pow_mem ha k)]
        have hx : τ.1.1 x = a * x := by dsimp only [a]; group
        rw [hx, ← mul_assoc, ← pow_succ]
    change (τ ^ p : π.ker).1.1 x = x
    rw [hiter p, hap, one_mul]
  have hQcard : Nat.card (K ⧸ A) = p ^ (f - d) := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup A
    rw [hK, hAd] at hmul
    have hsub : f = (f - d) + d := (Nat.sub_add_cancel hdf).symm
    rw [hsub, pow_add] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul.symm
  obtain ⟨genQ, hgenQ⟩ := exists_gen_prime_pow hp hQcard le_rfl
  have hpre : ∀ j : Fin (f - d), ∃ g : K, QuotientGroup.mk' A g = genQ j :=
    fun j => QuotientGroup.mk'_surjective A (genQ j)
  choose gQ hgQ using hpre
  have hsup_top : A ⊔ Subgroup.closure (Set.range gQ) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hqx : QuotientGroup.mk' A x ∈ (⊤ : Subgroup (K ⧸ A)) := Subgroup.mem_top _
    rw [← hgenQ] at hqx
    have hsub : Subgroup.closure (Set.range genQ) ≤
        (Subgroup.closure (Set.range gQ)).map (QuotientGroup.mk' A) := by
      rw [subgroup_map_closure]
      refine Subgroup.closure_mono ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨gQ j, ⟨j, rfl⟩, hgQ j⟩
    obtain ⟨y, hy, hyx⟩ := hsub hqx
    have hxyA : x * y⁻¹ ∈ A := (QuotientGroup.eq_one_iff (x * y⁻¹)).mp (by
      change QuotientGroup.mk' A (x * y⁻¹) = 1
      rw [map_mul, map_inv, hyx, mul_inv_cancel])
    have hx_eq : x = (x * y⁻¹) * y := by group
    rw [hx_eq]
    exact mul_mem (Subgroup.mem_sup_left hxyA) (Subgroup.mem_sup_right hy)
  let codeU (τ : π.ker) (j : Fin (f - d)) : A := ⟨τ.1.1 (gQ j) * (gQ j)⁻¹, hdisp_mem τ (gQ j)⟩
  have hinjU : Function.Injective codeU := by
    intro τ₁ τ₂ heq
    apply Subtype.ext
    apply Subtype.ext
    ext x
    let EqSub : Subgroup K :=
      { carrier := {y : K | τ₁.1.1 y = τ₂.1.1 y}
        one_mem' := by simp
        mul_mem' := fun {y z} hy hz => by
          change τ₁.1.1 (y * z) = τ₂.1.1 (y * z)
          rw [map_mul, map_mul, hy, hz]
        inv_mem' := fun {y} hy => by
          change τ₁.1.1 y⁻¹ = τ₂.1.1 y⁻¹
          rw [map_inv, map_inv, hy] }
    have htop : EqSub = ⊤ := by
      rw [eq_top_iff, ← hsup_top]
      refine sup_le ?_ ?_
      · intro a ha
        change τ₁.1.1 a = τ₂.1.1 a
        rw [hfix_A τ₁ ha, hfix_A τ₂ ha]
      · rw [Subgroup.closure_le]
        rintro _ ⟨j, rfl⟩
        have hj := congrArg Subtype.val (congrFun heq j)
        change τ₁.1.1 (gQ j) * (gQ j)⁻¹ = τ₂.1.1 (gQ j) * (gQ j)⁻¹ at hj
        exact mul_right_cancel hj
    have hxmem : x ∈ EqSub := htop ▸ Subgroup.mem_top x
    exact hxmem
  have hcardU : Nat.card π.ker ≤ p ^ (d * (f - d)) := by
    calc Nat.card π.ker
        ≤ Nat.card (Fin (f - d) → A) := Nat.card_le_card_of_injective codeU hinjU
      _ = (Nat.card A) ^ (f - d) := by simp [Nat.card_fun]
      _ = p ^ (d * (f - d)) := by rw [hAd, ← pow_mul]
  exact ⟨hcomm_U, hexp_U, hcardU, fun τ => ⟨1, by simpa using hexp_U τ⟩⟩

/-- A `p`-subgroup of a finite group `G` whose index is not divisible by `p` is a Sylow `p`-subgroup. -/
noncomputable def sylow_of_pGroup_not_dvd_index {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Subgroup G) (hpP : IsPGroup p P) (hidx : ¬ p ∣ P.index) :
    Sylow p G := by
  have hp : p.Prime := Fact.out
  let a := Classical.choose hpP.exists_card_eq
  have ha : Nat.card P = p ^ a := Classical.choose_spec hpP.exists_card_eq
  have hmul : P.index * p ^ a = Nat.card G := by rw [← ha, Subgroup.index_mul_card]
  have hidx0 : P.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hpa0 : p ^ a ≠ 0 := pow_ne_zero a hp.ne_zero
  have hfac : (Nat.card G).factorization p = a := by
    rw [← hmul, Nat.factorization_mul hidx0 hpa0, Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hidx, zero_add, hp.factorization_pow,
      Finsupp.single_eq_same]
  exact Sylow.ofCard P (ha.trans (hfac ▸ rfl))

/-- Surjective image of a subgroup of `p'`-index also has `p'`-index. -/
lemma not_dvd_index_map_of_surjective {G Q : Type*} [Group G] [Finite G] [Group Q] [Finite Q]
    {p : ℕ} (f : G →* Q) (hsurj : Function.Surjective f) (S : Subgroup G)
    (hidx : ¬ p ∣ S.index) :
    ¬ p ∣ (S.map f).index := by
  intro hdvd
  apply hidx
  have hle : S ≤ (S.map f).comap f := Subgroup.le_comap_map f S
  have hmul : S.relIndex ((S.map f).comap f) * ((S.map f).comap f).index = S.index :=
    Subgroup.relIndex_mul_index hle
  have hcomap_idx : ((S.map f).comap f).index = (S.map f).index :=
    Subgroup.index_comap_of_surjective (S.map f) hsurj
  rw [hcomap_idx] at hmul
  exact hdvd.trans ⟨S.relIndex ((S.map f).comap f), by rw [mul_comm]; exact hmul.symm⟩

/-- Bounding the fiber of subgroups `L ≤ B` lifting `L̄` with fixed `p`-Sylow `S_B` over an
elementary abelian `p`-kernel `U = π.ker`. -/
lemma subgroup_lifts_card_le {B W : Type*} [Group B] [Finite B] [Group W] [Finite W]
    {p : ℕ} (hp : p.Prime) (π : B →* W)
    (hUcomm : IsMulCommutative π.ker) (hUexp : ∀ τ : π.ker, τ ^ p = 1)
    (hpU : IsPGroup p π.ker) (S_B : Subgroup B) (hpS : IsPGroup p S_B)
    (Lbar : Subgroup W) :
    Nat.card {L : Subgroup B // L.map π = Lbar ∧ S_B ≤ L ∧ ¬ p ∣ (S_B.subgroupOf L).index} ≤
      Nat.card π.ker := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let U := π.ker
  let N : Subgroup B := S_B ⊓ U
  let Fib := {L : Subgroup B // L.map π = Lbar ∧ S_B ≤ L ∧ ¬ p ∣ (S_B.subgroupOf L).index}
  by_cases hne : Nonempty Fib
  swap
  · have hemp : IsEmpty Fib := ⟨fun x => hne ⟨x⟩⟩
    rw [Nat.card_eq_zero.mpr (.inl hemp)]
    exact Nat.zero_le _
  let L₀ := Classical.choice hne
  have hLU_eq : ∀ L : Fib, L.1 ⊓ U = N := by
    intro L
    apply le_antisymm
    · intro x hx
      have hpSL : IsPGroup p (S_B.subgroupOf L.1) := isPGroup_subgroupOf hpS
      let sylL : Sylow p L.1 := sylow_of_pGroup_not_dvd_index (S_B.subgroupOf L.1) hpSL L.2.2.2
      let K_L : Subgroup L.1 := (L.1 ⊓ U).subgroupOf L.1
      have hKL_norm : K_L.Normal := by
        refine ⟨fun k hk g => ?_⟩
        change (g * k * g⁻¹ : L.1).1 ∈ L.1 ⊓ U
        exact ⟨(g * k * g⁻¹ : L.1).2, (inferInstance : U.Normal).conj_mem k.1 hk.2 g.1⟩
      have hpKL : IsPGroup p K_L := by
        have hpLU : IsPGroup p ↥(L.1 ⊓ U) :=
          isPGroup_of_injective
            (Subgroup.inclusion (inf_le_right : L.1 ⊓ U ≤ U))
            (Subgroup.inclusion_injective _) hpU
        exact isPGroup_subgroupOf hpLU
      have hle_syl : K_L ≤ sylL.toSubgroup := hpKL.le_sylow_of_normal sylL
      have hxKL : (⟨x, hx.1⟩ : L.1) ∈ K_L := hx
      have hxS : x ∈ S_B := hle_syl hxKL
      exact ⟨hxS, hx.2⟩
    · exact inf_le_inf_right U L.2.2.1
  let H : Subgroup B :=
    { carrier := {g : B | ∀ x : B, x ∈ N ↔ g * x * g⁻¹ ∈ N}
      one_mem' := fun x => by simp
      mul_mem' := fun {g₁ g₂} h₁ h₂ x => by
        rw [h₂ x, h₁ (g₂ * x * g₂⁻¹)]
        have heq : g₁ * (g₂ * x * g₂⁻¹) * g₁⁻¹ = (g₁ * g₂) * x * (g₁ * g₂)⁻¹ := by group
        rw [heq]
      inv_mem' := fun {g} hg x => by
        have h := hg (g⁻¹ * x * g)
        simpa [mul_assoc] using h.symm }
  have hU_le_H : U ≤ H := by
    intro u hu x
    constructor
    · intro hx
      have hcomm : u * x = x * u :=
        congrArg Subtype.val (hUcomm.is_comm.comm ⟨u, hu⟩ ⟨x, hx.2⟩)
      have heq : u * x * u⁻¹ = x := by
        calc u * x * u⁻¹ = x * u * u⁻¹ := by rw [hcomm]
          _ = x := by group
      rwa [heq]
    · intro hx
      have hcomm : u⁻¹ * (u * x * u⁻¹) = (u * x * u⁻¹) * u⁻¹ :=
        congrArg Subtype.val (hUcomm.is_comm.comm ⟨u⁻¹, U.inv_mem hu⟩ ⟨u * x * u⁻¹, hx.2⟩)
      have heq : x = u * x * u⁻¹ := by
        calc x = u⁻¹ * (u * x * u⁻¹) * u := by group
          _ = (u * x * u⁻¹) * u⁻¹ * u := by rw [hcomm]
          _ = u * x * u⁻¹ := by group
      rwa [heq]
  have hL_le_H : ∀ L : Fib, L.1 ≤ H := by
    intro L g hg x
    rw [← hLU_eq L]
    constructor
    · intro hx
      exact ⟨L.1.mul_mem (L.1.mul_mem hg hx.1) (L.1.inv_mem hg),
        (inferInstance : U.Normal).conj_mem x hx.2 g⟩
    · intro hx
      have hx' : g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ ∈ L.1 ⊓ U :=
        ⟨L.1.mul_mem (L.1.mul_mem (L.1.inv_mem hg) hx.1) (L.1.inv_mem (L.1.inv_mem hg)),
          (inferInstance : U.Normal).conj_mem _ hx.2 g⁻¹⟩
      have heq : g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ = x := by group
      rwa [heq] at hx'
  have hS_le_H : S_B ≤ H := L₀.2.2.1.trans (hL_le_H L₀)
  let N_H : Subgroup H := N.subgroupOf H
  have hNH_norm : N_H.Normal := ⟨fun n hn h => (h.2 n.1).mp hn⟩
  let _ : N_H.Normal := hNH_norm
  let Hbar := H ⧸ N_H
  let qN : H →* Hbar := QuotientGroup.mk' N_H
  let U_H : Subgroup H := U.subgroupOf H
  let Ubar : Subgroup Hbar := U_H.map qN
  have hUbar_norm : Ubar.Normal := by
    refine ⟨fun y hy q => ?_⟩
    obtain ⟨u, hu, rfl⟩ := hy
    obtain ⟨h, hq_eq⟩ := QuotientGroup.mk'_surjective N_H q
    rw [← hq_eq]
    refine ⟨h * u * h⁻¹, ?_, ?_⟩
    · exact (inferInstance : U.Normal).conj_mem u.1 hu h.1
    · change qN (h * u * h⁻¹) = qN h * qN u * (qN h)⁻¹
      simp [map_mul, map_inv]
  let _ : Ubar.Normal := hUbar_norm
  let _ : CommGroup Ubar :=
    { (inferInstance : Group Ubar) with
      mul_comm := by
        rintro ⟨_, ⟨u₁, hu₁, rfl⟩⟩ ⟨_, ⟨u₂, hu₂, rfl⟩⟩
        apply Subtype.ext
        change qN (u₁ * u₂) = qN (u₂ * u₁)
        congr 1
        apply Subtype.ext
        change u₁.1 * u₂.1 = u₂.1 * u₁.1
        exact congrArg Subtype.val (hUcomm.is_comm.comm ⟨u₁.1, hu₁⟩ ⟨u₂.1, hu₂⟩) }
  have hUbar_exp : ∀ u : Ubar, u ^ p = 1 := by
    rintro ⟨_, ⟨u, hu, rfl⟩⟩
    apply Subtype.ext
    change (qN u) ^ p = 1
    rw [← map_pow]
    have hup : u ^ p = 1 := by
      apply Subtype.ext
      change u.1 ^ p = 1
      exact congrArg Subtype.val (hUexp ⟨u.1, hu⟩)
    rw [hup, map_one]
  have hUbar_card : Nat.card Ubar ≤ Nat.card U := by
    let f_UH : U_H → Ubar := fun u => ⟨qN u.1, ⟨u.1, u.2, rfl⟩⟩
    have hsurj_UH : Function.Surjective f_UH := by
      rintro ⟨_, u, hu, rfl⟩
      exact ⟨⟨u, hu⟩, rfl⟩
    have hle1 : Nat.card Ubar ≤ Nat.card U_H :=
      Nat.card_le_card_of_injective (Function.surjInv hsurj_UH) (Function.injective_surjInv hsurj_UH)
    let inc_UH : U_H → U := fun u => ⟨u.1.1, u.2⟩
    have hle2 : Nat.card U_H ≤ Nat.card U :=
      Nat.card_le_card_of_injective inc_UH fun a b h =>
        Subtype.ext (Subtype.ext (congrArg (Subtype.val : U → B) h))
    exact hle1.trans hle2
  let πbar : Hbar →* W :=
    QuotientGroup.lift N_H (π.comp H.subtype) (fun x hx => hx.2)
  have hker_πbar : πbar.ker ≤ Ubar := by
    intro q hq
    obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective N_H q
    exact ⟨h, hq, rfl⟩
  let M_of (L : Fib) : Subgroup Hbar := (L.1.subgroupOf H).map qN
  have hM_inj : ∀ L₁ L₂ : Fib, M_of L₁ = M_of L₂ → L₁ = L₂ := by
    intro L₁ L₂ hM
    have hNH_le : ∀ L : Fib, N_H ≤ L.1.subgroupOf H :=
      fun L x hx => L.2.2.1 hx.1
    have hc1 : (M_of L₁).comap qN = L₁.1.subgroupOf H :=
      Subgroup.comap_map_eq_self ((QuotientGroup.ker_mk' N_H).trans_le (hNH_le L₁))
    have hc2 : (M_of L₂).comap qN = L₂.1.subgroupOf H :=
      Subgroup.comap_map_eq_self ((QuotientGroup.ker_mk' N_H).trans_le (hNH_le L₂))
    have hsub_eq : L₁.1.subgroupOf H = L₂.1.subgroupOf H := by rw [← hc1, ← hc2, hM]
    apply Subtype.ext
    ext g
    constructor
    · intro hg
      have hm : (⟨g, hL_le_H L₁ hg⟩ : H) ∈ L₁.1.subgroupOf H := hg
      rw [hsub_eq] at hm
      exact hm
    · intro hg
      have hm : (⟨g, hL_le_H L₂ hg⟩ : H) ∈ L₂.1.subgroupOf H := hg
      rw [← hsub_eq] at hm
      exact hm
  have hsec : ∀ L : Fib, ∃ σ : Lbar →* Hbar,
      σ.range = M_of L ∧ (∀ x : Lbar, πbar (σ x) = x.1) ∧
      (∀ (s : B) (hs : s ∈ S_B) (hms : π s ∈ Lbar), σ ⟨π s, hms⟩ =
        qN ⟨s, hS_le_H hs⟩) := by
    intro L
    let resM : M_of L →* Lbar :=
      { toFun := fun y => ⟨πbar y.1, by
          obtain ⟨h, hhL, hhy⟩ := y.2
          rw [← hhy]
          have hm : π h.1 ∈ L.1.map π := ⟨h.1, hhL, rfl⟩
          exact L.2.1 ▸ hm⟩
        map_one' := by ext; simp
        map_mul' := fun a b => by ext; simp }
    have hbij : Function.Bijective resM := by
      constructor
      · intro a b hab
        have hab1 : πbar a.1 = πbar b.1 := congrArg Subtype.val hab
        have h1 : πbar (a.1 * b.1⁻¹) = 1 := by
          rw [map_mul, map_inv, hab1, mul_inv_cancel]
        obtain ⟨ha_h, haL, ha_eq⟩ := a.2
        obtain ⟨hb_h, hbL, hb_eq⟩ := b.2
        have hab_eq : qN (ha_h * hb_h⁻¹) = a.1 * b.1⁻¹ := by simp [ha_eq, hb_eq]
        rw [← hab_eq] at h1
        have hπ_one : π (ha_h.1 * hb_h.1⁻¹) = 1 := h1
        have hmem_LU : ha_h.1 * hb_h.1⁻¹ ∈ L.1 ⊓ U :=
          ⟨L.1.mul_mem haL (L.1.inv_mem hbL), hπ_one⟩
        rw [hLU_eq L] at hmem_LU
        have hmem_NH : ha_h * hb_h⁻¹ ∈ N_H := hmem_LU
        have hq1 : qN (ha_h * hb_h⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hmem_NH
        rw [hab_eq] at hq1
        exact Subtype.ext (mul_inv_eq_one.mp hq1)
      · intro x
        have hx : x.1 ∈ L.1.map π := L.2.1.ge x.2
        obtain ⟨g, hgL, hgx⟩ := hx
        exact ⟨⟨qN ⟨g, hL_le_H L hgL⟩, ⟨⟨g, hL_le_H L hgL⟩, hgL, rfl⟩⟩, Subtype.ext hgx⟩
    let eM : M_of L ≃* Lbar := MulEquiv.ofBijective resM hbij
    let σ : Lbar →* Hbar := (M_of L).subtype.comp eM.symm.toMonoidHom
    refine ⟨σ, ?_, ?_, ?_⟩
    · ext y
      simp only [σ, MonoidHom.mem_range, MonoidHom.comp_apply, Subgroup.coe_subtype]
      exact ⟨fun ⟨x, hx⟩ => hx ▸ (eM.symm x).2,
        fun hy => ⟨eM ⟨y, hy⟩, by simp⟩⟩
    · intro x
      have h := eM.apply_symm_apply x
      exact congrArg Subtype.val h
    · intro s hs hms
      let m_s : M_of L := ⟨qN ⟨s, hS_le_H hs⟩, ⟨⟨s, hS_le_H hs⟩, L.2.2.1 hs, rfl⟩⟩
      have hm : eM m_s = ⟨π s, hms⟩ := rfl
      rw [← hm]
      change (M_of L).subtype (eM.symm (eM m_s)) = m_s.1
      rw [eM.symm_apply_apply]
      rfl
  choose σ hσ_range hσ_proj hσ_S using hsec
  let Sbar : Subgroup Lbar := (S_B.map π).subgroupOf Lbar
  have hSbar_idx : ¬ p ∣ Sbar.index := by
    let π_L₀ : L₀.1 →* Lbar :=
      { toFun := fun g => ⟨π g.1, by
          have hm : π g.1 ∈ L₀.1.map π := ⟨g.1, g.2, rfl⟩
          exact L₀.2.1.le hm⟩
        map_one' := by ext; simp
        map_mul' := fun a b => by ext; simp }
    have hsurj₀ : Function.Surjective π_L₀ := by
      intro x
      have hx : x.1 ∈ L₀.1.map π := L₀.2.1.ge x.2
      obtain ⟨g, hg, hgx⟩ := hx
      exact ⟨⟨g, hg⟩, Subtype.ext hgx⟩
    have hmap_eq : (S_B.subgroupOf L₀.1).map π_L₀ = Sbar := by
      ext x
      simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Sbar]
      constructor
      · rintro ⟨⟨s, hsL⟩, hsS, rfl⟩
        exact ⟨s, hsS, rfl⟩
      · rintro ⟨s, hsS, hsx⟩
        exact ⟨⟨s, L₀.2.2.1 hsS⟩, hsS, Subtype.ext hsx⟩
    rw [← hmap_eq]
    exact not_dvd_index_map_of_surjective π_L₀ hsurj₀ (S_B.subgroupOf L₀.1) L₀.2.2.2
  let act₀ : Lbar →* MulAut Ubar := (@MulAut.conjNormal Hbar _ Ubar _).comp (σ L₀)
  have hδ_mem : ∀ (L : Fib) (x : Lbar), σ L x * (σ L₀ x)⁻¹ ∈ Ubar := by
    intro L x
    apply hker_πbar
    rw [MonoidHom.mem_ker, map_mul, map_inv, hσ_proj L x, hσ_proj L₀ x, mul_inv_cancel]
  let δ_of (L : Fib) (x : Lbar) : Ubar := ⟨σ L x * (σ L₀ x)⁻¹, hδ_mem L x⟩
  have hδ_cocycle : ∀ (L : Fib) (x y : Lbar), δ_of L (x * y) = δ_of L x * act₀ x (δ_of L y) := by
    intro L x y
    apply Subtype.ext
    rw [Subgroup.coe_mul]
    change σ L (x * y) * (σ L₀ (x * y))⁻¹ =
      (σ L x * (σ L₀ x)⁻¹) * (σ L₀ x * (σ L y * (σ L₀ y)⁻¹) * (σ L₀ x)⁻¹)
    rw [map_mul, map_mul]
    group
  have hδ_Sbar : ∀ (L : Fib) (x : Sbar), δ_of L x.1 = 1 := by
    intro L x
    obtain ⟨s, hsS, hsx⟩ := x.2
    have hms : π s ∈ Lbar := hsx ▸ x.1.2
    have hx_eq : x.1 = ⟨π s, hms⟩ := Subtype.ext hsx.symm
    apply Subtype.ext
    change σ L x.1 * (σ L₀ x.1)⁻¹ = 1
    rw [hx_eq, hσ_S L s hsS hms, hσ_S L₀ s hsS hms, mul_inv_cancel]
  let _ : Fintype (Lbar ⧸ Sbar) := Fintype.ofFinite _
  let m_idx := Fintype.card (Lbar ⧸ Sbar)
  have hm_notdvd : ¬ p ∣ m_idx := by
    have hm_eq : m_idx = Sbar.index :=
      (Nat.card_eq_fintype_card (α := Lbar ⧸ Sbar)).symm.trans Sbar.index_eq_card.symm
    rwa [hm_eq]
  let desc (L : Fib) : Lbar ⧸ Sbar → Ubar :=
    Quotient.lift (fun x : Lbar => δ_of L x) (by
      intro x₁ x₂ hrel
      have hmem : x₁⁻¹ * x₂ ∈ Sbar := QuotientGroup.leftRel_apply.mp hrel
      have h1 : δ_of L (x₁⁻¹ * x₂) = 1 := hδ_Sbar L ⟨x₁⁻¹ * x₂, hmem⟩
      have hx₂ : x₂ = x₁ * (x₁⁻¹ * x₂) := by group
      exact (calc δ_of L x₂ = δ_of L (x₁ * (x₁⁻¹ * x₂)) := congrArg (δ_of L) hx₂
        _ = δ_of L x₁ * act₀ x₁ (δ_of L (x₁⁻¹ * x₂)) := hδ_cocycle L x₁ _
        _ = δ_of L x₁ := by rw [h1, map_one, mul_one]).symm)
  let S_avg (L : Fib) : Ubar := ∏ q : Lbar ⧸ Sbar, desc L q
  have hS_avg_eq : ∀ (L : Fib) (x : Lbar), (δ_of L x) ^ m_idx = S_avg L * (act₀ x (S_avg L))⁻¹ := by
    intro L x
    have hperm : S_avg L = ∏ q : Lbar ⧸ Sbar, desc L (x • q) :=
      (Equiv.prod_comp (MulAction.toPerm x : Lbar ⧸ Sbar ≃ Lbar ⧸ Sbar) (desc L)).symm
    have hstep : ∀ q : Lbar ⧸ Sbar, desc L (x • q) = δ_of L x * act₀ x (desc L q) := by
      intro q
      refine Quotient.inductionOn' q fun y => ?_
      exact hδ_cocycle L x y
    have hprod : S_avg L = (δ_of L x) ^ m_idx * act₀ x (S_avg L) := by
      calc S_avg L = ∏ q : Lbar ⧸ Sbar, desc L (x • q) := hperm
        _ = ∏ q : Lbar ⧸ Sbar, (δ_of L x * act₀ x (desc L q)) :=
            Finset.prod_congr rfl fun q _ => hstep q
        _ = (∏ _q : Lbar ⧸ Sbar, δ_of L x) * (∏ q : Lbar ⧸ Sbar, act₀ x (desc L q)) :=
            Finset.prod_mul_distrib
        _ = (δ_of L x) ^ m_idx * act₀ x (S_avg L) := by
            rw [Finset.prod_const, Finset.card_univ, ← map_prod]
    exact eq_mul_inv_of_mul_eq hprod.symm
  have hSinj : Function.Injective S_avg := by
    intro L₁ L₂ hS
    have hδ_eq : ∀ x : Lbar, δ_of L₁ x = δ_of L₂ x := by
      intro x
      apply eq_of_pow_eq_of_exp_prime hp hm_notdvd (hUbar_exp _) (hUbar_exp _)
      rw [hS_avg_eq L₁ x, hS_avg_eq L₂ x, hS]
    have hσ_eq : σ L₁ = σ L₂ := by
      ext x
      have hx := congrArg Subtype.val (hδ_eq x)
      change σ L₁ x * (σ L₀ x)⁻¹ = σ L₂ x * (σ L₀ x)⁻¹ at hx
      exact mul_right_cancel hx
    exact hM_inj L₁ L₂ (by rw [← hσ_range L₁, ← hσ_range L₂, hσ_eq])
  exact (Nat.card_le_card_of_injective S_avg hSinj).trans hUbar_card

/-- Valid `m`-tuples in `MulAut K` with prescribed `p`-Sylow `S`. -/
abbrev ValidTuples (p m : ℕ) (K : Type*) [Group K] (S : Subgroup (MulAut K)) : Type _ :=
  {u : Fin m → MulAut K //
    Group.IsSolvable (Subgroup.closure (Set.range u)) ∧
    S ≤ Subgroup.closure (Set.range u) ∧
    ¬ p ∣ (S.subgroupOf (Subgroup.closure (Set.range u))).index}

lemma f_le_pow_prime (f p : ℕ) (hp : p.Prime) : f ≤ p ^ f := by
  calc f ≤ 2 ^ f := f.lt_two_pow_self.le
    _ ≤ p ^ f := Nat.pow_le_pow_left hp.two_le f

/-- Strong induction over `f` proving the sharp `|S|^m * p^(C₁ * f * m + (D₁ + 3) * f^2)` bound. -/
theorem aut_tuples_bound_ind {C₁ D₁ p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (h1 : ∀ (d : ℕ), 1 ≤ d →
      ∀ V : FiniteGrp.{0}, Nat.card V = p ^ d → IsMulCommutative V → (∀ x : V, x ^ p = 1) →
        Nat.card {u : Fin m → MulAut V //
          Group.IsSolvable (Subgroup.closure (Set.range u)) ∧
          ∀ W : Subgroup V, (∀ i, W.map (u i).toMonoidHom = W) → W = ⊥ ∨ W = ⊤} ≤
        p ^ (C₁ * d * m + D₁ * d ^ 2)) :
    ∀ (f : ℕ) (K : FiniteGrp.{0}) (S : Subgroup (MulAut K)),
      Nat.card K = p ^ f → IsPGroup p S →
      Nat.card (ValidTuples p m K S) ≤
        (Nat.card S) ^ m * p ^ (C₁ * f * m + (D₁ + 3) * f ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  intro f
  induction f using Nat.strong_induction_on with
  | h f ih =>
    intro K S hK hpS
    classical
    let _ : Finite (MulAut K) :=
      Finite.of_injective (fun φ : MulAut K => (φ : K → K)) DFunLike.coe_injective
    let _ : Finite (ValidTuples p m K S) :=
      Finite.of_injective Subtype.val Subtype.val_injective
    rcases eq_or_ne f 0 with rfl | hf0
    · rw [pow_zero] at hK
      let _ : Subsingleton K := (Nat.card_eq_one_iff_unique.mp hK).1
      let _ : Subsingleton (MulAut K) :=
        ⟨fun a b => by ext x; exact Subsingleton.elim _ _⟩
      let _ : Subsingleton (ValidTuples p m K S) :=
        ⟨fun a b => Subtype.ext (funext fun _ => Subsingleton.elim _ _)⟩
      have hcard1 : Nat.card (ValidTuples p m K S) ≤ 1 := card_le_one_of_subsingleton _
      have hSpos : 1 ≤ (Nat.card S) ^ m := Nat.one_le_pow m _ Nat.card_pos
      calc Nat.card (ValidTuples p m K S) ≤ 1 := hcard1
        _ ≤ (Nat.card S) ^ m := hSpos
        _ = (Nat.card S) ^ m * p ^ (C₁ * 0 * m + (D₁ + 3) * 0 ^ 2) := by simp
    · have hf1 : 1 ≤ f := Nat.pos_of_ne_zero hf0
      let SubCentral (d : Fin f) :=
        {A : Subgroup K // Nat.card A = p ^ (d.val + 1) ∧ A ≤ Subgroup.center K ∧
          (∀ a : A, a ^ p = 1) ∧ S ≤ autStab A}
      let LabelA := Σ d : Fin f, SubCentral d
      have hex_A : ∀ u : ValidTuples p m K S, ∃ lbl : LabelA,
          (∃ hu : ∀ i, u.1 i ∈ autStab lbl.2.1,
            ∀ W : Subgroup lbl.2.1,
              (∀ i, W.map (restrictAut lbl.2.1 ⟨u.1 i, hu i⟩).toMonoidHom = W) →
                W = ⊥ ∨ W = ⊤) := by
        intro u
        obtain ⟨A, d, huA, _, hdf, hAd, hAc, hAexp, hirr⟩ :=
          exists_min_central_elem_inv hp hf1 hK u.1
        have hS_le_stab : S ≤ autStab A := by
          refine u.2.2.1.trans ?_
          rw [Subgroup.closure_le]
          rintro _ ⟨i, rfl⟩
          exact huA i
        let d' : Fin f := ⟨d - 1, by omega⟩
        have hd_eq : d'.val + 1 = d := by dsimp [d']; omega
        exact ⟨⟨d', ⟨A, hd_eq.symm ▸ hAd, hAc, hAexp, hS_le_stab⟩⟩, huA, hirr⟩
      choose labelOf hlabelOf using hex_A
      let FiberA (lbl : LabelA) := {u : ValidTuples p m K S // labelOf u = lbl}
      have hcard_AFib : ∀ lbl : LabelA,
          Nat.card (FiberA lbl) ≤
            (Nat.card S) ^ m *
              p ^ (C₁ * f * m + ((D₁ + 3) * (f - (lbl.1.val + 1)) ^ 2 +
                D₁ * (lbl.1.val + 1) ^ 2 + (lbl.1.val + 1) * (f - (lbl.1.val + 1)))) := by
        intro lbl
        let d_fin := lbl.1
        let A_sub := lbl.2
        let d := d_fin.val + 1
        have hd1 : 1 ≤ d := by omega
        have hdf : d ≤ f := by omega
        let a := f - d
        have ha_lt : a < f := by omega
        let A := A_sub.1
        have hAd : Nat.card A = p ^ d := A_sub.2.1
        have hAc : A ≤ Subgroup.center K := A_sub.2.2.1
        have hAexp : ∀ x : A, x ^ p = 1 := A_sub.2.2.2.1
        have hS_stab : S ≤ autStab A := A_sub.2.2.2.2
        let _ : A.Normal := normal_of_le_center hAc
        have hAcomm : IsMulCommutative A := comm_of_le_center hAc
        let B := autStab A
        let Q_grp : FiniteGrp.{0} := FiniteGrp.of (K ⧸ A)
        let V_grp : FiniteGrp.{0} := FiniteGrp.of A
        have hQcard : Nat.card Q_grp = p ^ a := by
          change Nat.card (K ⧸ A) = p ^ (f - d)
          have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup A
          rw [hK, hAd] at hmul
          have hsub : f = (f - d) + d := (Nat.sub_add_cancel hdf).symm
          rw [hsub, pow_add] at hmul
          exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul.symm
        have hVcard : Nat.card V_grp = p ^ d := hAd
        let π_Q : B →* MulAut Q_grp := quotientAut A
        let π_V : B →* MulAut V_grp := restrictAut A
        let π : B →* MulAut Q_grp × MulAut V_grp := π_Q.prod π_V
        obtain ⟨hUcomm, hUexp, hUcard, hpU⟩ :=
          stab_ker_props hp hdf hK A hAc hAd hAexp
        let S_B : Subgroup B := S.subgroupOf B
        have hSB_card : Nat.card S_B = Nat.card S :=
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe hS_stab).toEquiv
        have hpSB : IsPGroup p S_B := isPGroup_subgroupOf hpS
        let S_Q : Subgroup (MulAut Q_grp) := S_B.map π_Q
        have hpSQ : IsPGroup p S_Q := hpSB.map _
        let N : Subgroup B := S_B ⊓ π.ker
        have hSQ_N_le : Nat.card S_Q * Nat.card N ≤ Nat.card S := by
          let πQ_SB : S_B →* S_Q :=
            { toFun := fun s => ⟨π_Q s.1, ⟨s.1, s.2, rfl⟩⟩
              map_one' := by ext; simp
              map_mul' := fun x y => by ext; simp }
          have hsurj_SB : Function.Surjective πQ_SB := by
            rintro ⟨_, s, hs, rfl⟩
            exact ⟨⟨s, hs⟩, rfl⟩
          have hquot_eq : Nat.card (S_B ⧸ πQ_SB.ker) = Nat.card S_Q :=
            Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πQ_SB hsurj_SB).toEquiv
          have hN_le_ker : Nat.card N ≤ Nat.card πQ_SB.ker := by
            refine Nat.card_le_card_of_injective
              (fun x : N => (⟨⟨x.1, x.2.1⟩, Subtype.ext (congrArg Prod.fst x.2.2)⟩ : πQ_SB.ker)) ?_
            intro x y h
            exact Subtype.ext (congrArg (fun z : πQ_SB.ker => z.1.1) h)
          calc Nat.card S_Q * Nat.card N
              ≤ Nat.card (S_B ⧸ πQ_SB.ker) * Nat.card πQ_SB.ker := by
                rw [hquot_eq]
                exact Nat.mul_le_mul_left _ hN_le_ker
            _ = Nat.card S_B := (Subgroup.card_eq_card_quotient_mul_card_subgroup πQ_SB.ker).symm
            _ = Nat.card S := hSB_card
        let IrrV := {v : Fin m → MulAut V_grp //
          Group.IsSolvable (Subgroup.closure (Set.range v)) ∧
          ∀ W : Subgroup V_grp, (∀ i, W.map (v i).toMonoidHom = W) → W = ⊥ ∨ W = ⊤}
        let PairQV := ValidTuples p m Q_grp S_Q × IrrV
        have hhu_of : ∀ z : FiberA lbl,
            (∃ hu : ∀ i, z.1.1 i ∈ B,
              ∀ W : Subgroup V_grp,
                (∀ i, W.map (π_V ⟨z.1.1 i, hu i⟩).toMonoidHom = W) → W = ⊥ ∨ W = ⊤) := by
          intro z
          have h := hlabelOf z.1
          rwa [z.2] at h
        let pairOf (z : FiberA lbl) : PairQV := by
          let hu := (hhu_of z).choose
          let u_B : Fin m → B := fun i => ⟨z.1.1 i, hu i⟩
          let L_B : Subgroup B := Subgroup.closure (Set.range u_B)
          have hLB_map : L_B.map B.subtype = Subgroup.closure (Set.range z.1.1) := by
            rw [subgroup_map_closure]
            congr 1
            ext φ
            simp [u_B]
          have hLB_eq_sub : L_B = (Subgroup.closure (Set.range z.1.1)).subgroupOf B := by
            rw [← hLB_map]
            ext b
            simp [Subgroup.mem_subgroupOf, Subgroup.mem_map]
          have hLB_sol : Group.IsSolvable L_B := by
            let eLB := Subgroup.subgroupOfEquivOfLe (H := Subgroup.closure (Set.range z.1.1)) (K := B)
              (by rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact hu i)
            letI : Group.IsSolvable (Subgroup.closure (Set.range z.1.1)) := z.1.2.1
            have : Group.IsSolvable ((Subgroup.closure (Set.range z.1.1)).subgroupOf B) :=
              Group.isSolvable_of_surjective (f := eLB.symm.toMonoidHom) eLB.symm.surjective
            rwa [hLB_eq_sub]
          letI : Group.IsSolvable L_B := hLB_sol
          have hSB_le_LB : S_B ≤ L_B := by
            intro s hs
            rw [hLB_eq_sub]
            exact z.1.2.2.1 hs
          have hSB_idx : ¬ p ∣ (S_B.subgroupOf L_B).index := by
            let e1 : L_B ≃* Subgroup.closure (Set.range z.1.1) :=
              (MulEquiv.subgroupCongr hLB_eq_sub).trans
                (Subgroup.subgroupOfEquivOfLe
                  (by rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact hu i))
            have hmap_S : (S_B.subgroupOf L_B).map e1.toMonoidHom =
                S.subgroupOf (Subgroup.closure (Set.range z.1.1)) := by
              ext x
              simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, S_B]
              constructor
              · rintro ⟨y, hyS, rfl⟩
                exact hyS
              · intro hxS
                refine ⟨e1.symm x, ?_, by simp⟩
                have hval : (e1.symm x : L_B).1.1 = x.1 := rfl
                rwa [hval]
            have heq_idx : (S_B.subgroupOf L_B).index =
                (S.subgroupOf (Subgroup.closure (Set.range z.1.1))).index := by
              rw [← hmap_S]
              exact (index_eq_of_mulEquiv e1 (S_B.subgroupOf L_B)).symm
            rw [heq_idx]
            exact z.1.2.2.2
          let u_Q : Fin m → MulAut Q_grp := fun i => π_Q (u_B i)
          have hLQ_eq : Subgroup.closure (Set.range u_Q) = L_B.map π_Q := by
            rw [subgroup_map_closure]
            congr 1
            ext x
            simp [u_Q]
          have hu_Q_sol : Group.IsSolvable (Subgroup.closure (Set.range u_Q)) := by
            rw [hLQ_eq]
            let πQ_LB : L_B →* L_B.map π_Q :=
              { toFun := fun g => ⟨π_Q g.1, ⟨g.1, g.2, rfl⟩⟩
                map_one' := by ext; simp
                map_mul' := fun x y => by ext; simp }
            have hsurj : Function.Surjective πQ_LB := by
              rintro ⟨_, g, hg, rfl⟩
              exact ⟨⟨g, hg⟩, rfl⟩
            exact Group.isSolvable_of_surjective (f := πQ_LB) hsurj
          have hSQ_le : S_Q ≤ Subgroup.closure (Set.range u_Q) := by
            rw [hLQ_eq]
            exact Subgroup.map_mono hSB_le_LB
          have hSQ_idx : ¬ p ∣ (S_Q.subgroupOf (Subgroup.closure (Set.range u_Q))).index := by
            let πQ_LB : L_B →* Subgroup.closure (Set.range u_Q) :=
              { toFun := fun g => ⟨π_Q g.1, by rw [hLQ_eq]; exact ⟨g.1, g.2, rfl⟩⟩
                map_one' := by ext; simp
                map_mul' := fun x y => by ext; simp }
            have hsurj : Function.Surjective πQ_LB := by
              intro x
              have hx : x.1 ∈ L_B.map π_Q := hLQ_eq.le x.2
              obtain ⟨g, hg, hgx⟩ := hx
              exact ⟨⟨g, hg⟩, Subtype.ext hgx⟩
            have hmap_SQ : (S_B.subgroupOf L_B).map πQ_LB =
                S_Q.subgroupOf (Subgroup.closure (Set.range u_Q)) := by
              ext x
              simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, S_Q]
              constructor
              · rintro ⟨g, hgS, rfl⟩
                exact ⟨g.1, hgS, rfl⟩
              · rintro ⟨s, hsS, hsx⟩
                exact ⟨⟨s, hSB_le_LB hsS⟩, hsS, Subtype.ext hsx⟩
            rw [← hmap_SQ]
            exact not_dvd_index_map_of_surjective πQ_LB hsurj (S_B.subgroupOf L_B) hSB_idx
          let u_V : Fin m → MulAut V_grp := fun i => π_V (u_B i)
          have hLV_eq : Subgroup.closure (Set.range u_V) = L_B.map π_V := by
            rw [subgroup_map_closure]
            congr 1
            ext x
            simp [u_V]
          have hu_V_sol : Group.IsSolvable (Subgroup.closure (Set.range u_V)) := by
            rw [hLV_eq]
            let πV_LB : L_B →* L_B.map π_V :=
              { toFun := fun g => ⟨π_V g.1, ⟨g.1, g.2, rfl⟩⟩
                map_one' := by ext; simp
                map_mul' := fun x y => by ext; simp }
            have hsurj : Function.Surjective πV_LB := by
              rintro ⟨_, g, hg, rfl⟩
              exact ⟨⟨g, hg⟩, rfl⟩
            exact Group.isSolvable_of_surjective (f := πV_LB) hsurj
          exact (⟨u_Q, hu_Q_sol, hSQ_le, hSQ_idx⟩, ⟨u_V, hu_V_sol, (hhu_of z).choose_spec⟩)
        have hpair_fib : ∀ pqv : PairQV,
            Nat.card {z : FiberA lbl // pairOf z = pqv} ≤
              p ^ (d * a) * (Nat.card N) ^ m := by
          intro pqv
          let w : Fin m → MulAut Q_grp × MulAut V_grp := fun i => (pqv.1.1 i, pqv.2.1 i)
          let Lbar : Subgroup (MulAut Q_grp × MulAut V_grp) := Subgroup.closure (Set.range w)
          let LFib := {L : Subgroup B // L.map π = Lbar ∧ S_B ≤ L ∧ ¬ p ∣ (S_B.subgroupOf L).index}
          let hL_of : {z : FiberA lbl // pairOf z = pqv} → LFib := fun z => by
            let hu := (hhu_of z.1).choose
            let u_B : Fin m → B := fun i => ⟨z.1.1.1 i, hu i⟩
            let L_B : Subgroup B := Subgroup.closure (Set.range u_B)
            have hw_eq : ∀ i, π (u_B i) = w i := by
              intro i
              have hp1 : (pairOf z.1).1.1 i = pqv.1.1 i :=
                congrFun (congrArg (fun x : PairQV => x.1.1) z.2) i
              have hp2 : (pairOf z.1).2.1 i = pqv.2.1 i :=
                congrFun (congrArg (fun x : PairQV => x.2.1) z.2) i
              exact Prod.ext hp1 hp2
            have hmap_Lbar : L_B.map π = Lbar := by
              rw [subgroup_map_closure]
              congr 1
              ext x
              simp only [Set.mem_image, Set.mem_range, w]
              constructor
              · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
                exact ⟨i, (hw_eq i).symm⟩
              · rintro ⟨i, rfl⟩
                exact ⟨u_B i, ⟨i, rfl⟩, hw_eq i⟩
            have hLB_eq_sub : L_B = (Subgroup.closure (Set.range z.1.1.1)).subgroupOf B := by
              have hLB_map : L_B.map B.subtype = Subgroup.closure (Set.range z.1.1.1) := by
                rw [subgroup_map_closure]
                congr 1
                ext φ
                simp [u_B]
              rw [← hLB_map]
              ext b
              simp [Subgroup.mem_subgroupOf, Subgroup.mem_map]
            have hSB_le : S_B ≤ L_B := fun s hs => by
              rw [hLB_eq_sub]
              exact z.1.1.2.2.1 hs
            have hSB_idx : ¬ p ∣ (S_B.subgroupOf L_B).index := by
              let e1 : L_B ≃* Subgroup.closure (Set.range z.1.1.1) :=
                (MulEquiv.subgroupCongr hLB_eq_sub).trans
                  (Subgroup.subgroupOfEquivOfLe
                    (by rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact hu i))
              have hmap_S : (S_B.subgroupOf L_B).map e1.toMonoidHom =
                  S.subgroupOf (Subgroup.closure (Set.range z.1.1.1)) := by
                ext x
                simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, S_B]
                constructor
                · rintro ⟨y, hyS, rfl⟩
                  exact hyS
                · intro hxS
                  refine ⟨e1.symm x, ?_, by simp⟩
                  have hval : (e1.symm x : L_B).1.1 = x.1 := rfl
                  rwa [hval]
              have heq_idx : (S_B.subgroupOf L_B).index =
                  (S.subgroupOf (Subgroup.closure (Set.range z.1.1.1))).index := by
                rw [← hmap_S]
                exact (index_eq_of_mulEquiv e1 (S_B.subgroupOf L_B)).symm
              rw [heq_idx]
              exact z.1.1.2.2.2
            exact ⟨L_B, hmap_Lbar, hSB_le, hSB_idx⟩
          have hsub_fib : ∀ L : LFib,
              Nat.card {z : {z : FiberA lbl // pairOf z = pqv} // hL_of z = L} ≤
                (Nat.card N) ^ m := by
            intro L
            let ZSub := {z : {z : FiberA lbl // pairOf z = pqv} // hL_of z = L}
            by_cases hz0 : Nonempty ZSub
            swap
            · have hemp : IsEmpty ZSub := ⟨fun x => hz0 ⟨x⟩⟩
              rw [Nat.card_eq_zero.mpr (.inl hemp)]
              exact Nat.zero_le _
            let z₀ := Classical.choice hz0
            have hLU_N : L.1 ⊓ π.ker = N := by
              apply le_antisymm
              · intro x hx
                have hpSL : IsPGroup p (S_B.subgroupOf L.1) := isPGroup_subgroupOf hpSB
                let sylL := sylow_of_pGroup_not_dvd_index (S_B.subgroupOf L.1) hpSL L.2.2.2
                let KL : Subgroup L.1 := (L.1 ⊓ π.ker).subgroupOf L.1
                have hKL_norm : KL.Normal :=
                  ⟨fun k hk g => ⟨(g * k * g⁻¹ : L.1).2,
                    (inferInstance : π.ker.Normal).conj_mem k.1 hk.2 g.1⟩⟩
                have hpKL : IsPGroup p KL := by
                  have hpLU : IsPGroup p ↥(L.1 ⊓ π.ker) :=
                    isPGroup_of_injective
                      (Subgroup.inclusion (inf_le_right : L.1 ⊓ π.ker ≤ π.ker))
                      (Subgroup.inclusion_injective _) hpU
                  exact isPGroup_subgroupOf hpLU
                have hle_syl : KL ≤ sylL.toSubgroup := hpKL.le_sylow_of_normal sylL
                have hxKL : (⟨x, hx.1⟩ : L.1) ∈ KL := hx
                have hxS : x ∈ S_B := hle_syl hxKL
                exact ⟨hxS, hx.2⟩
              · exact inf_le_inf_right _ L.2.2.1
            let bOf (z : ZSub) (i : Fin m) : B := ⟨z.1.1.1.1 i, (hhu_of z.1.1).choose i⟩
            have hu_mem_L : ∀ (z : ZSub) (i : Fin m), bOf z i ∈ L.1 := by
              intro z i
              rw [← congrArg Subtype.val z.2]
              exact Subgroup.subset_closure ⟨i, rfl⟩
            have hπ_u_eq : ∀ (z : ZSub) (i : Fin m), π (bOf z i) = w i := by
              intro z i
              have hp1 : (pairOf z.1.1).1.1 i = pqv.1.1 i :=
                congrFun (congrArg (fun x : PairQV => x.1.1) z.1.2) i
              have hp2 : (pairOf z.1.1).2.1 i = pqv.2.1 i :=
                congrFun (congrArg (fun x : PairQV => x.2.1) z.1.2) i
              exact Prod.ext hp1 hp2
            let codeZ (z : ZSub) (i : Fin m) : N :=
              ⟨bOf z i * (bOf z₀ i)⁻¹, by
                rw [← hLU_N]
                refine ⟨L.1.mul_mem (hu_mem_L z i) (L.1.inv_mem (hu_mem_L z₀ i)), ?_⟩
                change π (bOf z i * (bOf z₀ i)⁻¹) = 1
                rw [map_mul, map_inv, hπ_u_eq z i, hπ_u_eq z₀ i, mul_inv_cancel]⟩
            have hinjZ : Function.Injective codeZ := by
              intro z₁ z₂ hc
              apply Subtype.ext
              apply Subtype.ext
              apply Subtype.ext
              apply Subtype.ext
              funext i
              have hi := congrArg (fun x : N => x.1.1) (congrFun hc i)
              change z₁.1.1.1.1 i * (z₀.1.1.1.1 i)⁻¹ = z₂.1.1.1.1 i * (z₀.1.1.1.1 i)⁻¹ at hi
              exact mul_right_cancel hi
            calc Nat.card ZSub
                ≤ Nat.card (Fin m → N) := Nat.card_le_card_of_injective codeZ hinjZ
              _ = (Nat.card N) ^ m := by simp [Nat.card_fun]
          let _ : Finite B := inferInstance
          let _ : Finite (Subgroup B) :=
            Finite.of_injective (fun L : Subgroup B => (L : Set B)) SetLike.coe_injective
          let _ : Finite LFib := Finite.of_injective Subtype.val Subtype.val_injective
          let _ : Finite (FiberA lbl) := Finite.of_injective Subtype.val Subtype.val_injective
          let _ : Finite {z : FiberA lbl // pairOf z = pqv} :=
            Finite.of_injective Subtype.val Subtype.val_injective
          calc Nat.card {z : FiberA lbl // pairOf z = pqv}
              ≤ Nat.card LFib * (Nat.card N) ^ m := card_le_mul_of_fiber_le hL_of _ hsub_fib
            _ ≤ Nat.card π.ker * (Nat.card N) ^ m :=
                Nat.mul_le_mul_right _ (subgroup_lifts_card_le hp π hUcomm hUexp hpU S_B hpSB Lbar)
            _ ≤ p ^ (d * a) * (Nat.card N) ^ m := Nat.mul_le_mul_right _ hUcard
        let _ : Finite (MulAut Q_grp) :=
          Finite.of_injective (fun φ : MulAut Q_grp => (φ : Q_grp → Q_grp)) DFunLike.coe_injective
        let _ : Finite (MulAut V_grp) :=
          Finite.of_injective (fun φ : MulAut V_grp => (φ : V_grp → V_grp)) DFunLike.coe_injective
        let _ : Finite (ValidTuples p m Q_grp S_Q) :=
          Finite.of_injective Subtype.val Subtype.val_injective
        let _ : Finite IrrV := Finite.of_injective Subtype.val Subtype.val_injective
        let _ : Finite PairQV := inferInstance
        let _ : Finite (FiberA lbl) := Finite.of_injective Subtype.val Subtype.val_injective
        have hPair_card : Nat.card PairQV ≤
            ((Nat.card S_Q) ^ m * p ^ (C₁ * a * m + (D₁ + 3) * a ^ 2)) *
              p ^ (C₁ * d * m + D₁ * d ^ 2) := by
          rw [Nat.card_prod]
          exact Nat.mul_le_mul (ih a ha_lt Q_grp S_Q hQcard hpSQ)
            (h1 d hd1 V_grp hVcard hAcomm hAexp)
        calc Nat.card (FiberA lbl)
            ≤ Nat.card PairQV * (p ^ (d * a) * (Nat.card N) ^ m) :=
              card_le_mul_of_fiber_le pairOf _ hpair_fib
          _ ≤ (((Nat.card S_Q) ^ m * p ^ (C₁ * a * m + (D₁ + 3) * a ^ 2)) *
                p ^ (C₁ * d * m + D₁ * d ^ 2)) * (p ^ (d * a) * (Nat.card N) ^ m) :=
              Nat.mul_le_mul_right _ hPair_card
          _ = (Nat.card S_Q * Nat.card N) ^ m *
                (p ^ (C₁ * a * m + (D₁ + 3) * a ^ 2) *
                  p ^ (C₁ * d * m + D₁ * d ^ 2) * p ^ (d * a)) := by
              rw [mul_pow]
              ring
          _ ≤ (Nat.card S) ^ m *
                p ^ (C₁ * f * m + ((D₁ + 3) * a ^ 2 + D₁ * d ^ 2 + d * a)) := by
              refine Nat.mul_le_mul (Nat.pow_le_pow_left hSQ_N_le m) ?_
              rw [← pow_add, ← pow_add]
              apply Nat.pow_le_pow_right hp.pos
              have hf_eq : a + d = f := Nat.sub_add_cancel hdf
              have hlin : C₁ * a * m + C₁ * d * m = C₁ * f * m := by
                calc C₁ * a * m + C₁ * d * m = C₁ * (a + d) * m := by ring
                  _ = C₁ * f * m := by rw [hf_eq]
              linarith
      let _ : Finite (Subgroup K) :=
        Finite.of_injective (fun A : Subgroup K => (A : Set K)) SetLike.coe_injective
      let _ : ∀ d : Fin f, Finite (SubCentral d) := fun _ =>
        Finite.of_injective Subtype.val Subtype.val_injective
      let _ : ∀ d : Fin f, Fintype (SubCentral d) := fun _ => Fintype.ofFinite _
      let _ : Fintype LabelA := Sigma.instFintype
      have hSub_card : ∀ d : Fin f, Nat.card (SubCentral d) ≤ p ^ (f * (d.val + 1)) := by
        intro d
        let f_sub : SubCentral d → {A : Subgroup K // Nat.card A = p ^ (d.val + 1)} :=
          fun A => ⟨A.1, A.2.1⟩
        have hinj : Function.Injective f_sub := fun x y h =>
          Subtype.ext (congrArg (Subtype.val : {A : Subgroup K // Nat.card A = p ^ (d.val + 1)} → Subgroup K) h)
        calc Nat.card (SubCentral d)
            ≤ Nat.card {A : Subgroup K // Nat.card A = p ^ (d.val + 1)} :=
              Nat.card_le_card_of_injective f_sub hinj
          _ ≤ (Nat.card K) ^ (d.val + 1) := card_subgroups_prime_pow_le K hp
          _ = p ^ (f * (d.val + 1)) := by rw [hK, ← pow_mul]
      have hd_bound : ∀ d_fin : Fin f,
          ∑ A : SubCentral d_fin, Nat.card (FiberA ⟨d_fin, A⟩) ≤
            (Nat.card S) ^ m * p ^ (C₁ * f * m + ((D₁ + 3) * f ^ 2 - f)) := by
        intro d_fin
        let d := d_fin.val + 1
        have hd1 : 1 ≤ d := by omega
        have hdf : d ≤ f := by omega
        let a := f - d
        have hf_eq : a + d = f := Nat.sub_add_cancel hdf
        have hexp_le : (D₁ + 3) * a ^ 2 + D₁ * d ^ 2 + d * a + f * d ≤
            (D₁ + 3) * f ^ 2 - f := by
          have had : a ≤ a * d := Nat.le_mul_of_pos_right a hd1
          have hdd : d ≤ d ^ 2 := by nlinarith
          have hmain : (D₁ + 3) * a ^ 2 + D₁ * d ^ 2 + d * a + (a + d) * d + (a + d) ≤
              (D₁ + 3) * (a + d) ^ 2 := by nlinarith
          rw [hf_eq] at hmain
          omega
        calc ∑ A : SubCentral d_fin, Nat.card (FiberA ⟨d_fin, A⟩)
            ≤ ∑ _A : SubCentral d_fin,
                (Nat.card S) ^ m *
                  p ^ (C₁ * f * m + ((D₁ + 3) * a ^ 2 + D₁ * d ^ 2 + d * a)) :=
              Finset.sum_le_sum fun A _ => hcard_AFib ⟨d_fin, A⟩
          _ = Nat.card (SubCentral d_fin) *
                ((Nat.card S) ^ m *
                  p ^ (C₁ * f * m + ((D₁ + 3) * a ^ 2 + D₁ * d ^ 2 + d * a))) := by
              rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
          _ ≤ p ^ (f * d) *
                ((Nat.card S) ^ m *
                  p ^ (C₁ * f * m + ((D₁ + 3) * a ^ 2 + D₁ * d ^ 2 + d * a))) :=
              Nat.mul_le_mul_right _ (hSub_card d_fin)
          _ = (Nat.card S) ^ m *
                p ^ (C₁ * f * m + ((D₁ + 3) * a ^ 2 + D₁ * d ^ 2 + d * a + f * d)) := by
              rw [← mul_assoc, mul_comm (p ^ (f * d)), mul_assoc, ← pow_add]
              ring_nf
          _ ≤ (Nat.card S) ^ m * p ^ (C₁ * f * m + ((D₁ + 3) * f ^ 2 - f)) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos (by omega))
      have hf_le_3f2 : f ≤ (D₁ + 3) * f ^ 2 := by nlinarith
      calc Nat.card (ValidTuples p m K S)
          = ∑ lbl : LabelA, Nat.card (FiberA lbl) := card_eq_sum_fibers labelOf
        _ = ∑ d_fin : Fin f, ∑ A : SubCentral d_fin, Nat.card (FiberA ⟨d_fin, A⟩) :=
            Fintype.sum_sigma (f := fun lbl : LabelA => Nat.card (FiberA lbl))
        _ ≤ ∑ _d_fin : Fin f,
              (Nat.card S) ^ m * p ^ (C₁ * f * m + ((D₁ + 3) * f ^ 2 - f)) :=
            Finset.sum_le_sum fun d_fin _ => hd_bound d_fin
        _ = f * ((Nat.card S) ^ m * p ^ (C₁ * f * m + ((D₁ + 3) * f ^ 2 - f))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ p ^ f * ((Nat.card S) ^ m * p ^ (C₁ * f * m + ((D₁ + 3) * f ^ 2 - f))) :=
            Nat.mul_le_mul_right _ (f_le_pow_prime f p hp)
        _ = (Nat.card S) ^ m * p ^ (f + (C₁ * f * m + ((D₁ + 3) * f ^ 2 - f))) := by
            rw [← mul_assoc, mul_comm (p ^ f), mul_assoc, ← pow_add]
        _ = (Nat.card S) ^ m * p ^ (C₁ * f * m + (D₁ + 3) * f ^ 2) := by
            congr 2
            omega

end OMA.PGroupAutTuple

theorem OMA.solution :
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨C₁, D₁, h1⟩
  refine ⟨C₁ + 1, D₁ + 3, fun p f e m hp hfe hm K S hK hSdvd => ?_⟩
  obtain ⟨s_exp, _, hs_card⟩ := (Nat.dvd_prime_pow hp).mp hSdvd
  have hpS : IsPGroup p S := IsPGroup.of_card hs_card
  have hS_le : Nat.card S ≤ p ^ e := Nat.le_of_dvd (Nat.pow_pos hp.pos) hSdvd
  have hind := OMA.PGroupAutTuple.aut_tuples_bound_ind hp hm
    (fun d hd => h1 p d m hp hd hm) f K S hK hpS
  calc Nat.card (OMA.PGroupAutTuple.ValidTuples p m K S)
      ≤ (Nat.card S) ^ m * p ^ (C₁ * f * m + (D₁ + 3) * f ^ 2) := hind
    _ ≤ (p ^ e) ^ m * p ^ (C₁ * e * m + (D₁ + 3) * e ^ 2) := by
        refine Nat.mul_le_mul (Nat.pow_le_pow_left hS_le m) (Nat.pow_le_pow_right hp.pos ?_)
        have hfm : C₁ * f * m ≤ C₁ * e * m :=
          Nat.mul_le_mul_right m (Nat.mul_le_mul_left C₁ hfe)
        have hf2 : (D₁ + 3) * f ^ 2 ≤ (D₁ + 3) * e ^ 2 :=
          Nat.mul_le_mul_left (D₁ + 3) (Nat.pow_le_pow_left hfe 2)
        omega
    _ = p ^ ((C₁ + 1) * e * m + (D₁ + 3) * e ^ 2) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        ring
