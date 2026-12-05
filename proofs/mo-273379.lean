import OMAStatements.S_mo_273379
import Mathlib

/-!
Disproof for mo-273379: hom counts do not determine a finitely presented crossed module

`main` says that two finitely presented crossed modules with the same number of homomorphisms
to every finite crossed module are isomorphic. We refute it already for crossed modules whose
second group is trivial, using a classical pair of finitely presented groups (Baumslag's
metacyclic examples) that cannot be told apart by finite quotients.

Idea of the proof, step by step.

1. For `a : ℕ` let `P a` be the presented group `⟨x, t | x ^ 25, t x t⁻¹ = x ^ a⟩`. It is
   finitely presented by Mathlib's instance for presented groups on finitely many relations.
2. Homomorphisms `P a →* K` correspond to pairs `(u, v)` in `K` with `u ^ 25 = 1` and
   `v u v⁻¹ = u ^ a` (universal property `PresentedGroup.toGroup`, uniqueness by
   `PresentedGroup.ext`).
3. Counting for a finite group `K` of order `n`. If `v u v⁻¹ = u ^ 6` then by induction
   `v ^ m u v⁻ᵐ = u ^ (6 ^ m)`. Choose `m` coprime to `n` with `m ≡ 2 (mod 5)` (a prime
   `m > n` in that class, by Dirichlet's theorem in Mathlib). Then `6 ^ m ≡ 11 (mod 25)`, so
   `(u, v) ↦ (u, v ^ m)` sends admissible pairs for `a = 6` to admissible pairs for `a = 11`,
   and it is injective because `v ↦ v ^ m` is a bijection of `K` (`powCoprime`). Symmetrically
   with `m ≡ 3 (mod 5)` and `11 ^ m ≡ 6 (mod 25)`. Hence `P 6` and `P 11` have the same number
   of homomorphisms to every finite group.
4. The crossed module `triv G = (G, 1)` (trivial second group, trivial action, trivial
   boundary) is finitely presented when `G` is, and its homomorphisms to any crossed module `Z`
   are exactly the group homomorphisms `G →* Z.G` (the second component is forced to be `1`).
   So `triv (P 6)` and `triv (P 11)` have the same counts to every finite crossed module.
5. `P a` is isomorphic to the semidirect product `ℤ/25 ⋊ ℤ` in which the generator of `ℤ` acts
   by multiplication by `a` (for `a = 6` and `a = 11`, both units mod 25): the two maps are
   built from `homOf` and `SemidirectProduct.lift`, and both composites are the identity by
   checking generators.
6. These two semidirect products are not isomorphic. An isomorphism `ψ` maps the torsion
   subgroup `ℤ/25` into itself (elements of finite order have trivial `ℤ`-component), say
   `ψ (x) = c`, and maps the generator of `ℤ` to an element whose `ℤ`-component `k` satisfies
   `k = ±1` (surjectivity onto the quotient `ℤ`). Applying `ψ` to `t x t⁻¹ = x ^ 6` gives
   `11 c = 6 c` (if `k = 1`) or `c = 66 c` (if `k = -1`) in `ℤ/25`; in both cases `5 c = 0`, so
   `ψ (x ^ 5) = 1`, contradicting injectivity since `x ^ 5 ≠ 1`.
7. An isomorphism of crossed modules `triv (P 6) ≅ triv (P 11)` would give a group isomorphism
   `P 6 ≃* P 11`, hence one between the two semidirect products: contradiction.
-/

namespace OMA.P273379

open OMA.S_mo_273379 Multiplicative

abbrev rels (a : ℕ) : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ 25, FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0 ^ a)⁻¹}

abbrev P (a : ℕ) := PresentedGroup (rels a)

def x (a : ℕ) : P a := PresentedGroup.of 0
def t (a : ℕ) : P a := PresentedGroup.of 1

lemma x_pow (a : ℕ) : x a ^ 25 = 1 := by
  have := PresentedGroup.one_of_mem (rels := rels a) (x := FreeGroup.of 0 ^ 25) (by simp)
  simpa [x, PresentedGroup.of] using this

lemma t_x (a : ℕ) : t a * x a * (t a)⁻¹ = x a ^ a := by
  have := PresentedGroup.one_of_mem (rels := rels a)
    (x := FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0 ^ a)⁻¹) (by simp)
  simp only [map_mul, map_inv, map_pow] at this
  exact mul_inv_eq_one.mp this

def homOf {K : Type} [Group K] (a : ℕ) (u v : K) (h1 : u ^ 25 = 1)
    (h2 : v * u * v⁻¹ = u ^ a) : P a →* K :=
  PresentedGroup.toGroup (f := ![u, v]) (by
    intro r hr
    rcases hr with rfl | rfl
    · simp [h1]
    · simp [h2])

lemma homOf_x {K : Type} [Group K] (a : ℕ) (u v : K) (h1 : u ^ 25 = 1)
    (h2 : v * u * v⁻¹ = u ^ a) : homOf a u v h1 h2 (x a) = u := by
  simp [homOf, x, PresentedGroup.toGroup.of]

lemma homOf_t {K : Type} [Group K] (a : ℕ) (u v : K) (h1 : u ^ 25 = 1)
    (h2 : v * u * v⁻¹ = u ^ a) : homOf a u v h1 h2 (t a) = v := by
  simp [homOf, t, PresentedGroup.toGroup.of]

lemma hom_ext' {K : Type} [Group K] {a : ℕ} {f g : P a →* K} (hx : f (x a) = g (x a))
    (ht : f (t a) = g (t a)) : f = g := by
  apply PresentedGroup.ext
  intro i
  fin_cases i
  · exact hx
  · exact ht

lemma conj_iter {K : Type} [Group K] {u v : K} {a : ℕ} (h2 : v * u * v⁻¹ = u ^ a) (m : ℕ) :
    v ^ m * u * (v ^ m)⁻¹ = u ^ (a ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc v ^ (m + 1) * u * (v ^ (m + 1))⁻¹ = v ^ m * (v * u * v⁻¹) * (v ^ m)⁻¹ := by group
      _ = (v ^ m * u * (v ^ m)⁻¹) ^ a := by rw [h2, conj_pow]
      _ = u ^ (a ^ (m + 1)) := by rw [ih, ← pow_mul, pow_succ]

lemma pow_reduce {K : Type} [Group K] {u : K} (h1 : u ^ 25 = 1) (k : ℕ) :
    u ^ k = u ^ (k % 25) := by
  conv_lhs => rw [← Nat.div_add_mod k 25]
  rw [pow_add, pow_mul, h1, one_pow, one_mul]

lemma exists_m (N : ℕ) (hN : 0 < N) (r : ZMod 5) (hr : IsUnit r) :
    ∃ m : ℕ, (m : ZMod 5) = r ∧ N.Coprime m := by
  obtain ⟨p, hpN, hp, hpr⟩ := Nat.forall_exists_prime_gt_and_eq_mod hr N
  refine ⟨p, hpr, ?_⟩
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hd
  have := Nat.le_of_dvd hN hd
  omega

lemma mod5 {m : ℕ} {r : ℕ} (h : (m : ZMod 5) = r) (hr : r < 5) : m % 5 = r := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr] at this

lemma pow6 {m : ℕ} (hm : m % 5 = 2) : 6 ^ m % 25 = 11 := by
  rw [← Nat.div_add_mod m 5, hm, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

lemma pow11 {m : ℕ} (hm : m % 5 = 3) : 11 ^ m % 25 = 6 := by
  rw [← Nat.div_add_mod m 5, hm, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

lemma card_le {K : Type} [Group K] [Finite K] (a b m : ℕ) (hm : a ^ m % 25 = b)
    (hc : (Nat.card K).Coprime m) :
    Nat.card (P a →* K) ≤ Nat.card (P b →* K) := by
  have key : ∀ f : P a →* K, (f (t a) ^ m) * f (x a) * (f (t a) ^ m)⁻¹ = f (x a) ^ b := by
    intro f
    have h1 : f (x a) ^ 25 = 1 := by rw [← map_pow, x_pow, map_one]
    have h2 : f (t a) * f (x a) * (f (t a))⁻¹ = f (x a) ^ a := by
      rw [← map_inv, ← map_mul, ← map_mul, t_x, map_pow]
    rw [conj_iter h2, pow_reduce h1, hm]
  let F : (P a →* K) → (P b →* K) := fun f =>
    homOf b (f (x a)) (f (t a) ^ m) (by rw [← map_pow, x_pow, map_one]) (key f)
  have hF : Function.Injective F := by
    intro f g hfg
    have hx := congrArg (fun φ => φ (x b)) hfg
    have ht := congrArg (fun φ => φ (t b)) hfg
    simp only [F, homOf_x, homOf_t] at hx ht
    apply hom_ext' hx
    exact (powCoprime hc).injective ht
  have hfin : Finite (P b →* K) := by
    apply Finite.of_injective (fun f : P b →* K => (f (x b), f (t b)))
    intro f g hfg
    simp only [Prod.mk.injEq] at hfg
    exact hom_ext' hfg.1 hfg.2
  exact Nat.card_le_card_of_injective F hF

lemma card_eq (K : Type) [Group K] [Finite K] :
    Nat.card (P 6 →* K) = Nat.card (P 11 →* K) := by
  have hN : 0 < Nat.card K := Nat.card_pos
  have u2 : IsUnit (2 : ZMod 5) := ⟨⟨2, 3, by decide, by decide⟩, rfl⟩
  have u3 : IsUnit (3 : ZMod 5) := ⟨⟨3, 2, by decide, by decide⟩, rfl⟩
  obtain ⟨m, hm, hc⟩ := exists_m _ hN 2 u2
  obtain ⟨m', hm', hc'⟩ := exists_m _ hN 3 u3
  apply le_antisymm
  · exact card_le 6 11 m (pow6 (mod5 (r := 2) (by simpa using hm) (by norm_num))) hc
  · exact card_le 11 6 m' (pow11 (mod5 (r := 3) (by simpa using hm') (by norm_num))) hc'

end OMA.P273379

namespace OMA.P273379

open OMA.S_mo_273379 Multiplicative

abbrev N := Multiplicative (ZMod 25)

/-- Multiplication by a unit `c` of `ZMod 25`, seen as an automorphism of `N`. -/
def σ (c d : ZMod 25) (h : d * c = 1) (h' : c * d = 1) : MulAut N where
  toFun n := ofAdd (c * toAdd n)
  invFun n := ofAdd (d * toAdd n)
  left_inv n := by simp [← mul_assoc, h]
  right_inv n := by simp [← mul_assoc, h']
  map_mul' m n := by simp [mul_add]

abbrev SD (s : MulAut N) := N ⋊[zpowersHom (MulAut N) s] Multiplicative ℤ

def gen : N := ofAdd 1

lemma gen_pow (k : ℕ) : gen ^ k = ofAdd (k : ZMod 25) := by
  simp [gen, ← ofAdd_nsmul]

lemma gen_pow_val (n : N) : gen ^ (toAdd n).val = n := by
  rw [gen_pow, ZMod.natCast_zmod_val]; rfl

lemma gen_pow25 : gen ^ 25 = 1 := by
  rw [gen_pow]; rfl

lemma N_hom_ext {K : Type} [Group K] {f g : N →* K} (h : f gen = g gen) : f = g := by
  refine MonoidHom.ext fun n => ?_
  rw [← gen_pow_val n, map_pow, map_pow, h]

def tgen : Multiplicative ℤ := ofAdd 1

lemma conj_inl (s : MulAut N) (n : N) :
    (SemidirectProduct.inr tgen : SD s) * SemidirectProduct.inl n *
      (SemidirectProduct.inr tgen)⁻¹ = SemidirectProduct.inl (s n) := by
  rw [← map_inv, ← SemidirectProduct.inl_aut]
  simp [tgen]

/-- The power map on `N` given by the exponent `x a ^ val`. -/
def fn (a : ℕ) : N →* P a where
  toFun n := x a ^ (toAdd n).val
  map_one' := by simp
  map_mul' m n := by
    simp only [toAdd_mul]
    rw [ZMod.val_add, ← pow_reduce (x_pow a), pow_add]

lemma fn_gen (a : ℕ) : fn a gen = x a := by
  show x a ^ (1 : ZMod 25).val = x a
  rw [show (1 : ZMod 25).val = 1 from rfl, pow_one]

section
variable (a : ℕ) (c d : ZMod 25) (h : d * c = 1) (h' : c * d = 1) (hc : (a : ZMod 25) = c)
include hc

lemma fn_step (n : N) : fn a (σ c d h h' n) = t a * fn a n * (t a)⁻¹ := by
  show x a ^ (c * toAdd n).val = t a * x a ^ (toAdd n).val * (t a)⁻¹
  rw [← conj_pow, t_x, ← pow_mul]
  rw [pow_reduce (x_pow a) (a * _), ZMod.val_mul, ← hc, ZMod.val_natCast, Nat.mod_mul_mod]

lemma fn_zpow (j : ℤ) (n : N) :
    fn a (((σ c d h h') ^ j) n) = t a ^ j * fn a n * (t a ^ j)⁻¹ := by
  induction j using Int.induction_on generalizing n with
  | zero => simp
  | succ j ih =>
    rw [zpow_add_one, MulAut.mul_apply, ih, fn_step a c d h h' hc]
    group
  | pred j ih =>
    rw [zpow_sub_one, MulAut.mul_apply, ih]
    have := fn_step a c d h h' hc ((σ c d h h')⁻¹ n)
    rw [MulAut.apply_inv_self] at this
    have e : fn a ((σ c d h h')⁻¹ n) = (t a)⁻¹ * fn a n * t a := by
      rw [this]; group
    rw [e]
    group

def toSD : P a →* SD (σ c d h h') :=
  homOf a (SemidirectProduct.inl gen) (SemidirectProduct.inr tgen)
    (by rw [← map_pow, gen_pow25, map_one])
    (by rw [conj_inl, ← map_pow]; congr 1
        simp [σ, gen, ← hc, ← ofAdd_nsmul])

def ofSD : SD (σ c d h h') →* P a :=
  SemidirectProduct.lift (fn a) (zpowersHom (P a) (t a)) (by
    intro g
    ext n
    simp only [zpowersHom_apply]
    exact fn_zpow a c d h h' hc _ n)

def isoSD : P a ≃* SD (σ c d h h') :=
  MonoidHom.toMulEquiv (toSD a c d h h' hc) (ofSD a c d h h' hc)
    (by
      apply hom_ext'
      · simp [toSD, ofSD, homOf_x, fn_gen]
      · simp [toSD, ofSD, homOf_t, tgen])
    (by
      apply SemidirectProduct.hom_ext
      · apply N_hom_ext
        simp [toSD, ofSD, fn_gen, homOf_x]
      · apply MonoidHom.ext_mint
        simp [toSD, ofSD, homOf_t, tgen])
end

end OMA.P273379

namespace OMA.P273379

open OMA.S_mo_273379 Multiplicative SemidirectProduct

abbrev s6 : MulAut N := σ 6 21 (by decide) (by decide)
abbrev s11 : MulAut N := σ 11 16 (by decide) (by decide)

lemma right_eq_one_of_pow {s : MulAut N} (y : SD s) (hy : y ^ 25 = 1) : y.right = 1 := by
  have h : rightHom (y ^ 25) = rightHom (1 : SD s) := by rw [hy]
  rw [map_pow, map_one, rightHom_eq_right] at h
  have h2 := congrArg toAdd h
  simp only [toAdd_pow, toAdd_one, nsmul_eq_mul, Nat.cast_ofNat] at h2
  have h3 : toAdd y.right = 0 := by omega
  simpa using congrArg ofAdd h3

lemma toAdd_s11 (n : N) : toAdd (s11 n) = 11 * toAdd n := rfl

lemma toAdd_npow (n : N) (k : ℕ) : toAdd (n ^ k) = (k : ZMod 25) * toAdd n := by
  simp [toAdd_pow, nsmul_eq_mul]

lemma no_iso (ψ : SD s6 ≃* SD s11) : False := by
  -- images of `inl` lie in `inl`
  have hinl : ∀ n : N, ψ (inl n) = inl (ψ (inl n)).left := by
    intro n
    have h25 : (ψ (inl n)) ^ 25 = 1 := by
      rw [← map_pow, ← map_pow]
      have : n ^ 25 = 1 := by
        rw [← gen_pow_val n, ← pow_mul, mul_comm, pow_mul, gen_pow25, one_pow]
      rw [this, map_one, map_one]
    have hr := right_eq_one_of_pow _ h25
    conv_lhs => rw [← inl_left_mul_inr_right (ψ (inl n)), hr, map_one, mul_one]
  set c : N := (ψ (inl gen)).left with hcdef
  have hpow : ∀ k : ℕ, ψ (inl (gen ^ k)) = inl (c ^ k) := by
    intro k
    rw [map_pow, map_pow, hinl gen, ← map_pow]
  -- the image of the generator of `ℤ`
  set w := ψ (inr tgen) with hwdef
  have hk : toAdd w.right = 1 ∨ toAdd w.right = -1 := by
    obtain ⟨y, hy⟩ := ψ.surjective (inr tgen)
    have hy' : ψ (inl y.left) * ψ (inr y.right) = inr tgen := by
      rw [← map_mul, inl_left_mul_inr_right, hy]
    have e1 : (ψ (inl y.left)).right = 1 := by rw [hinl]; rfl
    have hyr : y.right = tgen ^ (toAdd y.right) := by
      show y.right = (ofAdd (1 : ℤ)) ^ toAdd y.right
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
      rfl
    have e2 : rightHom (ψ (inl y.left) * ψ (inr y.right)) = rightHom (inr tgen : SD s11) := by
      rw [hy']
    have e1' : rightHom (ψ (inl y.left)) = 1 := e1
    rw [map_mul, e1', one_mul, hyr, map_zpow, map_zpow, ← hwdef, map_zpow, rightHom_inr] at e2
    have e3 := congrArg toAdd e2
    simp only [toAdd_zpow, tgen, toAdd_ofAdd, smul_eq_mul] at e3
    change toAdd y.right * toAdd w.right = 1 at e3
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' e3 with h | h
    · exact Or.inl h.2
    · exact Or.inr h.2
  -- transport the defining relation of `SD s6`
  have rel6 : (inr tgen : SD s6) * inl gen * (inr tgen)⁻¹ = inl (gen ^ 6) := by
    rw [conj_inl]
    congr 1
  have hrel := congrArg ψ rel6
  rw [map_mul, map_mul, map_inv, hpow 6, ← hwdef, hinl gen, ← hcdef] at hrel
  have e : w * inl c * w⁻¹ = inl ((zpowersHom (MulAut N) s11 w.right) c) := by
    calc w * inl c * w⁻¹
        = inl w.left * (inr w.right * inl c * inr w.right⁻¹) * (inl w.left)⁻¹ := by
          conv_lhs => rw [← inl_left_mul_inr_right w]
          rw [map_inv]
          group
      _ = inl w.left * inl ((zpowersHom (MulAut N) s11 w.right) c) * (inl w.left)⁻¹ := by
          rw [inl_aut]
      _ = inl ((zpowersHom (MulAut N) s11 w.right) c) := by
          rw [← map_inv, ← map_mul, ← map_mul, mul_comm w.left, mul_inv_cancel_right]
  rw [e, inl_inj, zpowersHom_apply] at hrel
  have h5 : 5 * toAdd c = 0 := by
    rcases hk with h | h
    · rw [h, zpow_one] at hrel
      have := congrArg toAdd hrel
      rw [toAdd_s11, toAdd_npow] at this
      revert this
      generalize toAdd c = z
      decide +revert
    · rw [h, zpow_neg, zpow_one] at hrel
      have := congrArg (fun n => toAdd (s11 n)) hrel
      simp only [MulAut.apply_inv_self] at this
      rw [toAdd_s11, toAdd_npow] at this
      revert this
      generalize toAdd c = z
      decide +revert
  have h1 : ψ (inl (gen ^ 5)) = 1 := by
    rw [hpow 5]
    have : c ^ 5 = 1 := by
      apply toAdd.injective
      rw [toAdd_npow, toAdd_one]
      exact_mod_cast h5
    rw [this, map_one]
  rw [map_eq_one_iff _ ψ.injective, map_eq_one_iff _ inl_injective] at h1
  revert h1
  decide

end OMA.P273379

namespace OMA.P273379

open OMA.S_mo_273379

/-- The trivial action of a group on the trivial group. -/
def trivAct (G : Type) [Group G] : MulDistribMulAction G Unit where
  smul _ _ := ()
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_mul _ _ _ := rfl
  smul_one _ := rfl

/-- The crossed module `(G, 1)` with trivial second group. -/
def triv (G : Type) [Group G] : CrossedModule where
  G := G
  H := Unit
  instAct := trivAct G
  δ := 1
  δ_smul _ _ := by simp
  peiffer _ _ := rfl

/-- Homomorphisms out of `(G, 1)` are just group homomorphisms out of `G`. -/
def homEquiv (G : Type) [Group G] (Z : CrossedModule) : Hom (triv G) Z ≃ (G →* Z.G) where
  toFun f := f.onG
  invFun f :=
    { onG := f
      onH := 1
      comm_δ := fun _ => by
        show Z.δ 1 = f 1
        simp
      comm_smul := fun _ _ => by simp }
  left_inv f := by
    cases f with
    | mk onG onH comm_δ comm_smul =>
      have : onH = 1 := by
        ext u
        cases u
        exact map_one onH
      subst this
      rfl
  right_inv f := rfl

lemma fp (a : ℕ) : IsFinitelyPresented (triv (P a)) :=
  ⟨(inferInstance : Group.IsFinitelyPresented (P a)),
    (inferInstance : Group.IsFinitelyPresented Unit)⟩

lemma counts (Z : CrossedModule) (hZ : IsFinite Z) :
    Nat.card (Hom (triv (P 6)) Z) = Nat.card (Hom (triv (P 11)) Z) := by
  have : Finite Z.G := hZ.1
  rw [Nat.card_congr (homEquiv (P 6) Z), Nat.card_congr (homEquiv (P 11) Z)]
  exact card_eq Z.G

end OMA.P273379

open OMA.P273379 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273379.main) := by
  intro h
  obtain ⟨e⟩ := h (triv (P 6)) (triv (P 11)) (fp 6) (fp 11) counts
  have e' : P 6 ≃* P 11 := e.onG
  exact no_iso (((isoSD 6 6 21 (by decide) (by decide) rfl).symm.trans e').trans
    (isoSD 11 11 16 (by decide) (by decide) rfl))
