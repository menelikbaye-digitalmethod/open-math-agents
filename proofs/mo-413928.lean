import OMAStatements.S_mo_413928
import Mathlib

-- Problem: rank of an abelian 2-group that is indecomposable under a group of order 2
-- (MathOverflow 413928).
-- Upstream: statements/mo-413928.lean (declaration OMA.S_mo_413928.main)
-- Credit: @marcusbuffett
-- Answer (source page): the rank is unbounded. Take G = (Z/4)^n with basis e_0, ..., e_{n-1}
-- and the involution sigma e_i = e_i + 2 e_{i+1} (sigma e_{n-1} = e_{n-1}), so A = <sigma> has
-- order 2 and rank G = n. If G = H x K with H, K sigma-invariant and H nonzero, then by
-- induction on i the subgroup H contains a nonzero vector supported on indices >= i; the
-- step uses tau = sigma - 1 = 2 * shift and the complement K exactly as in the answer. For
-- i = n - 1 this gives 2 e_{n-1} in H. The same holds for K, contradicting H meet K = 0.

namespace OMA.P413928

open OMA.S_mo_413928

section Construction

variable {n : ℕ}

/-- Shift of coordinates: `(sh v) j = v (j - 1)` for `j ≥ 1`, and `0` at `j = 0`. -/
def sh (v : Fin n → ZMod 4) : Fin n → ZMod 4 :=
  fun j => if h : 0 < j.val then v ⟨j.val - 1, by omega⟩ else 0

/-- `τ = σ - 1`, where `σ e_i = e_i + 2 e_{i+1}`. -/
def tau (v : Fin n → ZMod 4) : Fin n → ZMod 4 := fun j => 2 * sh v j

lemma tau_add (v w : Fin n → ZMod 4) : tau (v + w) = tau v + tau w := by
  funext j; simp only [tau, sh, Pi.add_apply]; split_ifs <;> ring

lemma tau_sub (v w : Fin n → ZMod 4) : tau (v - w) = tau v - tau w := by
  funext j; simp only [tau, sh, Pi.sub_apply]; split_ifs <;> ring

lemma tau_tau (v : Fin n → ZMod 4) : tau (tau v) = 0 := by
  funext j
  have h4 : ∀ x : ZMod 4, 2 * (2 * x) = 0 := by decide
  simp only [tau, sh, Pi.zero_apply]
  split_ifs <;> simp [h4]

lemma two_tau (v : Fin n → ZMod 4) : 2 • tau v = 0 := by
  funext j
  have h4 : ∀ x : ZMod 4, 2 • (2 * x) = 0 := by decide
  simp only [tau, Pi.smul_apply, Pi.zero_apply, h4]

/-- `σ = 1 + τ`. -/
def sig (v : Fin n → ZMod 4) : Fin n → ZMod 4 := v + tau v

lemma sig_sig (v : Fin n → ZMod 4) : sig (sig v) = v := by
  simp only [sig, tau_add, tau_tau, add_zero]
  rw [add_assoc, ← two_nsmul, two_tau, add_zero]

/-- The map `σ` as an additive automorphism. -/
def sigE : (Fin n → ZMod 4) ≃+ (Fin n → ZMod 4) where
  toFun := sig
  invFun := sig
  left_inv := sig_sig
  right_inv := sig_sig
  map_add' v w := by simp only [sig, tau_add]; abel

/-- `σ` as an additive endomorphism. -/
def sigEnd : AddMonoid.End (Fin n → ZMod 4) := (sigE (n := n)).toAddMonoidHom

lemma sigEnd_apply (v : Fin n → ZMod 4) : sigEnd v = sig v := rfl

lemma sigEnd_sq : (sigEnd (n := n)) * sigEnd = 1 := by
  ext1 v; exact sig_sig v

/-- `Multiplicative (ZMod 2)` acting through `σ`. -/
def phi : Multiplicative (ZMod 2) →* AddMonoid.End (Fin n → ZMod 4) where
  toFun a := if Multiplicative.toAdd a = 0 then 1 else sigEnd
  map_one' := by simp
  map_mul' a b := by
    induction a using Multiplicative.rec with | ofAdd a => ?_
    induction b using Multiplicative.rec with | ofAdd b => ?_
    fin_cases a <;> fin_cases b <;> simp [sigEnd_sq, ← ofAdd_add] <;> rfl

instance instDMA : DistribMulAction (Multiplicative (ZMod 2)) (Fin n → ZMod 4) :=
  DistribMulAction.compHom _ (phi (n := n))

lemma smul_def (a : Multiplicative (ZMod 2)) (v : Fin n → ZMod 4) :
    a • v = if Multiplicative.toAdd a = 0 then v else sig v := by
  change (phi (n := n) a) v = _
  by_cases h : Multiplicative.toAdd a = 0
  · simp only [phi, MonoidHom.coe_mk, OneHom.coe_mk, if_pos h]; rfl
  · simp only [phi, MonoidHom.coe_mk, OneHom.coe_mk, if_neg h]; rfl

lemma sig_single (hn : 2 ≤ n) :
    sig (Pi.single (⟨0, by omega⟩ : Fin n) (1 : ZMod 4)) ⟨1, by omega⟩ = 2 := by
  simp [sig, tau, sh]

/-- Vanishing of the coordinates of index `< i`. -/
def Zr (i : ℕ) (v : Fin n → ZMod 4) : Prop := ∀ j : Fin n, j.val < i → v j = 0

lemma Zr_mono {i i' : ℕ} (h : i ≤ i') {v : Fin n → ZMod 4} (hv : Zr i' v) : Zr i v :=
  fun j hj => hv j (by omega)

lemma Zr_tau {i : ℕ} {v : Fin n → ZMod 4} (hv : Zr i v) : Zr (i + 1) (tau v) := by
  intro j hj
  simp only [tau, sh]
  split_ifs with h
  · rw [hv _ (by simp; omega), mul_zero]
  · rw [mul_zero]

lemma Zr_two_of_tau {x : Fin n → ZMod 4} (hx : tau x = 0) : Zr (n - 1) (2 • x) := by
  intro j hj
  have := congrFun hx ⟨j.val + 1, by omega⟩
  simp only [tau, sh, Pi.zero_apply] at this
  rw [dif_pos (by simp)] at this
  simp only [Pi.smul_apply]
  have e : (⟨j.val + 1 - 1, by omega⟩ : Fin n) = j := by ext; simp
  rw [e] at this
  rw [two_nsmul, ← two_mul]; exact this

lemma half {i : ℕ} {x : Fin n → ZMod 4} (hx : 2 • x = 0) (hz : Zr i x) :
    ∃ y, 2 • y = x ∧ Zr i y := by
  refine ⟨fun j => if x j = 2 then 1 else 0, ?_, ?_⟩
  · funext j
    have h := congrFun hx j
    simp only [Pi.smul_apply, Pi.zero_apply] at h ⊢
    have key : ∀ a : ZMod 4, 2 • a = 0 → 2 • (if a = 2 then (1 : ZMod 4) else 0) = a := by
      decide
    exact key _ h
  · intro j hj
    simp only [hz j hj]; decide

lemma tau_of_two {k : Fin n → ZMod 4} (hk : 2 • k = 0) : tau k = 0 := by
  funext j
  simp only [tau, sh, Pi.zero_apply]
  split_ifs
  · have := congrFun hk ⟨j.val - 1, by omega⟩
    simp only [Pi.smul_apply, Pi.zero_apply] at this
    rw [two_nsmul, ← two_mul] at this; exact this
  · rw [mul_zero]

end Construction

/-- The last-coordinate vector `2 e_{n-1}`. -/
def uu (n : ℕ) (hn : 0 < n) : Fin n → ZMod 4 := Pi.single ⟨n - 1, by omega⟩ 2

lemma uu_ne (n : ℕ) (hn : 0 < n) : uu n hn ≠ 0 := by
  intro h
  have := congrFun h ⟨n - 1, by omega⟩
  simp [uu] at this
  exact absurd this (by decide)

lemma uu_of_Zr (n : ℕ) (hn : 0 < n) {x : Fin n → ZMod 4} (hx : x ≠ 0) (hz : Zr (n - 1) x) :
    uu n hn = x ∨ uu n hn = 2 • x := by
  set l : Fin n := ⟨n - 1, by omega⟩ with hl
  have hxe : x = Pi.single l (x l) := by
    funext j
    by_cases hj : j = l
    · subst hj; simp
    · rw [Pi.single_apply, if_neg hj]
      apply hz j
      have : j.val ≠ n - 1 := fun h => hj (Fin.ext h)
      omega
  have hc : x l ≠ 0 := by
    intro h; apply hx; rw [hxe, h]; simp
  have key : ∀ c : ZMod 4, c ≠ 0 → c = 2 ∨ 2 • c = 2 := by decide
  rcases key _ hc with h | h
  · left; rw [hxe, h]; rfl
  · right; rw [hxe, ← Pi.single_smul, h]; rfl

lemma indec (n : ℕ) (hn : 2 ≤ n) :
    IsIndecomposable (Multiplicative (ZMod 2)) (Fin n → ZMod 4) := by
  intro H K hH hK hinf hsup
  have inv : ∀ (L : AddSubgroup (Fin n → ZMod 4)), IsInvariant (Multiplicative (ZMod 2)) L →
      ∀ g ∈ L, tau g ∈ L := by
    intro L hL g hg
    have h1 := hL (Multiplicative.ofAdd 1) g hg
    rw [smul_def, if_neg (by decide)] at h1
    have : tau g = sig g - g := by simp [sig]
    rw [this]; exact L.sub_mem h1 hg
  have hHt := inv H hH
  have hKt := inv K hK
  -- every nonzero invariant factor contains `2 e_{n-1}`
  have claim : ∀ (P Q : AddSubgroup (Fin n → ZMod 4)), (∀ g ∈ P, tau g ∈ P) →
      P ⊓ Q = ⊥ → P ⊔ Q = ⊤ → P ≠ ⊥ → uu n (by omega) ∈ P := by
    intro P Q hP hPQ hPQs hne
    have step : ∀ i, i ≤ n - 1 → ∃ x ∈ P, x ≠ 0 ∧ Zr i x := by
      intro i
      induction i with
      | zero =>
        intro _
        obtain ⟨⟨x, hx⟩, hx0⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp hne
        exact ⟨x, hx, fun h => hx0 (Subtype.ext h), fun j hj => absurd hj (by omega)⟩
      | succ i ih =>
        intro hi
        obtain ⟨x, hxP, hx0, hxz⟩ := ih (by omega)
        by_contra hno
        push Not at hno
        have kill : ∀ y ∈ P, Zr (i + 1) y → y = 0 := by
          intro y hy hz; by_contra h; exact hno y hy h hz
        have htx : tau x = 0 := kill _ (hP x hxP) (Zr_tau hxz)
        have h2x : 2 • x = 0 :=
          kill _ (P.nsmul_mem hxP 2) (Zr_mono hi (Zr_two_of_tau htx))
        obtain ⟨y, hyx, hyz⟩ := half h2x hxz
        have hyt : y ∈ P ⊔ Q := by rw [hPQs]; trivial
        obtain ⟨h, hh, k, hk, hhk⟩ := AddSubgroup.mem_sup.mp hyt
        have h2k : 2 • k = 0 := by
          have hkP : 2 • k ∈ P := by
            have : 2 • k = x - 2 • h := by rw [← hyx, ← hhk, smul_add]; abel
            rw [this]; exact P.sub_mem hxP (P.nsmul_mem hh 2)
          have : 2 • k ∈ P ⊓ Q := ⟨hkP, Q.nsmul_mem hk 2⟩
          rw [hPQ] at this; exact this
        have htk := tau_of_two h2k
        have hty : tau y ∈ P := by
          rw [← hhk, tau_add, htk, add_zero]; exact hP h hh
        have hty0 : tau y = 0 := kill _ hty (Zr_tau hyz)
        have hz := Zr_two_of_tau hty0
        rw [hyx] at hz
        exact hx0 (kill _ hxP (Zr_mono hi hz))
    obtain ⟨x, hxP, hx0, hxz⟩ := step (n - 1) le_rfl
    rcases uu_of_Zr n (by omega) hx0 hxz with h | h
    · rw [h]; exact hxP
    · rw [h]; exact P.nsmul_mem hxP 2
  by_contra hcon
  push Not at hcon
  have h1 := claim H K hHt hinf hsup hcon.1
  have h2 := claim K H hKt (by rw [inf_comm]; exact hinf) (by rw [sup_comm]; exact hsup) hcon.2
  have : uu n (by omega) ∈ H ⊓ K := ⟨h1, h2⟩
  rw [hinf] at this
  exact uu_ne n (by omega) this

/-- Reduction modulo `2`, coordinatewise. -/
def red (n : ℕ) : (Fin n → ZMod 4) →+ (Fin n → ZMod 2) where
  toFun v j := ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) (v j)
  map_zero' := by funext j; simp
  map_add' v w := by funext j; simp

lemma red_surj (n : ℕ) : Function.Surjective (red n) := by
  have key : ∀ b : ZMod 2, ∃ a : ZMod 4, ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) a = b := by
    decide
  intro w
  choose f hf using key
  exact ⟨fun j => f (w j), funext fun j => hf (w j)⟩

lemma red_ker (n : ℕ) : (red n).ker = (nsmulAddMonoidHom 2 : (Fin n → ZMod 4) →+ _).range := by
  ext v
  simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
  constructor
  · intro hv
    refine ⟨fun j => if v j = 2 then 1 else 0, ?_⟩
    funext j
    have h := congrFun hv j
    change ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) (v j) = 0 at h
    simp only [Pi.smul_apply]
    have key : ∀ a : ZMod 4, ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) a = 0 →
        2 • (if a = 2 then (1 : ZMod 4) else 0) = a := by decide
    exact key _ h
  · rintro ⟨w, rfl⟩
    funext j
    change ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) (2 • w j) = 0
    have key : ∀ a : ZMod 4, ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) (2 • a) = 0 := by
      decide
    exact key _

lemma rank_eq (n : ℕ) : rank (Fin n → ZMod 4) = n := by
  unfold rank
  rw [← red_ker n, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _
    (red_surj n)).toEquiv, Nat.card_fun]
  simp [Nat.card_eq_fintype_card, ZMod.card]

end OMA.P413928

open OMA.P413928 OMA.S_mo_413928 in
theorem OMA.solution : type_of% @OMA.S_mo_413928.main := by
  rintro ⟨N, hN⟩
  have hfaith : FaithfulSMul (Multiplicative (ZMod 2)) (Fin (N + 2) → ZMod 4) := by
    constructor
    intro a b hab
    have h := hab (Pi.single (M := fun _ => ZMod 4) (⟨0, by omega⟩ : Fin (N + 2)) 1)
    have h1 := congrFun h ⟨1, by omega⟩
    have hs := sig_single (n := N + 2) (by omega)
    have h0 : (Pi.single (M := fun _ => ZMod 4) (⟨0, by omega⟩ : Fin (N + 2)) 1) ⟨1, by omega⟩ = 0 := by
      simp
    have h20 : (2 : ZMod 4) ≠ 0 := by decide
    induction a using Multiplicative.rec with | ofAdd a => ?_
    induction b using Multiplicative.rec with | ofAdd b => ?_
    simp only [smul_def, toAdd_ofAdd] at h1
    fin_cases a <;> fin_cases b
    · rfl
    · simp only [Fin.zero_eta, Fin.isValue, if_pos rfl, Fin.mk_one, one_ne_zero,
        if_false, h0, hs] at h1
      exact absurd h1.symm h20
    · simp only [Fin.zero_eta, Fin.isValue, if_pos rfl, Fin.mk_one, one_ne_zero,
        if_false, h0, hs] at h1
      exact absurd h1 h20
    · rfl
  have h2grp : ∀ g : Fin (N + 2) → ZMod 4, ∃ k : ℕ, 2 ^ k • g = 0 := by
    intro g
    refine ⟨2, funext fun j => ?_⟩
    have key : ∀ a : ZMod 4, 2 ^ 2 • a = 0 := by decide
    exact key (g j)
  have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    simp [Nat.card_eq_fintype_card, ZMod.card]
  have := hN (Fin (N + 2) → ZMod 4) (Multiplicative (ZMod 2)) h2grp inferInstance hcard
    (indec (N + 2) (by omega))
  rw [rank_eq] at this
  omega

