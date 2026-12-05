import OMAReductions.R_Kaplansky_idempotent_conjecture_R2_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `Kaplansky.idempotent_conjecture.R2.H2.R1.H1` (Zalesskii's Trace Theorem, 1972)

We prove both halves of the bridge:
1. **Zalesskii's characteristic-`p` trace theorem**: writing `p = m + 1` and expanding
   `a = a ^ p = ∑_{w : Fin p → S} single (wordProd w) (wordProd (a.coeff ∘ w))`,
   we split the sum for `a.coeff 1 = (a ^ p).coeff 1` into constant and non-constant words:
   - Constant words `w = fun _ => g` have product `g ^ p`; by `Monoid.IsTorsionFree G`,
     `g ^ p = 1 ↔ g = 1`, yielding total contribution `(a.coeff 1) ^ p`.
   - Non-constant words are preserved by cyclic rotation `σ`, which conjugates `wordProd w` in `G`
     (preserving `wordProd w = 1`) and preserves the commutative coefficient product in `K`.
     Because `p` is prime, every non-constant word has a `σ`-orbit of exact size `p`, contributing
     `p • F w = 0` in characteristic `p`; strong induction on cardinality shows the entire
     non-constant sum vanishes.
2. **Support `≤ 1` discharge**: if `a.coeff.support = ∅`, `a = 0`; if `a.coeff.support = {g}`,
   then `a = single g c` (`c ≠ 0`), and `a * a = a` forces `g * g = g` (hence `g = 1`) and
   `c * c = c` (hence `c = 1`), giving `a = 1`.
-/

private def wordProd {M : Type} [Monoid M] : ∀ n : ℕ, (Fin n → M) → M
  | 0, _ => 1
  | n + 1, w => wordProd n (fun i => w i.castSucc) * w (Fin.last n)

private lemma wordProd_const {M : Type} [Monoid M] (x : M) (n : ℕ) :
    wordProd n (fun _ : Fin n => x) = x ^ n := by
  induction n with
  | zero => exact (pow_zero x).symm
  | succ n ih =>
    change wordProd n (fun _ : Fin n => x) * x = x ^ (n + 1)
    rw [ih, pow_succ]

private lemma wordProd_succ_left {M : Type} [Monoid M] (n : ℕ) (w : Fin (n + 1) → M) :
    wordProd (n + 1) w = w 0 * wordProd n (fun i => w i.succ) := by
  induction n with
  | zero =>
    change 1 * w 0 = w 0 * 1
    rw [one_mul, mul_one]
  | succ n ih =>
    change wordProd (n + 1) (fun i => w i.castSucc) * w (Fin.last (n + 1)) =
      w 0 * (wordProd n (fun i => w i.castSucc.succ) * w (Fin.last n).succ)
    rw [ih (fun i => w i.castSucc), mul_assoc]
    have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := Fin.ext rfl
    have hlast : Fin.last (n + 1) = (Fin.last n).succ := Fin.ext rfl
    have hmid : (fun i : Fin n => w i.succ.castSucc) = (fun i : Fin n => w i.castSucc.succ) := by
      funext i
      congr 1
    rw [h0, hlast, hmid]

private lemma pow_eq_sum_piFinset {K G : Type} [Semiring K] [Monoid G] [DecidableEq G]
    (a : MonoidAlgebra K G) (n : ℕ) :
    a ^ n = ∑ w ∈ Fintype.piFinset (fun _ : Fin n => a.coeff.support),
      MonoidAlgebra.single (wordProd n w) (wordProd n (fun i => a.coeff (w i))) := by
  let S : Finset G := a.coeff.support
  induction n with
  | zero =>
    have hpi : Fintype.piFinset (fun _ : Fin 0 => S) = {Fin.elim0} := by
      ext w
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro _
        funext i
        exact Fin.elim0 i
      · intro _ i
        exact Fin.elim0 i
    rw [pow_zero, hpi, Finset.sum_singleton]
    exact MonoidAlgebra.one_def
  | succ n ih =>
    have ha_sum : a = ∑ g ∈ S, MonoidAlgebra.single g (a.coeff g) :=
      a.sum_coeff_single.symm
    rw [pow_succ, ih]
    conv_lhs => arg 2; rw [ha_sum]
    rw [Finset.sum_mul]
    have hprod : (∑ w ∈ Fintype.piFinset (fun _ : Fin n => S),
        MonoidAlgebra.single (wordProd n w) (wordProd n (fun i => a.coeff (w i))) *
        ∑ g ∈ S, MonoidAlgebra.single g (a.coeff g)) =
        ∑ p ∈ Fintype.piFinset (fun _ : Fin n => S) ×ˢ S,
          MonoidAlgebra.single (wordProd n p.1 * p.2)
            (wordProd n (fun i => a.coeff (p.1 i)) * a.coeff p.2) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      exact MonoidAlgebra.single_mul_single _ _ _ _
    rw [hprod]
    let snocPair : (Fin n → G) × G → (Fin (n + 1) → G) := fun p => Fin.snoc p.1 p.2
    have hsnoc_inj : Function.Injective snocPair := by
      intro p q hpq
      have h1 : p.1 = q.1 := by
        funext i
        have hi := congrFun hpq i.castSucc
        simpa only [snocPair, Fin.snoc_castSucc] using hi
      have h2 : p.2 = q.2 := by
        have hl := congrFun hpq (Fin.last n)
        simpa only [snocPair, Fin.snoc_last] using hl
      exact Prod.ext h1 h2
    have himg : (Fintype.piFinset (fun _ : Fin n => S) ×ˢ S).image snocPair =
        Fintype.piFinset (fun _ : Fin (n + 1) => S) := by
      ext w
      rw [Finset.mem_image, Fintype.mem_piFinset]
      constructor
      · rintro ⟨⟨v, g⟩, hmem, rfl⟩ i
        rw [Finset.mem_product, Fintype.mem_piFinset] at hmem
        by_cases hi : i.val < n
        · have heq : i = (⟨i.val, hi⟩ : Fin n).castSucc := Fin.ext rfl
          rw [heq]
          dsimp only [snocPair]
          rw [Fin.snoc_castSucc]
          exact hmem.1 ⟨i.val, hi⟩
        · have heq : i = Fin.last n := Fin.ext (by have := i.isLt; dsimp only [Fin.last]; omega)
          rw [heq]
          dsimp only [snocPair]
          rw [Fin.snoc_last]
          exact hmem.2
      · intro hw
        refine ⟨(fun i => w i.castSucc, w (Fin.last n)), ?_, ?_⟩
        · rw [Finset.mem_product, Fintype.mem_piFinset]
          exact ⟨fun i => hw i.castSucc, hw (Fin.last n)⟩
        · funext i
          dsimp only [snocPair]
          by_cases hi : i.val < n
          · have heq : i = (⟨i.val, hi⟩ : Fin n).castSucc := Fin.ext rfl
            rw [heq, Fin.snoc_castSucc]
          · have heq : i = Fin.last n := Fin.ext (by have := i.isLt; dsimp only [Fin.last]; omega)
            rw [heq, Fin.snoc_last]
    rw [← himg, Finset.sum_image (fun x _ y _ h => hsnoc_inj h)]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hwG : wordProd (n + 1) (snocPair p) = wordProd n p.1 * p.2 := by
      dsimp only [wordProd, snocPair]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hwK : wordProd (n + 1) (fun i => a.coeff (snocPair p i)) =
        wordProd n (fun i => a.coeff (p.1 i)) * a.coeff p.2 := by
      dsimp only [wordProd, snocPair]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hwG, hwK]

private lemma sum_eq_zero_of_orbit_invariant {K α : Type} [Field K] [DecidableEq α]
    {p : ℕ} [CharP K p] (hp : p.Prime)
    (σ : α → α) (hσ_inj : Function.Injective σ) (hσ_pow : ∀ x : α, σ^[p] x = x)
    (F : α → K) (hF : ∀ x : α, F (σ x) = F x)
    (T : Finset α) (hT_inv : ∀ x ∈ T, σ x ∈ T)
    (hT_free : ∀ x ∈ T, σ x ≠ x) :
    ∑ x ∈ T, F x = 0 := by
  have hσ_iter_mem : ∀ {U : Finset α}, (∀ x ∈ U, σ x ∈ U) →
      ∀ (k : ℕ) {x : α}, x ∈ U → σ^[k] x ∈ U := by
    intro U hU k
    induction k with
    | zero => intro x hx; exact hx
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply']
      exact hU _ (ih hx)
  have hF_iter : ∀ (k : ℕ) (x : α), F (σ^[k] x) = F x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', hF, ih]
  have hσ_mul : ∀ (d u : ℕ) (x : α), σ^[d] x = x → σ^[u * d] x = x := by
    intro d u x hx
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hx]
  have horb_inj : ∀ x : α, σ x ≠ x → Function.Injective (fun k : Fin p => σ^[k.val] x) := by
    intro x hx k₁ k₂ hk
    dsimp only at hk
    by_contra hne
    have hlt_or : k₁.val < k₂.val ∨ k₂.val < k₁.val := by
      have : k₁.val ≠ k₂.val := fun h => hne (Fin.ext h)
      omega
    have hfix_pos : ∃ d : ℕ, 0 < d ∧ d < p ∧ σ^[d] x = x := by
      rcases hlt_or with hlt | hlt
      · refine ⟨k₂.val - k₁.val, by omega, by omega, ?_⟩
        have hadd : k₁.val + (k₂.val - k₁.val) = k₂.val := by omega
        have heq : σ^[k₁.val] (σ^[k₂.val - k₁.val] x) = σ^[k₁.val] x := by
          rw [← Function.iterate_add_apply, hadd, hk]
        exact (hσ_inj.iterate k₁.val) heq
      · refine ⟨k₁.val - k₂.val, by omega, by omega, ?_⟩
        have hadd : k₂.val + (k₁.val - k₂.val) = k₁.val := by omega
        have heq : σ^[k₂.val] (σ^[k₁.val - k₂.val] x) = σ^[k₂.val] x := by
          rw [← Function.iterate_add_apply, hadd, hk.symm]
        exact (hσ_inj.iterate k₂.val) heq
    obtain ⟨d, hd0, hdp, hfix_d⟩ := hfix_pos
    have hcop : Nat.Coprime d p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd0 hdp)).symm
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let u : ℕ := ((d : ZMod p)⁻¹).val
    have hud_mod : (u * d) % p = 1 := by
      have hz : ((u * d : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
        rw [Nat.cast_mul, Nat.cast_one]
        have hu_coe : (u : ZMod p) = (d : ZMod p)⁻¹ := ZMod.natCast_zmod_val _
        rw [hu_coe, mul_comm]
        exact ZMod.coe_mul_inv_eq_one d hcop
      have hmodeq : u * d ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff (u * d) 1 p).mp hz
      change (u * d) % p = 1 % p at hmodeq
      rw [Nat.mod_eq_of_lt hp.one_lt] at hmodeq
      exact hmodeq
    have hdiv : u * d = p * (u * d / p) + 1 := by
      rw [← hud_mod, Nat.div_add_mod]
    have hfix1 : σ x = x := by
      have h1 : σ^[u * d] x = x := hσ_mul d u x hfix_d
      rw [hdiv, add_comm, Function.iterate_add_apply] at h1
      have hpq : σ^[p * (u * d / p)] x = x := by
        rw [mul_comm]
        exact hσ_mul p (u * d / p) x (hσ_pow x)
      rw [hpq] at h1
      rw [Function.iterate_one] at h1
      exact h1
    exact hx hfix1
  suffices ∀ (n : ℕ) (U : Finset α), U.card = n → (∀ x ∈ U, σ x ∈ U) → (∀ x ∈ U, σ x ≠ x) →
      ∑ x ∈ U, F x = 0 from this T.card T rfl hT_inv hT_free
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T hcard hT_inv hT_free
    rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀T⟩
    · simp
    · let O : Finset α := (Finset.univ : Finset (Fin p)).image (fun k => σ^[k.val] x₀)
      have hO_sub : O ⊆ T := by
        intro y hy
        simp only [O, Finset.mem_image] at hy
        obtain ⟨k, _, rfl⟩ := hy
        exact hσ_iter_mem hT_inv k.val hx₀T
      have hO_card : O.card = p := by
        dsimp only [O]
        rw [Finset.card_image_of_injective _ (horb_inj x₀ (hT_free x₀ hx₀T)), Finset.card_fin]
      have hO_sum : ∑ y ∈ O, F y = 0 := by
        have hconst : ∑ y ∈ O, F y = ∑ _y ∈ O, F x₀ := by
          refine Finset.sum_congr rfl fun y hy => ?_
          simp only [O, Finset.mem_image] at hy
          obtain ⟨k, _, rfl⟩ := hy
          exact hF_iter k.val x₀
        rw [hconst, Finset.sum_const, hO_card, nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul]
      have hO_inv : ∀ y ∈ O, σ y ∈ O := by
        intro y hy
        simp only [O, Finset.mem_image] at hy ⊢
        obtain ⟨k, _, rfl⟩ := hy
        by_cases hk : k.val + 1 < p
        · refine ⟨⟨k.val + 1, hk⟩, Finset.mem_univ _, ?_⟩
          rw [Function.iterate_succ_apply']
        · refine ⟨⟨0, hp.pos⟩, Finset.mem_univ _, ?_⟩
          have hkeq : k.val.succ = p := by omega
          change σ^[0] x₀ = σ (σ^[k.val] x₀)
          rw [Function.iterate_zero_apply, ← Function.iterate_succ_apply' σ k.val x₀, hkeq,
            hσ_pow x₀]
      have hrem_inv : ∀ y ∈ T \ O, σ y ∈ T \ O := by
        intro y hy
        rw [Finset.mem_sdiff] at hy ⊢
        refine ⟨hT_inv y hy.1, fun hσyO => hy.2 ?_⟩
        simp only [O, Finset.mem_image] at hσyO
        obtain ⟨k, _, hk⟩ := hσyO
        have hprev : σ^[p - 1] (σ y) = y := by
          rw [← Function.iterate_succ_apply]
          have hp_pos : 0 < p := hp.pos
          have hp1 : (p - 1).succ = p := by omega
          rw [hp1, hσ_pow y]
        rw [← hprev, ← hk]
        exact hσ_iter_mem hO_inv (p - 1) (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
      have hrem_card : (T \ O).card < n := by
        have hs : (T \ O).card + O.card = T.card := Finset.card_sdiff_add_card_eq_card hO_sub
        have hp_pos : 0 < p := hp.pos
        omega
      have hrem_free : ∀ y ∈ T \ O, σ y ≠ y := fun y hy => hT_free y (Finset.mem_sdiff.mp hy).1
      have hrem_sum : ∑ y ∈ T \ O, F y = 0 := ih (T \ O).card hrem_card (T \ O) rfl hrem_inv hrem_free
      have hsplit : ∑ y ∈ T, F y = (∑ y ∈ T \ O, F y) + ∑ y ∈ O, F y :=
        (Finset.sum_sdiff hO_sub).symm
      rw [hsplit, hrem_sum, hO_sum, add_zero]

theorem OMA.solution : OMA.R_Kaplansky_idempotent_conjecture_R2_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro p K _ _ G _ hp htf a ha
    classical
    obtain ⟨m, hm⟩ : ∃ m : ℕ, p = m + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
    have hapow : a ^ (m + 1) = a := ha.pow_succ_eq m
    have hcoeff1 : a.coeff 1 = (a ^ (m + 1)).coeff 1 := by rw [hapow]
    let S : Finset G := a.coeff.support
    let W : Finset (Fin (m + 1) → G) := Fintype.piFinset (fun _ : Fin (m + 1) => S)
    let F : (Fin (m + 1) → G) → K := fun w =>
      if wordProd (m + 1) w = 1 then wordProd (m + 1) (fun i => a.coeff (w i)) else 0
    have hsum_all : (a ^ (m + 1)).coeff 1 = ∑ w ∈ W, F w := by
      rw [pow_eq_sum_piFinset a (m + 1), MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    let Wc : Finset (Fin (m + 1) → G) := W.filter (fun w => ∀ i : Fin (m + 1), w i = w 0)
    let Wnc : Finset (Fin (m + 1) → G) := W.filter (fun w => ¬ ∀ i : Fin (m + 1), w i = w 0)
    have hsplit : ∑ w ∈ Wc, F w + ∑ w ∈ Wnc, F w = ∑ w ∈ W, F w :=
      Finset.sum_filter_add_sum_filter_not W (fun w => ∀ i : Fin (m + 1), w i = w 0) F
    have hWc_sum : ∑ w ∈ Wc, F w = (a.coeff 1) ^ (m + 1) := by
      let w₁ : Fin (m + 1) → G := fun _ => 1
      have hzero_other : ∀ w ∈ Wc, w ≠ w₁ → F w = 0 := by
        intro w hw hne
        simp only [Wc, Finset.mem_filter] at hw
        have hw_const : w = fun _ => w 0 := funext hw.2
        have hg_ne1 : w 0 ≠ 1 := by
          intro h1
          apply hne
          rw [hw_const]
          funext _
          exact h1
        have hwp_ne1 : wordProd (m + 1) w ≠ 1 := by
          rw [hw_const, wordProd_const]
          intro hpow1
          have hfin : IsOfFinOrder (w 0) :=
            isOfFinOrder_iff_pow_eq_one.mpr ⟨m + 1, Nat.succ_pos m, hpow1⟩
          exact hg_ne1 (htf.eq_one_of_isOfFinOrder hfin)
        dsimp only [F]
        exact if_neg hwp_ne1
      by_cases h1S : (1 : G) ∈ S
      · have hw₁_mem : w₁ ∈ Wc := by
          simp only [Wc, W, Finset.mem_filter, Fintype.mem_piFinset]
          exact ⟨fun _ => h1S, fun _ => rfl⟩
        rw [Finset.sum_eq_single w₁ (fun w hw hne => hzero_other w hw hne)
          (fun hnot => False.elim (hnot hw₁_mem))]
        dsimp only [F, w₁]
        rw [wordProd_const, one_pow, if_pos rfl, wordProd_const]
      · have hall0 : ∀ w ∈ Wc, F w = 0 := by
          intro w hw
          have hne : w ≠ w₁ := by
            intro heq
            rw [heq] at hw
            simp only [Wc, W, Finset.mem_filter, Fintype.mem_piFinset] at hw
            exact h1S (hw.1 0)
          exact hzero_other w hw hne
        rw [Finset.sum_eq_zero hall0]
        have ha1 : a.coeff 1 = 0 := Finsupp.notMem_support_iff.mp h1S
        rw [ha1, zero_pow (Nat.succ_ne_zero m)]
    let rot : Fin (m + 1) → Fin (m + 1) :=
      fun i => ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
    let σ : (Fin (m + 1) → G) → (Fin (m + 1) → G) := fun w i => w (rot i)
    have hrot_iter : ∀ (k : ℕ) (i : Fin (m + 1)),
        rot^[k] i = ⟨(i.val + k) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ := by
      intro k
      induction k with
      | zero =>
        intro i
        apply Fin.ext
        simpa only [Function.iterate_zero_apply, add_zero] using (Nat.mod_eq_of_lt i.isLt).symm
      | succ k ih =>
        intro i
        rw [Function.iterate_succ_apply', ih i]
        apply Fin.ext
        dsimp only [rot]
        have hmod : ((i.val + k) % (m + 1) + 1) % (m + 1) = (i.val + (k + 1)) % (m + 1) := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        exact hmod
    have hσ_iter : ∀ (k : ℕ) (w : Fin (m + 1) → G) (i : Fin (m + 1)),
        (σ^[k] w) i = w (rot^[k] i) := by
      intro k
      induction k with
      | zero => intro w i; rfl
      | succ k ih =>
        intro w i
        rw [Function.iterate_succ_apply']
        dsimp only [σ]
        rw [ih w (rot i), ← Function.iterate_succ_apply]
    have hσ_pow : ∀ w : Fin (m + 1) → G, σ^[p] w = w := by
      intro w
      funext i
      rw [hσ_iter, hrot_iter, hm]
      congr 1
      apply Fin.ext
      have hmod : (i.val + (m + 1)) % (m + 1) = i.val := by
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      exact hmod
    have hrot_surj : Function.Surjective rot := by
      intro j
      refine ⟨⟨(j.val + m) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩, ?_⟩
      apply Fin.ext
      dsimp only [rot]
      have hmod : ((j.val + m) % (m + 1) + 1) % (m + 1) = j.val := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, Nat.add_mod_right,
          Nat.mod_eq_of_lt j.isLt]
      exact hmod
    have hσ_inj : Function.Injective σ := by
      intro w₁ w₂ h
      funext j
      obtain ⟨i, rfl⟩ := hrot_surj j
      exact congrFun h i
    have hF_inv : ∀ w : Fin (m + 1) → G, F (σ w) = F w := by
      intro w
      have hrot_cast : ∀ i : Fin m, rot i.castSucc = i.succ := by
        intro i
        apply Fin.ext
        change (i.val + 1) % (m + 1) = i.val + 1
        exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)
      have hrot_last : rot (Fin.last m) = 0 := by
        apply Fin.ext
        dsimp only [rot]
        exact Nat.mod_self (m + 1)
      have hσG : wordProd (m + 1) (σ w) = (w 0)⁻¹ * wordProd (m + 1) w * w 0 := by
        have hlhs : wordProd (m + 1) (σ w) = wordProd m (fun i => w i.succ) * w 0 := by
          change wordProd m (fun i => w (rot i.castSucc)) * w (rot (Fin.last m)) = _
          simp only [hrot_cast, hrot_last]
        rw [hlhs, wordProd_succ_left, inv_mul_cancel_left]
      have hiff : wordProd (m + 1) (σ w) = 1 ↔ wordProd (m + 1) w = 1 := by
        rw [hσG]
        constructor
        · intro h
          calc wordProd (m + 1) w
              = w 0 * ((w 0)⁻¹ * wordProd (m + 1) w * w 0) * (w 0)⁻¹ := by
                rw [mul_assoc, mul_inv_cancel_right, ← mul_assoc, mul_inv_cancel, one_mul]
            _ = w 0 * 1 * (w 0)⁻¹ := by rw [h]
            _ = 1 := by rw [mul_one, mul_inv_cancel]
        · intro h
          rw [h, mul_one, inv_mul_cancel]
      have hσK : wordProd (m + 1) (fun i => a.coeff (σ w i)) =
          wordProd (m + 1) (fun i => a.coeff (w i)) := by
        have hlhs : wordProd (m + 1) (fun i => a.coeff (σ w i)) =
            wordProd m (fun i => a.coeff (w i.succ)) * a.coeff (w 0) := by
          change wordProd m (fun i => a.coeff (w (rot i.castSucc))) *
            a.coeff (w (rot (Fin.last m))) = _
          simp only [hrot_cast, hrot_last]
        rw [hlhs, mul_comm]
        exact (wordProd_succ_left m (fun i => a.coeff (w i))).symm
      dsimp only [F]
      by_cases hw1 : wordProd (m + 1) w = 1
      · rw [if_pos (hiff.mpr hw1), if_pos hw1, hσK]
      · rw [if_neg (mt hiff.mp hw1), if_neg hw1]
    have hWnc_inv : ∀ w ∈ Wnc, σ w ∈ Wnc := by
      intro w hw
      simp only [Wnc, W, Finset.mem_filter, Fintype.mem_piFinset] at hw ⊢
      refine ⟨fun i => hw.1 (rot i), fun hconst => hw.2 fun i => ?_⟩
      obtain ⟨j, rfl⟩ := hrot_surj i
      obtain ⟨j₀, hj₀⟩ := hrot_surj 0
      have h1 : w (rot j) = w (rot 0) := hconst j
      have h2 : w (rot j₀) = w (rot 0) := hconst j₀
      rw [hj₀] at h2
      rw [h1, ← h2]
    have hWnc_free : ∀ w ∈ Wnc, σ w ≠ w := by
      intro w hw hfix
      simp only [Wnc, Finset.mem_filter] at hw
      apply hw.2
      intro i
      have hfixk : ∀ k : ℕ, σ^[k] w = w := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]
      have hi := congrFun (hfixk i.val) 0
      rw [hσ_iter, hrot_iter] at hi
      have hidx : (⟨((0 : Fin (m + 1)).val + i.val) % (m + 1),
          Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) = i := by
        apply Fin.ext
        simpa only [Fin.val_zero, zero_add] using Nat.mod_eq_of_lt i.isLt
      rwa [hidx] at hi
    have hWnc_sum : ∑ w ∈ Wnc, F w = 0 :=
      sum_eq_zero_of_orbit_invariant hp σ hσ_inj hσ_pow F hF_inv Wnc hWnc_inv hWnc_free
    calc (a.coeff 1) ^ p
        = (a.coeff 1) ^ (m + 1) := by rw [hm]
      _ = ∑ w ∈ Wc, F w + ∑ w ∈ Wnc, F w := by rw [hWc_sum, hWnc_sum, add_zero]
      _ = ∑ w ∈ W, F w := hsplit
      _ = (a ^ (m + 1)).coeff 1 := hsum_all.symm
      _ = a.coeff 1 := hcoeff1.symm
  · intro K _ G _ a ha hcard
    rcases (by omega : a.coeff.support.card = 0 ∨ a.coeff.support.card = 1) with h0 | h1
    · left
      rw [Finset.card_eq_zero, Finsupp.support_eq_empty] at h0
      exact MonoidAlgebra.coeff_eq_zero.mp h0
    · right
      obtain ⟨g, hg⟩ := Finset.card_eq_one.mp h1
      have hg_mem : g ∈ a.coeff.support := by rw [hg]; exact Finset.mem_singleton_self g
      have hc_ne : a.coeff g ≠ 0 := Finsupp.mem_support_iff.mp hg_mem
      have ha_single : a = MonoidAlgebra.single g (a.coeff g) := by
        conv_lhs => rw [← a.sum_coeff_single]
        rw [Finsupp.sum, hg, Finset.sum_singleton]
      have hsq : MonoidAlgebra.single (g * g) (a.coeff g * a.coeff g) =
          MonoidAlgebra.single g (a.coeff g) := by
        rw [← MonoidAlgebra.single_mul_single, ← ha_single]
        exact ha
      have hcc_ne : a.coeff g * a.coeff g ≠ 0 := mul_ne_zero hc_ne hc_ne
      have hinj := (MonoidAlgebra.single_inj).mp hsq
      rcases hinj with ⟨hgg, hcc⟩ | ⟨h0', _⟩
      · have hg1 : g = 1 := mul_left_cancel (hgg.trans (mul_one g).symm)
        have hc1 : a.coeff g = 1 := mul_left_cancel₀ hc_ne (hcc.trans (mul_one (a.coeff g)).symm)
        rw [ha_single, hc1, hg1, ← MonoidAlgebra.one_def]
      · exact False.elim (hcc_ne h0')
