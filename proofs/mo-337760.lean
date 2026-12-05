import OMAStatements.S_mo_337760
import Mathlib

/-!
MathOverflow 337760, following Ruzsa (arXiv 1601.04146) and Haight (1973).
A set of the form A = {phi(x), x + phi(x)} has A - A = everything; phi is built over a
product of primes so that every k-fold sum has a vanishing coordinate or lies in a small
set from the previous level. The resulting small modulus is lifted to the integers and
raised to powers in base 2n+1, which reaches every large cyclic group.
-/


open Finset

namespace Ruzsa

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def sumOf {H : Type*} [AddCommMonoid H] {k : ℕ} (φ : H → H) (x : Fin k → H) (b : Fin k → Bool) : H :=
  ∑ l, (φ (x l) + if b l then x l else 0)

def T {H : Type*} [AddCommMonoid H] [Fintype H] [DecidableEq H] (k m : ℕ) (φ : H → H) : Finset H :=
  ((univ : Finset ((Fin k → H) × (Fin k → Bool))).filter
    (fun xb => (univ.image xb.1).card ≤ m)).image (fun xb => sumOf φ xb.1 xb.2)

/-- transport along an additive equivalence -/
lemma card_T_transport {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (e : H ≃+ G) (ψ : G → G) (k m : ℕ) :
    (T k m (fun h => e.symm (ψ (e h)))).card ≤ (T k m ψ).card := by
  have : T k m (fun h => e.symm (ψ (e h))) ⊆ (T k m ψ).image e.symm := by
    intro s hs
    simp only [T, mem_image, mem_filter, mem_univ, true_and] at hs ⊢
    obtain ⟨⟨x, b⟩, hl, rfl⟩ := hs
    refine ⟨sumOf ψ (fun l => e (x l)) b, ⟨⟨fun l => e (x l), b⟩, ?_, rfl⟩, ?_⟩
    · have : univ.image (fun l => e (x l)) = (univ.image x).image e := by
        rw [image_image]; rfl
      simp only at hl ⊢
      rw [this, card_image_of_injective _ e.injective]; exact hl
    · simp only [sumOf, map_sum, map_add]
      congr 1; ext l
      split_ifs <;> simp
  exact (card_le_card this).trans card_image_le


section step
variable (k : ℕ)

def wcnt (t : Fin k → G × Bool) (y : G) : ℕ := (univ.filter (fun l => (t l).1 = y)).card
def vcnt (t : Fin k → G × Bool) (y : G) : ℕ := (univ.filter (fun l => t l = (y, true))).card

noncomputable def coef (p : ℕ) (t : Fin k → G × Bool) (y : G) : ZMod p :=
  -(vcnt k t y : ZMod p) * (wcnt k t y : ZMod p)⁻¹

noncomputable def psi (φ : G → G) (p : (Fin k → G × Bool) → ℕ) :
    G × (∀ t : Fin k → G × Bool, ZMod (p t)) → G × (∀ t : Fin k → G × Bool, ZMod (p t)) :=
  fun s => (φ s.1, fun t => coef k (p t) t s.1 * s.2 t)

lemma vanish (φ : G → G) (p : (Fin k → G × Bool) → ℕ) (hp : ∀ t, (p t).Prime) (hpk : ∀ t, k < p t)
    (x : Fin k → G × (∀ t : Fin k → G × Bool, ZMod (p t))) (b : Fin k → Bool)
    (hinj : ∀ l l', (x l).1 = (x l').1 → x l = x l') :
    (sumOf (psi k φ p) x b).2 (fun l => ((x l).1, b l)) = 0 := by
  set t : Fin k → G × Bool := fun l => ((x l).1, b l) with ht
  have := Fact.mk (hp t)
  have h1 : (sumOf (psi k φ p) x b).2 t =
      ∑ l, (coef k (p t) t (x l).1 + if b l then 1 else 0) * (x l).2 t := by
    simp only [sumOf, Prod.snd_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hb : b l <;> simp [hb, psi, add_mul]
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := fun l => (x l).1) (t := univ.image (fun l => (x l).1))
    (fun l _ => mem_image_of_mem _ (mem_univ l))]
  refine Finset.sum_eq_zero fun y hy => ?_
  obtain ⟨l0, -, hl0⟩ := mem_image.mp hy
  have hg : ∀ l ∈ univ.filter (fun l => (x l).1 = y),
      (coef k (p t) t (x l).1 + if b l then 1 else 0) * (x l).2 t =
      (coef k (p t) t y + if b l then 1 else 0) * (x l0).2 t := by
    intro l hl
    rw [mem_filter] at hl
    rw [hl.2, hinj l l0 (hl.2.trans hl0.symm)]
  rw [Finset.sum_congr rfl hg, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_boole]
  have hw : (univ.filter (fun l => (x l).1 = y)).card = wcnt k t y := rfl
  have hv : (univ.filter (fun l => (x l).1 = y)).filter (fun l => b l = true) =
      univ.filter (fun l => t l = (y, true)) := by
    ext l; simp [ht]
  rw [hv, hw]
  have hw0 : (wcnt k t y : ZMod (p t)) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have hpos : 0 < wcnt k t y := by
      apply Finset.card_pos.mpr
      exact ⟨l0, by simp [ht, hl0]⟩
    have hle : wcnt k t y ≤ k := (card_le_univ _).trans (by simp)
    have := Nat.le_of_dvd hpos h0
    have := hpk t
    omega
  simp only [coef, nsmul_eq_mul]
  have : (vcnt k t y : ZMod (p t)) = ((univ.filter (fun l => t l = (y, true))).card : ZMod (p t)) := rfl
  rw [← this]
  field_simp
  ring


lemma fst_sumOf {P : Type*} [AddCommMonoid P] (φ : G → G) (χ : G × P → G × P)
    (hχ : ∀ s, (χ s).1 = φ s.1) (x : Fin k → G × P) (b : Fin k → Bool) :
    (sumOf χ x b).1 = sumOf φ (fun l => (x l).1) b := by
  simp only [sumOf, Prod.fst_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hb : b l <;> simp [hb, hχ]

lemma card_zero_coord (p : (Fin k → G × Bool) → ℕ) [∀ t, NeZero (p t)] (t : Fin k → G × Bool) :
    (univ.filter (fun z : (∀ t, ZMod (p t)) => z t = 0)).card = ∏ t' ∈ univ.erase t, p t' := by
  have := Fintype.card_filter_piFinset_eq_of_mem (fun t => (univ : Finset (ZMod (p t)))) t
    (a := (0 : ZMod (p t))) (mem_univ _)
  rw [Fintype.piFinset_univ] at this
  rw [this]
  simp [ZMod.card]

lemma step_card (φ : G → G) (p : (Fin k → G × Bool) → ℕ) [∀ t, NeZero (p t)]
    (hp : ∀ t, (p t).Prime) (hpk : ∀ t, k < p t) (m : ℕ) :
    (T k (m+1) (psi k φ p)).card ≤
      (T k m φ).card * (∏ t, p t) + Fintype.card G * ∑ t, ∏ t' ∈ univ.erase t, p t' := by
  classical
  set R := G × (∀ t : Fin k → G × Bool, ZMod (p t))
  have hsub : T k (m+1) (psi k φ p) ⊆ (T k m φ ×ˢ (univ : Finset (∀ t : Fin k → G × Bool, ZMod (p t)))) ∪
      univ.biUnion (fun t => (univ : Finset G) ×ˢ univ.filter (fun z : (∀ t, ZMod (p t)) => z t = 0)) := by
    intro s hs
    simp only [T, mem_image, mem_filter, mem_univ, true_and] at hs
    obtain ⟨⟨x, b⟩, hl, rfl⟩ := hs
    simp only at hl
    by_cases hA : (univ.image (fun l => (x l).1)).card ≤ m
    · apply mem_union_left
      rw [mem_product]
      refine ⟨?_, mem_univ _⟩
      rw [fst_sumOf k φ _ (fun s => rfl)]
      simp only [T, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨⟨fun l => (x l).1, b⟩, hA, rfl⟩
    · apply mem_union_right
      rw [mem_biUnion]
      refine ⟨fun l => ((x l).1, b l), mem_univ _, ?_⟩
      rw [mem_product]
      refine ⟨mem_univ _, ?_⟩
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      apply vanish k φ p hp hpk x b
      have himg : univ.image (fun l => (x l).1) = (univ.image x).image Prod.fst := by
        rw [image_image]; rfl
      have hcard : ((univ.image x).image Prod.fst).card = (univ.image x).card := by
        apply le_antisymm card_image_le
        rw [← himg]; omega
      have hinj := card_image_iff.mp hcard
      intro l l' h
      exact hinj (by simp) (by simp) h
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add ?_ ?_))
  · rw [card_product, card_univ, Fintype.card_pi]
    simp [ZMod.card]
  · refine card_biUnion_le.trans ?_
    rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    rw [card_product, card_univ, card_zero_coord k p t]


end step

lemma T_zero (k : ℕ) (hk : 1 ≤ k) {H : Type*} [AddCommMonoid H] [Fintype H] [DecidableEq H]
    (φ : H → H) : T k 0 φ = ∅ := by
  ext s
  simp only [T, mem_image, mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro ⟨⟨x, b⟩, hl, -⟩
  simp only [nonpos_iff_eq_zero, card_eq_zero, image_eq_empty] at hl
  exact absurd hl (univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩).ne_empty

theorem exists_small (k : ℕ) (hk : 1 ≤ k) (η : ℝ) (hη : 0 < η) :
    ∀ m : ℕ, ∃ n : ℕ, ∃ _ : NeZero n, ∃ φ : ZMod n → ZMod n,
      ((T k m φ).card : ℝ) ≤ m * η * n := by
  intro m
  induction m with
  | zero => exact ⟨1, inferInstance, id, by simp [T_zero k hk]⟩
  | succ m ih =>
    obtain ⟨n, hn, φ, hφ⟩ := ih
    set N := Fintype.card (Fin k → ZMod n × Bool)
    set B : ℕ := ⌈(N : ℝ) / η⌉₊ + n + k
    set S : Set ℕ := {q | q.Prime ∧ B < q}
    have hS : S.Infinite := by
      apply Set.infinite_of_forall_exists_gt
      intro a
      obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes (a + B + 1)
      exact ⟨q, ⟨hq2, by omega⟩, by omega⟩
    let p : (Fin k → ZMod n × Bool) → ℕ := fun t => Nat.nth S (Fintype.equivFin _ t)
    have hpS : ∀ t, S (p t) := fun t => Nat.nth_mem_of_infinite hS _
    have hpp : ∀ t, (p t).Prime := fun t => (hpS t).1
    have hpB : ∀ t, B < p t := fun t => (hpS t).2
    have hpinj : Function.Injective p := fun t t' h =>
      (Fintype.equivFin _).injective (Fin.ext (Nat.nth_injective hS h))
    have : ∀ t, NeZero (p t) := fun t => ⟨(hpp t).ne_zero⟩
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn.out
    have hpair : Pairwise (Function.onFun Nat.Coprime p) := fun t t' h =>
      (Nat.coprime_primes (hpp t) (hpp t')).mpr (fun h' => h (hpinj h'))
    have hcop : n.Coprime (∏ t, p t) := by
      apply Nat.Coprime.prod_right
      intro t _
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd (hpp t)).mpr
      intro hd
      have := Nat.le_of_dvd hnpos hd
      have := hpB t
      omega
    let e : ZMod (n * ∏ t, p t) ≃+* ZMod n × (∀ t, ZMod (p t)) :=
      (ZMod.chineseRemainder hcop).trans (RingEquiv.prodCongr (RingEquiv.refl _) (ZMod.prodEquivPi p hpair))
    have hn' : NeZero (n * ∏ t, p t) := ⟨by
      apply Nat.mul_ne_zero hn.out
      exact Finset.prod_ne_zero_iff.mpr fun t _ => (hpp t).ne_zero⟩
    refine ⟨n * ∏ t, p t, hn', fun h => e.symm (psi k φ p (e h)), ?_⟩
    have h1 := card_T_transport (G := ZMod n × (∀ t, ZMod (p t))) e.toAddEquiv (psi k φ p) k (m+1)
    have h2 := step_card k φ p hpp (fun t => by have := hpB t; omega) m
    have h1' : (T k (m + 1) fun h => e.symm (psi k φ p (e h))).card ≤ (T k (m + 1) (psi k φ p)).card := h1
    have h3 : ((T k (m + 1) fun h => e.symm (psi k φ p (e h))).card : ℝ) ≤
        (T k m φ).card * (∏ t, (p t : ℝ)) + n * ∑ t, ∏ t' ∈ univ.erase t, (p t' : ℝ) := by
      have := h1'.trans h2
      rw [ZMod.card] at this
      exact_mod_cast this
    refine h3.trans ?_
    have hP : 0 < ∏ t, (p t : ℝ) := Finset.prod_pos fun t _ => by exact_mod_cast (hpp t).pos
    have hterm : ∀ t, ∏ t' ∈ univ.erase t, (p t' : ℝ) ≤ (∏ t, (p t : ℝ)) * (η / N) := by
      intro t
      have hpt : (0 : ℝ) < p t := by exact_mod_cast (hpp t).pos
      have hmul := Finset.mul_prod_erase univ (fun t => (p t : ℝ)) (mem_univ t)
      have hNpos : (0 : ℝ) < N := by
        have : 0 < N := Fintype.card_pos
        exact_mod_cast this
      have hBp : (N : ℝ) / η < p t := by
        have h4 : (N : ℝ) / η ≤ ⌈(N : ℝ) / η⌉₊ := Nat.le_ceil _
        have h5 : (⌈(N : ℝ) / η⌉₊ : ℝ) < p t := by
          have := hpB t
          exact_mod_cast (show ⌈(N : ℝ) / η⌉₊ < p t by omega)
        linarith
      have hE : 0 ≤ ∏ t' ∈ univ.erase t, (p t' : ℝ) := Finset.prod_nonneg fun _ _ => by positivity
      rw [← hmul]
      rw [div_lt_iff₀ hη] at hBp
      have : (N : ℝ) ≤ p t * η := by linarith
      calc ∏ t' ∈ univ.erase t, (p t' : ℝ)
          = (∏ t' ∈ univ.erase t, (p t' : ℝ)) * N / N := by field_simp
        _ ≤ (∏ t' ∈ univ.erase t, (p t' : ℝ)) * (p t * η) / N := by gcongr
        _ = (p t * ∏ t' ∈ univ.erase t, (p t' : ℝ)) * (η / N) := by ring
    have hsum : ∑ t, ∏ t' ∈ univ.erase t, (p t' : ℝ) ≤ (∏ t, (p t : ℝ)) * η := by
      calc ∑ t, ∏ t' ∈ univ.erase t, (p t' : ℝ) ≤ ∑ _t : (Fin k → ZMod n × Bool), (∏ t, (p t : ℝ)) * (η / N) :=
            sum_le_sum fun t _ => hterm t
        _ = (∏ t, (p t : ℝ)) * η := by
            rw [sum_const, card_univ, nsmul_eq_mul]
            have hNpos : (0 : ℝ) < N := by
              have : 0 < N := Fintype.card_pos
              exact_mod_cast this
            field_simp
            rfl
    push_cast
    have hn0 : (0 : ℝ) ≤ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsum hn0, mul_le_mul_of_nonneg_right hφ hP.le]

end Ruzsa

open Finset OMA.S_mo_337760

namespace Ruzsa2

noncomputable def Lset (n : ℕ) (Bs : Finset (ZMod n)) : Finset ℤ :=
  (Icc (-(n:ℤ)) n).filter (fun z : ℤ => ((z : ZMod n) ∈ Bs))

lemma digits_exist (M : ℕ) (hM : 0 < M) : ∀ N t, t < M ^ N →
    ∃ c : Fin N → ℕ, (∀ i, c i < M) ∧ ∑ i, c i * M ^ (i : ℕ) = t := by
  intro N
  induction N with
  | zero =>
    intro t ht
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    simp at ht ⊢; omega
  | succ N ih =>
    intro t ht
    obtain ⟨c, hc, hsum⟩ := ih (t / M) (by
      rw [Nat.div_lt_iff_lt_mul hM]; rw [pow_succ] at ht; linarith)
    refine ⟨Fin.cons (t % M) c, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [Nat.mod_lt _ hM]
      · simp [hc j]
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      have : ∑ x : Fin N, c x * (M ^ (x : ℕ) * M) = M * ∑ x : Fin N, c x * M ^ (x : ℕ) := by
        rw [mul_sum]; congr 1; ext x; ring
      rw [this, hsum]; exact Nat.mod_add_div t M

lemma lift_diff (n : ℕ) [NeZero n] (Bs : Finset (ZMod n))
    (hdiff : ∀ g : ZMod n, ∃ x ∈ Bs, ∃ y ∈ Bs, x - y = g)
    (d : ℤ) (hd1 : -(n:ℤ) ≤ d) (hd2 : d ≤ n) :
    ∃ a ∈ Lset n Bs,
    ∃ a' ∈ Lset n Bs, a - a' = d := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hdiff (d : ZMod n)
  have hxv : ((x.val : ℤ) : ZMod n) = x := by simp
  have hyv : ((y.val : ℤ) : ZMod n) = y := by simp
  have hxl : (x.val : ℤ) < n := by exact_mod_cast ZMod.val_lt x
  have hyl : (y.val : ℤ) < n := by exact_mod_cast ZMod.val_lt y
  have hx0 : (0 : ℤ) ≤ x.val := by positivity
  have hy0 : (0 : ℤ) ≤ y.val := by positivity
  have hdvd : (n : ℤ) ∣ (x.val : ℤ) - y.val - d := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hxy]; ring
  obtain ⟨c, hc⟩ := hdvd
  have hn : (0:ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hc1 : -1 ≤ c := by nlinarith
  have hc2 : c ≤ 1 := by nlinarith
  have mem : ∀ z : ℤ, -(n:ℤ) ≤ z → z ≤ n → (z : ZMod n) ∈ Bs →
      z ∈ Lset n Bs := by
    intro z h1 h2 h3; simp [Lset, h1, h2, h3]
  have hyn : (((y.val : ℤ) - n : ℤ) : ZMod n) = y := by simp
  have hxn : (((x.val : ℤ) - n : ℤ) : ZMod n) = x := by simp
  interval_cases c
  · exact ⟨x.val, mem _ (by omega) (by omega) (by rw [hxv]; exact hx), (y.val : ℤ) - n,
      mem _ (by omega) (by omega) (by rw [hyn]; exact hy), by linarith⟩
  · exact ⟨x.val, mem _ (by omega) (by omega) (by rw [hxv]; exact hx), y.val,
      mem _ (by omega) (by omega) (by rw [hyv]; exact hy), by linarith⟩
  · exact ⟨(x.val : ℤ) - n, mem _ (by omega) (by omega) (by rw [hxn]; exact hx), y.val,
      mem _ (by omega) (by omega) (by rw [hyv]; exact hy), by linarith⟩

lemma sumPower_sub {q : ℕ} (A : Finset (ZMod q)) : ∀ r,
    sumPower A r ⊆ (Fintype.piFinset (fun _ : Fin r => A)).image (fun h => ∑ l, h l)
  | 0 => by
    intro s hs
    simp only [sumPower, mem_singleton] at hs
    subst hs
    exact mem_image.mpr ⟨Fin.elim0, by rw [Fintype.mem_piFinset]; intro i; exact i.elim0, by simp⟩
  | r + 1 => by
    intro s hs
    simp only [sumPower, mem_image, mem_product] at hs
    obtain ⟨⟨s', a⟩, ⟨hs', ha⟩, rfl⟩ := hs
    obtain ⟨h, hh, rfl⟩ := mem_image.mp (sumPower_sub A r hs')
    refine mem_image.mpr ⟨Fin.snoc h a, ?_, ?_⟩
    · rw [Fintype.mem_piFinset] at hh ⊢
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using ha
      · simpa using hh j
    · simp [Fin.sum_univ_castSucc]

lemma Lset_bound {n : ℕ} {Bs : Finset (ZMod n)} {z : ℤ} (hz : z ∈ Lset n Bs) : -(n:ℤ) ≤ z ∧ z ≤ n := by
  simp only [Lset, mem_filter, mem_Icc] at hz; exact hz.1

lemma kL_card (n k : ℕ) [NeZero n] (Bs Ks : Finset (ZMod n))
    (hK : ∀ h : Fin k → ZMod n, (∀ l, h l ∈ Bs) → ∑ l, h l ∈ Ks) :
    ((Fintype.piFinset (fun _ : Fin k => Lset n Bs)).image (fun f => ∑ l, f l)).card ≤
      (2 * k + 1) * Ks.card := by
  set S := (Fintype.piFinset (fun _ : Fin k => Lset n Bs)).image (fun f => ∑ l, f l)
  have hn : (0:ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hbd : ∀ z ∈ S, -(k * n : ℤ) ≤ z ∧ z ≤ k * n := by
    intro z hz
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hz
    rw [Fintype.mem_piFinset] at hf
    constructor
    · have := Finset.sum_le_sum (s := univ) (fun l _ => (Lset_bound (hf l)).1)
      simp at this; linarith
    · have := Finset.sum_le_sum (s := univ) (fun l _ => (Lset_bound (hf l)).2)
      simp at this; linarith
  apply Finset.card_le_mul_card_image_of_maps_to (f := fun z : ℤ => (z : ZMod n))
  · intro z hz
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hz
    rw [Fintype.mem_piFinset] at hf
    push_cast
    apply hK
    intro l
    have := hf l
    simp only [Lset, mem_filter] at this
    exact this.2
  · intro a _
    have hmaps : ∀ z ∈ S.filter (fun z : ℤ => (z : ZMod n) = a),
        (z + k * n) / n ∈ Icc (0 : ℤ) (2 * k) := by
      intro z hz
      rw [mem_filter] at hz
      obtain ⟨h1, h2⟩ := hbd z hz.1
      rw [mem_Icc]
      constructor
      · apply Int.ediv_nonneg <;> linarith
      · apply Int.ediv_le_of_le_mul hn; linarith
    have hinj : Set.InjOn (fun z : ℤ => (z + k * n) / n) (S.filter (fun z : ℤ => (z : ZMod n) = a)) := by
      intro z hz z' hz' heq
      simp only [coe_filter, Set.mem_ofPred_eq] at hz hz'
      have hmod : (z + k * n) % n = (z' + k * n) % n := by
        have : (z : ZMod n) = (z' : ZMod n) := hz.2.trans hz'.2.symm
        rw [ZMod.intCast_eq_intCast_iff] at this
        exact Int.ModEq.add_right _ this
      have e1 := Int.mul_ediv_add_emod (z + k * n) n
      have e2 := Int.mul_ediv_add_emod (z' + k * n) n
      simp only at heq
      rw [heq, hmod] at e1
      linarith
    have := Finset.card_le_card_of_injOn _ hmaps hinj
    simp only [Int.card_Icc] at this
    omega

theorem transfer (k : ℕ) (n : ℕ) [NeZero n] (Bs Ks : Finset (ZMod n))
    (hdiff : ∀ g : ZMod n, ∃ x ∈ Bs, ∃ y ∈ Bs, x - y = g)
    (hK : ∀ h : Fin k → ZMod n, (∀ l, h l ∈ Bs) → ∑ l, h l ∈ Ks)
    (hsmall : (4 * k + 2) * Ks.card ≤ n) :
    ∃ m : ℕ, 0 < m ∧ ∀ q : ℕ, m ≤ q → ∃ A : Finset (ZMod q), IsWitness k A := by
  set M := 2 * n + 1 with hM
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hM1 : 1 < M := by omega
  refine ⟨M ^ M, by positivity, fun q hq => ?_⟩
  have hq0 : q ≠ 0 := by have := Nat.one_le_pow M M (by omega); omega
  have : NeZero q := ⟨hq0⟩
  set N := Nat.log M q + 1 with hN
  have hlog : M ≤ Nat.log M q := Nat.le_log_of_pow_le hM1 hq
  have hqlt : q < M ^ N := Nat.lt_pow_succ_log_self hM1 q
  have hMN : M ^ N ≤ M * q := by
    rw [hN, pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self M hq0)
  have h2N : M < 2 ^ N := by
    have := Nat.lt_two_pow_self (n := N)
    omega
  set L := Lset n Bs
  set f : (Fin N → ℤ) → ZMod q := fun a => ∑ i, (a i : ZMod q) * (M : ZMod q) ^ (i : ℕ) with hf
  refine ⟨(Fintype.piFinset (fun _ : Fin N => L)).image f, ?_, ?_⟩
  · have hall : differenceSet ((Fintype.piFinset (fun _ : Fin N => L)).image f) = univ := by
      apply eq_univ_of_forall
      intro g
      set K : ZMod q := (n : ZMod q) * ∑ i : Fin N, (M : ZMod q) ^ (i : ℕ) with hK'
      obtain ⟨c, hc, hsum⟩ := digits_exist M (by omega) N (g + K).val
        (lt_trans (ZMod.val_lt _) hqlt)
      have hd : ∀ i, ∃ a ∈ L, ∃ a' ∈ L, a - a' = (c i : ℤ) - n := fun i =>
        lift_diff n Bs hdiff _ (by have := hc i; omega) (by have := hc i; omega)
      choose a ha a' ha' haa' using hd
      simp only [differenceSet, mem_image, mem_product]
      have hA1 : a ∈ Fintype.piFinset (fun _ : Fin N => L) := by
        rw [Fintype.mem_piFinset]; exact ha
      have hA2 : a' ∈ Fintype.piFinset (fun _ : Fin N => L) := by
        rw [Fintype.mem_piFinset]; exact ha'
      refine ⟨(f a, f a'), ⟨⟨a, hA1, rfl⟩, ⟨a', hA2, rfl⟩⟩, ?_⟩
      simp only [hf]
      rw [← sum_sub_distrib]
      have hterm : ∀ i, ((a i : ZMod q) * (M : ZMod q) ^ (i : ℕ) - (a' i : ZMod q) * (M : ZMod q) ^ (i : ℕ)) =
          (c i : ZMod q) * (M : ZMod q) ^ (i : ℕ) - (n : ZMod q) * (M : ZMod q) ^ (i : ℕ) := by
        intro i
        rw [← sub_mul, ← sub_mul]
        congr 1
        have := congrArg (fun z : ℤ => (z : ZMod q)) (haa' i)
        push_cast at this
        exact this
      rw [sum_congr rfl (fun i _ => hterm i), sum_sub_distrib, ← mul_sum]
      have hcast : (∑ i, (c i : ZMod q) * (M : ZMod q) ^ (i : ℕ)) = g + K := by
        have := congrArg (fun z : ℕ => (z : ZMod q)) hsum
        push_cast at this
        rw [this]
        simp
      rw [hcast, ← hK']
      ring
    rw [hall, card_univ, ZMod.card]
  · set kL := (Fintype.piFinset (fun _ : Fin k => L)).image (fun g => ∑ l, g l) with hkL
    have hsub : sumPower ((Fintype.piFinset (fun _ : Fin N => L)).image f) k ⊆
        (Fintype.piFinset (fun _ : Fin N => kL)).image f := by
      intro s hs
      obtain ⟨h, hh, rfl⟩ := mem_image.mp (sumPower_sub _ k hs)
      rw [Fintype.mem_piFinset] at hh
      have hex : ∀ l, ∃ a, a ∈ Fintype.piFinset (fun _ : Fin N => L) ∧ f a = h l := fun l =>
        mem_image.mp (hh l)
      choose a ha hfa using hex
      refine mem_image.mpr ⟨fun i => ∑ l, a l i, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro i
        refine mem_image.mpr ⟨fun l => a l i, ?_, rfl⟩
        rw [Fintype.mem_piFinset]
        intro l
        have := ha l
        rw [Fintype.mem_piFinset] at this
        exact this i
      · simp only [← hfa, hf]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        push_cast
        rw [sum_mul]
    have hcard := (card_le_card hsub).trans card_image_le
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin] at hcard
    have hkc : kL.card ≤ (2 * k + 1) * Ks.card := kL_card n k Bs Ks hK
    have h2c : 2 * kL.card ≤ n := by nlinarith
    have hpow : 2 ^ N * kL.card ^ N ≤ M * q := by
      rw [← mul_pow]
      calc (2 * kL.card) ^ N ≤ M ^ N := Nat.pow_le_pow_left (by omega) N
        _ ≤ M * q := hMN
    have hlt : M * q < 2 ^ N * q := Nat.mul_lt_mul_of_pos_right h2N (Nat.pos_of_ne_zero hq0)
    have : kL.card ^ N < q := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hpow hlt)
    omega

end Ruzsa2


open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_337760.main := by
  intro r
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨2, by norm_num, fun q hq => ?_⟩
    have : NeZero q := ⟨by omega⟩
    refine ⟨univ, ?_, ?_⟩
    · have hall : OMA.S_mo_337760.differenceSet (univ : Finset (ZMod q)) = univ :=
        eq_univ_of_forall fun g => mem_image.mpr ⟨(g, 0), by simp, by simp⟩
      rw [hall, card_univ, ZMod.card]
    · simp only [OMA.S_mo_337760.sumPower, card_singleton]
      omega
  · obtain ⟨n, hn, φ, hφ⟩ := Ruzsa.exists_small r hr (1 / (r * (4 * r + 2))) (by positivity) r
    let Bs : Finset (ZMod n) := univ.image φ ∪ univ.image (fun x => x + φ x)
    apply Ruzsa2.transfer r n Bs (Ruzsa.T r r φ)
    · intro g
      exact ⟨g + φ g, mem_union_right _ (mem_image_of_mem _ (mem_univ g)), φ g,
        mem_union_left _ (mem_image_of_mem _ (mem_univ g)), by abel⟩
    · intro h hh
      have hex : ∀ l, ∃ x : ZMod n, ∃ b : Bool, φ x + (if b then x else 0) = h l := by
        intro l
        rcases mem_union.mp (hh l) with h1 | h1
        · obtain ⟨x, -, hx⟩ := mem_image.mp h1
          exact ⟨x, false, by simp [hx]⟩
        · obtain ⟨x, -, hx⟩ := mem_image.mp h1
          exact ⟨x, true, by simp [← hx, add_comm]⟩
      choose x b hxb using hex
      simp only [Ruzsa.T, mem_image, mem_filter, mem_univ, true_and]
      refine ⟨⟨x, b⟩, ?_, ?_⟩
      · exact card_image_le.trans (by simp)
      · simp only [Ruzsa.sumOf]
        exact sum_congr rfl fun l _ => hxb l
    · have hr' : (0 : ℝ) < r := by exact_mod_cast hr
      have key : (r : ℝ) * (1 / (r * (4 * r + 2))) * n = n / (4 * r + 2) := by
        field_simp
      rw [key, le_div_iff₀ (by positivity)] at hφ
      have : (((4 * r + 2) * (Ruzsa.T r r φ).card : ℕ) : ℝ) ≤ n := by
        push_cast; linarith
      exact_mod_cast this
