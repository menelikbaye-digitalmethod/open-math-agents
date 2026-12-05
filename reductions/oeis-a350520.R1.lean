import OMAStatements.S_oeis_a350520

/-!
# Two remaining collision problems for OEIS A350520

A polynomial is called separable here in the sense that its formal derivative
is nonzero. H1 treats degrees divisible by four with a nontrivial odd
divisor. H2 treats powers of two from four onward.
-/
namespace OMA.R_oeis_a350520_R1

open Polynomial

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 4 ∣ n → (∃ d : ℕ, 1 < d ∧ Odd d ∧ d ∣ n) →
    ∀ f g : (ZMod 2)[X], f.Monic → f.natDegree = n → g.Monic → g.natDegree = n →
      f.derivative ≠ 0 → f.comp f = g.comp g → (f-g).natDegree = 0

def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ f g : (ZMod 2)[X],
    f.Monic → f.natDegree = 2^k → g.Monic → g.natDegree = 2^k →
      f.derivative ≠ 0 → f.comp f = g.comp g → (f-g).natDegree = 0


lemma binary : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide

lemma P_monic (p : (ZMod 2)[X]) (hp : p ≠ 0) : p.Monic := by
  have h := leadingCoeff_ne_zero.mpr hp
  change p.leadingCoeff = 1
  exact (binary _).resolve_left h

lemma powerSubBound {f g : Polynomial (ZMod 2)} {n : ℕ} (hf : f.natDegree = n)
    (hg : g.natDegree = n) (i : ℕ) :
    (f ^ i - g ^ i).natDegree ≤ n * (i - 1) + (f - g).natDegree := by
  rw [← geom_sum₂_mul]
  apply (natDegree_mul_le ..).trans
  apply Nat.add_le_add_right
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have ha : j + (i - 1 - j) = i - 1 := by omega
  apply (natDegree_mul_le ..).trans
  rw [natDegree_pow, natDegree_pow, hf, hg, ← Nat.add_mul, ha, Nat.mul_comm]

lemma compSubBound {f g r : Polynomial (ZMod 2)} {n : ℕ}
    (hf : f.natDegree = n) (hg : g.natDegree = n) (hr : r.natDegree < n) :
    (r.comp f - r.comp g).natDegree ≤ n * (n - 2) + (f - g).natDegree := by
  have hexp (a : Polynomial (ZMod 2)) : r.comp a =
      ∑ i ∈ Finset.range n, C (r.coeff i) * a ^ i := by
    conv_lhs => lhs; rw [r.as_sum_range_C_mul_X_pow' hr]
    simp
  rw [hexp, hexp, ← Finset.sum_sub_distrib]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [← mul_sub]
  apply (natDegree_mul_le ..).trans
  simp only [natDegree_C, zero_add]
  refine (powerSubBound hf hg i).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _)
  have := Finset.mem_range.mp hi
  omega

lemma powerSubOdd {f g : Polynomial (ZMod 2)} {n m : ℕ}
    (hf : IsMonicOfDegree f n) (hg : IsMonicOfDegree g n)
    (hm : Odd m) (hne : f ≠ g) :
    n * (m - 1) + (f - g).natDegree ≤ (f ^ m - g ^ m).natDegree := by
  let q := ∑ i ∈ Finset.range m, f ^ i * g ^ (m - 1 - i)
  have ht : ∀ i ∈ Finset.range m,
      IsMonicOfDegree (f ^ i * g ^ (m - 1 - i)) (n * (m - 1)) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hai : i + (m - 1 - i) = m - 1 := by omega
    simpa only [← Nat.mul_add, hai] using (hf.pow i).mul (hg.pow (m - 1 - i))
  have hc : q.coeff (n * (m - 1)) = 1 := by
    rw [show q = _ from rfl, finsetSum_coeff]
    calc
      _ = ∑ i ∈ Finset.range m, (1 : ZMod 2) := Finset.sum_congr rfl fun i hi =>
        ((isMonicOfDegree_iff ..).mp (ht i hi)).2
      _ = 1 := by obtain ⟨k, hk⟩ := hm; simp [hk, show (2 : ZMod 2) = 0 by decide]
  have hq : q ≠ 0 := by intro h; simp [h] at hc
  have hl := le_natDegree_of_ne_zero (hc ▸ one_ne_zero)
  rw [← geom_sum₂_mul f g m]
  change _ ≤ (q * (f - g)).natDegree
  rw [natDegree_mul hq (sub_ne_zero.mpr hne)]
  omega

lemma evenTwiceOddCollision {n m : ℕ} (hm : Odd m) (hm1 : 1 < m) (hn : n = m * 2)
    {f g : Polynomial (ZMod 2)} (hf : f.natDegree = n) (hg : g.natDegree = n)
    (heq : f.comp f = g.comp g) : (f - g).natDegree = 0 := by
  by_contra hk
  have hne : f ≠ g := by rintro rfl; simp at hk
  have fnz : f ≠ 0 := by rintro rfl; simp at hf; omega
  have gnz : g ≠ 0 := by rintro rfl; simp at hg; omega
  have hF : IsMonicOfDegree f n := ⟨hf, P_monic _ fnz⟩
  have hG : IsMonicOfDegree g n := ⟨hg, P_monic _ gnz⟩
  have hn0 : n ≠ 0 := by omega
  have hdiff := hF.natDegree_sub_lt hn0 hG
  obtain ⟨r, hr, hrn⟩ := hF.exists_natDegree_lt hn0
  have hid : f ^ n - g ^ n = (g - f).comp g + (r.comp g - r.comp f) := by
    have ha : f.comp f = f ^ n + r.comp f := by conv_lhs => lhs; rw [hr]
                                                simp
    have hb : f.comp g = g ^ n + r.comp g := by conv_lhs => lhs; rw [hr]
                                                simp
    rw [sub_comp, ← heq, ha, hb]
    ring
  have hsum := natDegree_add_le ((g - f).comp g) (r.comp g - r.comp f)
  rw [← hid] at hsum
  rw [natDegree_comp, hg, ← natDegree_neg (g - f), neg_sub] at hsum
  have hc := compSubBound hg hf hrn
  rw [← natDegree_neg (g-f), neg_sub] at hc
  have hpow := powerSubOdd hF hG hm hne
  have he : f ^ n - g ^ n = (f ^ m - g ^ m) ^ 2 := by
    rw [hn, pow_mul, pow_mul]
    exact (sub_pow_char (f ^ m) (g ^ m)).symm
  rw [he, natDegree_pow] at hsum
  let k := (f-g).natDegree
  change n * (m - 1) + k ≤ _ at hpow
  change _ ≤ max (k * n) _ at hsum
  change _ ≤ n * (n - 2) + k at hc
  have hk' : k < n := hdiff
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  have hp : 0 < (n - 2) * (n - k) := Nat.mul_pos (by omega) (by omega)
  have hnk : n - k + k = n := by omega
  have hnm : m - 1 + 1 = m := by omega
  have hnn : n - 2 + 2 = n := by omega
  rcases le_max_iff.mp hsum with ha | ha <;>
    nlinarith only [ha, hc, hkpos, Nat.mul_le_mul_right 2 hpow, hp,
      congrArg (fun a => (n - 2) * a) hnk, congrArg (fun a => n * a) hnm,
      congrArg (fun a => k * a) hnn, congrArg (fun a => n * a) hnn, hn,
      congrArg (fun a => n * a) hn]

lemma oddIterateInjective {n : ℕ} (h2 : 1 < n) (ho : Odd n)
    {f g : Polynomial (ZMod 2)} (hf : f.natDegree = n) (hg : g.natDegree = n)
    (heq : f.comp f = g.comp g) : f = g := by
  by_contra hne
  have fnz : f ≠ 0 := by rintro rfl; simp at hf; omega
  have gnz : g ≠ 0 := by rintro rfl; simp at hg; omega
  have hF : IsMonicOfDegree f n := ⟨hf, P_monic _ fnz⟩
  have hG : IsMonicOfDegree g n := ⟨hg, P_monic _ gnz⟩
  have hpow := powerSubOdd hF hG ho hne
  have hn : n ≠ 0 := by omega
  have hdiff := hF.natDegree_sub_lt hn hG
  obtain ⟨r, hr, hrn⟩ := hF.exists_natDegree_lt hn
  have hc : (r.comp g - r.comp f).natDegree < n * (n - 1) := by
    by_cases hr0 : r.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hr0]
      simp
      omega
    · have hrnz : r ≠ 0 := by rintro rfl; simp at hr0
      have hR : IsMonicOfDegree r r.natDegree := ⟨rfl, P_monic _ hrnz⟩
      have h := (hR.comp hn hG).natDegree_sub_lt (Nat.mul_ne_zero hr0 hn) (hR.comp hn hF)
      apply h.trans_le
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
  have hid : f ^ n - g ^ n = (g - f).comp g + (r.comp g - r.comp f) := by
    have ha : f.comp f = f ^ n + r.comp f := by
      conv_lhs => lhs; rw [hr]
      simp
    have hb : f.comp g = g ^ n + r.comp g := by
      conv_lhs => lhs; rw [hr]
      simp
    rw [sub_comp, ← heq, ha, hb]
    ring
  have hsum := natDegree_add_le ((g - f).comp g) (r.comp g - r.comp f)
  rw [← hid] at hsum
  rw [natDegree_comp, hg, ← natDegree_neg (g - f), neg_sub] at hsum
  have hk : (f - g).natDegree * n < n * (n - 1) + (f - g).natDegree := by
    have hpos : 0 < (n - 1) * (n - (f - g).natDegree) := Nat.mul_pos (by omega) (by omega)
    have hn' : n - 1 + 1 = n := by omega
    have hm' : n - (f - g).natDegree + (f - g).natDegree = n := by omega
    nlinarith only [hpos, congrArg (fun a => a * (n - 1)) hm',
      congrArg (fun a => (f - g).natDegree * a) hn']
  omega

lemma quadraticForm (f : (ZMod 2)[X]) (hf : IsMonicOfDegree f 2) :
    ∃ a b : ZMod 2, f = X ^ 2 + (C a * X + C b) := by
  obtain ⟨r, he, hd⟩ := hf.exists_natDegree_lt (by decide)
  obtain ⟨a, b, hr⟩ := exists_eq_X_add_C_of_natDegree_le_one (show r.natDegree ≤ 1 by omega)
  exact ⟨a, b, he.trans (congrArg _ hr)⟩

lemma quadraticSelf (a b : ZMod 2) :
    let f : (ZMod 2)[X] := X ^ 2 + (C a * X + C b)
    f.comp f = X ^ 4 + C a * X + C (a*b) := by
  have hb : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
  have h3 : (3 : (ZMod 2)[X]) = 1 := by linear_combination h2
  have h4 : (4 : (ZMod 2)[X]) = 0 := by linear_combination 2 * h2
  rcases hb a with rfl | rfl <;> rcases hb b with rfl | rfl <;>
    simp [add_comp, pow_comp] <;> ring_nf <;> simp [h2, h3, h4]

lemma quadraticCollision {f g : (ZMod 2)[X]} (hf : IsMonicOfDegree f 2)
    (hg : IsMonicOfDegree g 2) (he : f.comp f = g.comp g) : (f - g).natDegree = 0 := by
  obtain ⟨a,b,rfl⟩ := quadraticForm f hf
  obtain ⟨c,d,rfl⟩ := quadraticForm g hg
  rw [quadraticSelf, quadraticSelf] at he
  have h := congrArg (fun p : (ZMod 2)[X] => p.coeff 1) he
  have hac : a = c := by simpa [coeff_X_pow, coeff_C, coeff_C_mul] using h
  subst c
  have hr : (X ^ 2 + (C a * X + C b) : (ZMod 2)[X]) - (X ^ 2 + (C a * X + C d)) = C (b-d) := by
    rw [map_sub]; ring
  rw [hr, natDegree_C]

lemma constant_difference {n : ℕ} (hn : 0 < n) (h4 : ¬ 4 ∣ n)
    {f g : (ZMod 2)[X]} (hf : f.Monic ∧ f.natDegree = n) (hg : g.Monic ∧ g.natDegree = n) (he : f.comp f = g.comp g) :
    (f - g).natDegree = 0 := by
  have hF : IsMonicOfDegree f n := ⟨hf.2, hf.1⟩
  have hG : IsMonicOfDegree g n := ⟨hg.2, hg.1⟩
  by_cases h1 : n = 1
  · have h := hF.natDegree_sub_lt (Nat.ne_of_gt hn) hG
    omega
  by_cases h2 : n = 2
  · subst n
    exact quadraticCollision hF hG he
  by_cases ho : Odd n
  · have h := oddIterateInjective (by omega) ho hf.2 hg.2 he
    simp [h]
  · rw [Nat.odd_iff] at ho
    have hm : Odd (n / 2) := by rw [Nat.odd_iff]; omega
    exact evenTwiceOddCollision hm (by omega) (by omega)
      hf.2 hg.2 he

lemma comp_inj {t : (ZMod 2)[X]} (ht : 0 < t.natDegree) :
    Function.Injective (fun p : (ZMod 2)[X] => p.comp t) := by
  intro a b h
  by_contra hn
  have hs : (a-b).comp t = 0 := by simp [sub_comp,h]
  have hdeg := natDegree_comp (p := a-b) (q := t)
  rw [hs, natDegree_zero] at hdeg
  have hc := eq_C_of_natDegree_eq_zero
    ((Nat.mul_eq_zero.mp hdeg.symm).resolve_right (Nat.ne_of_gt ht))
  rw [hc, C_comp] at hs
  exact hn (sub_eq_zero.mp (hc.trans hs))

lemma expand_as_square (p : (ZMod 2)[X]) : expand (ZMod 2) 2 p = p^2 := by
  have hf : frobenius (ZMod 2) 2 = RingHom.id _ := Subsingleton.elim _ _
  rw [← map_frobenius_expand, hf, map_id]

lemma square_inj {p q : (ZMod 2)[X]} (e : p^2 = q^2) : p = q := by
  apply expand_injective (R := ZMod 2) (n := 2) (by decide)
  simpa only [expand_as_square] using e

lemma sqComp_square (p : (ZMod 2)[X]) : (p^2).comp (p^2) = (((p.comp p))^2)^2 := by
  have hc : p.comp (X^2) = p^2 := (expand_as_square p : _)
  have h : p.comp (p^2) = (p^2).comp p := by
    calc
      _ = (p.comp (X^2)).comp p := by rw [comp_assoc, pow_comp, X_comp]
      _ = _ := by rw [hc]
  change (p^2).comp (p^2) = ((p.comp p)^2)^2
  rw [pow_comp, h, pow_comp]

lemma collision_derivative_zero {f g : (ZMod 2)[X]} (hg : 0 < g.natDegree)
    (he : (f.comp f) = (g.comp g)) (hf : f.derivative = 0) : g.derivative = 0 := by
  have hd := congrArg Polynomial.derivative he
  change (f.comp f).derivative = (g.comp g).derivative at hd
  rw [derivative_comp, derivative_comp, hf, zero_mul] at hd
  rcases mul_eq_zero.mp hd.symm with h | h
  · exact h
  · apply comp_inj hg
    simpa only [zero_comp] using h

lemma inseparable_roots {n : ℕ} (hn : 0 < n) {f g : (ZMod 2)[X]}
    (hf : f ∈ {w : (ZMod 2)[X] | w.Monic ∧ w.natDegree = n}) (hg : g ∈ {w : (ZMod 2)[X] | w.Monic ∧ w.natDegree = n}) (he : (f.comp f) = (g.comp g))
    (hd : f.derivative = 0) :
    ∃ u ∈ {w : (ZMod 2)[X] | w.Monic ∧ w.natDegree = n/2}, ∃ v ∈ {w : (ZMod 2)[X] | w.Monic ∧ w.natDegree = n/2}, f = u^2 ∧ g = v^2 ∧ (u.comp u) = (v.comp v) := by
  let u := contract 2 f
  let v := contract 2 g
  have hg' : 0 < g.natDegree := by rw [hg.2]; exact hn
  have hd' := collision_derivative_zero hg' he hd
  have hfu : f = u^2 := (expand_contract 2 hd (by decide)).symm.trans (expand_as_square u)
  have hgv : g = v^2 := (expand_contract 2 hd' (by decide)).symm.trans (expand_as_square v)
  have hud := hf.2
  have hvd := hg.2
  rw [hfu, natDegree_pow] at hud
  rw [hgv, natDegree_pow] at hvd
  have hmu : u.Monic := P_monic _ (by intro h; simp [h] at hud; omega)
  have hmv : v.Monic := P_monic _ (by intro h; simp [h] at hvd; omega)
  refine ⟨u, ⟨hmu, by omega⟩, v, ⟨hmv, by omega⟩, hfu, hgv, ?_⟩
  rw [hfu, hgv, sqComp_square, sqComp_square] at he
  exact square_inj (square_inj he)

lemma inseparable_descent {n : ℕ} (hn : 0 < n) {f g : (ZMod 2)[X]}
    (hf : f ∈ {w : (ZMod 2)[X] | w.Monic ∧ w.natDegree = n}) (hg : g ∈ {w : (ZMod 2)[X] | w.Monic ∧ w.natDegree = n}) (he : (f.comp f) = (g.comp g))
    (hd : f.derivative = 0)
    (ih : ∀ u ∈ {w : (ZMod 2)[X] | w.Monic ∧ w.natDegree = n/2}, ∀ v ∈ {w : (ZMod 2)[X] | w.Monic ∧ w.natDegree = n/2}, (u.comp u) = (v.comp v) → (u-v).natDegree = 0) :
    (f-g).natDegree = 0 := by
  obtain ⟨u, hu, v, hv, hf', hg', he'⟩ := inseparable_roots hn hf hg he hd
  rw [hf',hg', ← sub_pow_char u v, natDegree_pow, ih u hu v hv he', mul_zero]

lemma separable_suffices
    (hsep : ∀ n : ℕ, 0 < n → ∀ f ∈ {w : (ZMod 2)[X] | w.Monic ∧ w.natDegree = n}, ∀ g ∈ {w : (ZMod 2)[X] | w.Monic ∧ w.natDegree = n},
      (f.comp f) = (g.comp g) → f.derivative ≠ 0 → (f-g).natDegree = 0) :
    ∀ n : ℕ, ∀ f ∈ {w : (ZMod 2)[X] | w.Monic ∧ w.natDegree = n}, ∀ g ∈ {w : (ZMod 2)[X] | w.Monic ∧ w.natDegree = n}, (f.comp f) = (g.comp g) → (f-g).natDegree = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f hf g hg he
    by_cases h0 : n = 0
    · have hle := natDegree_sub_le f g
      rw [hf.2,hg.2,h0,max_self] at hle
      omega
    by_cases hd : f.derivative = 0
    · exact inseparable_descent (by omega) hf hg he hd (ih (n/2) (by omega))
    · exact hsep n (by omega) f hf g hg he hd

set_option maxHeartbeats 8000000 in
/-- Constant differences classify the fibers and give the claimed count. -/
lemma count_of_classification
    (classified : ∀ n : ℕ, ∀ f g : (ZMod 2)[X], f.Monic → f.natDegree = n →
      g.Monic → g.natDegree = n → f.comp f = g.comp g → (f-g).natDegree = 0) :
    ∀ n : ℕ, 2 ≤ n → 8 * OMA.S_oeis_a350520.a n = OMA.S_oeis_a350520.a156232 (n+4) := by
  let dom (n : ℕ) : Set (ZMod 2)[X] := {f | f.Monic ∧ f.natDegree = n}
  let T : (ZMod 2)[X] := X + 1
  let Y : (ZMod 2)[X] := X ^ 2 + X
  let special (n : ℕ) : Set (ZMod 2)[X] := {f | f ∈ dom n ∧ f.comp T = f + 1}

  have dom_card (n : ℕ) : (dom n).ncard = 2 ^ n := by
    change Nat.card {p : (ZMod 2)[X] // p.Monic ∧ p.natDegree = n} = _
    rw [Nat.card_congr ((monicEquivDegreeLT (R := ZMod 2) n).trans
        (degreeLTEquiv (ZMod 2) n).toEquiv)]
    simp [Nat.card_eq_fintype_card]

  have poly_normal (f : (ZMod 2)[X]) : ∃ a b : (ZMod 2)[X], f = a.comp Y + X * b.comp Y := by
    induction f using Polynomial.recOnHorner with
    | M0 => exact ⟨0, 0, by simp⟩
    | MC p c _ _ ih =>
      obtain ⟨a,b,rfl⟩ := ih
      exact ⟨a + C c,b, by simp [add_comp]; ring⟩
    | MX p _ ih =>
      obtain ⟨a,b,rfl⟩ := ih
      refine ⟨X * b, a + b, ?_⟩
      simp only [mul_comp, X_comp, add_comp]
      unfold Y
      linear_combination -X * CharTwo.add_self_eq_zero (b.comp (X ^ 2 + X))

  have Y_deg : Y.natDegree = 2 := by
    unfold Y
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp

  have Y_shift : Y.comp T = Y := by
    simp only [Y, pow_comp, X_comp, add_comp, T]
    linear_combination X * CharTwo.add_self_eq_zero (1 : (ZMod 2)[X]) + CharTwo.add_self_eq_zero (1 : (ZMod 2)[X])

  have affine_normal (f : (ZMod 2)[X]) (hf : f.comp T = f + 1) :
      ∃ a : (ZMod 2)[X], f = X + a.comp Y := by
    obtain ⟨a,b,rfl⟩ := poly_normal f
    rw [add_comp, mul_comp, comp_assoc, comp_assoc, Y_shift, X_comp] at hf
    have hb : b.comp Y = 1 := by unfold T at hf; linear_combination hf
    exact ⟨a, by rw [hb, mul_one, add_comm]⟩

  have affine_deg (p : (ZMod 2)[X]) (hp : p.natDegree ≠ 0) :
      (X + p.comp Y).natDegree = 2 * p.natDegree := by
    have h : (p.comp Y).natDegree = p.natDegree * 2 := by rw [natDegree_comp, Y_deg]
    rw [natDegree_add_eq_right_of_natDegree_lt, h, Nat.mul_comm]
    rw [natDegree_X, h]
    omega

  have affine_pos {f a : (ZMod 2)[X]} {n : ℕ} (hn : 1 < n) (hf : f.natDegree = n)
      (ha : f = X + a.comp Y) : a.natDegree ≠ 0 := by
    intro h
    rw [ha, eq_C_of_natDegree_eq_zero h, C_comp, natDegree_X_add_C] at hf
    omega

  have special_even (n : ℕ) (hn : 0 < n) :
      special (2*n) = (fun a : (ZMod 2)[X] => X + a.comp Y) '' dom n := by
    ext f
    constructor
    · rintro ⟨⟨hm,hd⟩, hs⟩
      obtain ⟨a,ha⟩ := affine_normal f hs
      have hp := affine_pos (by omega) hd ha
      have he := affine_deg a hp
      rw [← ha, hd] at he
      exact ⟨a, ⟨P_monic a (by rintro rfl; simp at hp), by omega⟩, ha.symm⟩
    · rintro ⟨a, ⟨hm, hd⟩, rfl⟩
      have he := affine_deg a (by omega)
      refine ⟨⟨P_monic _ ?_, by simpa [hd] using he⟩, ?_⟩
      · intro h
        change X + a.comp Y = 0 at h
        rw [h, natDegree_zero, hd] at he
        omega
      · change (X + a.comp Y).comp T = X + a.comp Y + 1
        rw [add_comp, comp_assoc, Y_shift, X_comp]
        unfold T
        ring

  have special_even_card (n : ℕ) (hn : 0 < n) :
      (special (2*n)).ncard = 2 ^ n := by
    rw [special_even n hn, Set.InjOn.ncard_image, dom_card]
    intro a _ b _ hab
    exact comp_inj (by rw [Y_deg]; decide) (add_left_cancel hab)

  have special_odd (n : ℕ) (hn : 0 < n) : special (2*n+1) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro f ⟨⟨_,hd⟩,hs⟩
    obtain ⟨a,ha⟩ := affine_normal f hs
    have hp := affine_pos (by omega) hd ha
    have he := affine_deg a hp
    rw [← ha, hd] at he
    omega

  let sqComp (f : (ZMod 2)[X]) := f.comp f
  let discarded (n : ℕ) : Set (ZMod 2)[X] := {f | f ∈ special n ∧ f.coeff 0 = 1}

  have toggle_dom {n : ℕ} (hn : 0 < n) {f : (ZMod 2)[X]} (hf : f ∈ dom n) : f+1 ∈ dom n := by
    have hd : (f+1).natDegree = n := by
      rw [natDegree_add_eq_left_of_natDegree_lt, hf.2]
      simpa [hf.2]
    exact ⟨P_monic _ (by intro h; rw [h, natDegree_zero] at hd; omega), hd⟩

  have toggle_special {n : ℕ} (hn : 0 < n) {f : (ZMod 2)[X]} (hf : f ∈ special n) :
      f+1 ∈ special n :=
    ⟨toggle_dom hn hf.1, by simp only [add_comp, one_comp, hf.2]⟩

  have toggle_constant (f : (ZMod 2)[X]) : (f+1).coeff 0 = f.coeff 0 + 1 := by simp

  have toggle_sq {n : ℕ} {f : (ZMod 2)[X]} (hf : f ∈ special n) : sqComp (f+1) = sqComp f := by
    have he := congrArg (fun q : (ZMod 2)[X] => q.comp f) hf.2
    simp only [comp_assoc, T, add_comp, X_comp, one_comp] at he
    simp only [sqComp, add_comp, one_comp, he, CharTwo.add_cancel_right]

  have dom_finite (n : ℕ) : (dom n).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [dom_card]; positivity)

  have special_split (n : ℕ) (hn : 0 < n) : (special n).ncard = 2 * (discarded n).ncard := by
    have ho : discarded n ⊆ special n := fun _ h => h.1
    have hf : (special n).Finite := (dom_finite n).subset fun _ h => h.1
    have he : Set.BijOn (fun f : (ZMod 2)[X] => f+1) (discarded n) (special n \ discarded n) := by
      refine ⟨?_, fun _ _ _ _ h => add_right_cancel h, ?_⟩
      · intro f h
        refine ⟨toggle_special hn h.1, ?_⟩
        intro h'
        have := h'.2
        rw [toggle_constant, h.2, CharTwo.add_self_eq_zero] at this
        exact zero_ne_one this
      · intro f h
        have h0 : f.coeff 0 = 0 := by
          have h1 : f.coeff 0 ≠ 1 := fun he => h.2 ⟨h.1, he⟩
          exact (binary _).resolve_right h1
        exact ⟨f+1, ⟨toggle_special hn h.1, by simp [h0]⟩,
          CharTwo.add_cancel_right ..⟩
    have hc := Set.ncard_sdiff_add_ncard_of_subset ho hf
    rw [← he.ncard_eq] at hc
    omega

  have image_representatives (n : ℕ) (hn : 0 < n) :
      sqComp '' dom n = sqComp '' (dom n \ discarded n) := by
    apply Set.Subset.antisymm _ (Set.image_mono (fun _ h => h.1))
    rintro _ ⟨f,hf,rfl⟩
    by_cases ho : f ∈ discarded n
    · refine ⟨f+1, ⟨toggle_dom hn hf, ?_⟩, toggle_sq ho.1⟩
      intro h'
      have := h'.2
      rw [toggle_constant, ho.2, CharTwo.add_self_eq_zero] at this
      exact zero_ne_one this
    · exact ⟨f, ⟨hf,ho⟩, rfl⟩

  have image_card (n : ℕ) (hn : 0 < n)
      (hcoll : ∀ f ∈ dom n, ∀ g ∈ dom n, sqComp f = sqComp g →
        f = g ∨ (g = f+1 ∧ f ∈ special n)) :
      (sqComp '' dom n).ncard = 2^n - (discarded n).ncard := by
    have hsub : discarded n ⊆ dom n := fun _ h => h.1.1
    have hinj : Set.InjOn sqComp (dom n \ discarded n) := by
      intro f hf g hg he
      rcases hcoll f hf.1 g hg.1 he with h | ⟨rfl,hs⟩
      · exact h
      · exfalso
        have hf1 : f.coeff 0 ≠ 1 := fun h => hf.2 ⟨hs,h⟩
        have hg1 : f.coeff 0 + 1 ≠ 1 := by
          intro h
          exact hg.2 ⟨toggle_special hn hs, (toggle_constant f).trans h⟩
        exact hg1 (by rw [(binary _).resolve_right hf1, zero_add])
    rw [image_representatives _ hn, hinj.ncard_image, Set.ncard_sdiff' hsub (dom_finite n), dom_card]

  let collision (n : ℕ) := ∀ f ∈ dom n, ∀ g ∈ dom n, sqComp f = sqComp g →
    f = g ∨ (g = f+1 ∧ f ∈ special n)

  have collision_of_constant (n : ℕ) (hn : 0 < n)
      (hc : ∀ f ∈ dom n, ∀ g ∈ dom n, sqComp f = sqComp g → (g-f).natDegree = 0) :
      collision n := by
    intro f hf g hg he
    have h := eq_C_of_natDegree_eq_zero (hc f hf g hg he)
    rcases binary ((g-f).coeff 0) with h0 | h1
    · rw [h0, C_0] at h
      exact Or.inl (sub_eq_zero.mp h).symm
    · rw [h1, C_1] at h
      have hgf : g = f+1 := by linear_combination h
      refine Or.inr ⟨hgf, hf, ?_⟩
      apply comp_inj (show 0 < f.natDegree by rw [hf.2]; exact hn)
      rw [hgf] at he
      change f.comp f = (f+1).comp (f+1) at he
      rw [add_comp, one_comp] at he
      change (f.comp T).comp f = (f+1).comp f
      have hT : T.comp f = f+1 := by simp [T,add_comp]
      rw [comp_assoc, hT, add_comp, one_comp, he, CharTwo.add_cancel_right]

  have even_count (k : ℕ) (h : collision (2*(k+1))) :
      (sqComp '' dom (2*(k+1))).ncard = 2^(2*(k+1)) - 2^k := by
    have hs := special_split (2*(k+1)) (by omega)
    rw [special_even_card (k+1) (by omega), pow_succ] at hs
    rw [image_card _ (by omega) h]
    omega

  have odd_count (k : ℕ) (hk : 0 < k) (h : collision (2*k+1)) :
      (sqComp '' dom (2*k+1)).ncard = 2^(2*k+1) := by
    have hs := special_split (2*k+1) (by omega)
    rw [special_odd k hk, Set.ncard_empty] at hs
    have hz : (discarded (2*k+1)).ncard = 0 := by omega
    rw [image_card _ (by omega) h, hz, Nat.sub_zero]

  have comparison (n : ℕ) (hn : 2 ≤ n) (h : collision n) :
      8 * (sqComp '' dom n).ncard =
        if Even (n+4) then 2^(n+4-1) - 2^((n+4)/2) else 2^(n+4-1) := by
    by_cases hp : Even n
    · obtain ⟨m, hm⟩ := hp
      cases m with
      | zero => omega
      | succ k =>
        have he : n = 2*(k+1) := by omega
        have hp' : Even (n+4) := ⟨k+3, by omega⟩
        rw [if_pos hp', show (n+4)/2 = k+3 by omega, show n+4-1 = n+3 by omega, he,
          even_count k (he ▸ h), Nat.mul_sub_left_distrib, pow_add _ _ 3, pow_add _ k 3]
        simp [Nat.mul_comm]
    · let k := n/2
      have he : n = 2*k+1 := by
        have hmod : n % 2 ≠ 0 := fun h' => hp (Nat.even_iff.mpr h')
        dsimp [k]
        omega
      have hk : 0 < k := by omega
      have hp' : ¬ Even (n+4) := by rintro ⟨j,hj⟩; omega
      rw [if_neg hp', show n+4-1 = n+3 by omega, he, odd_count k hk (he ▸ h),
        pow_add 2 (2*k+1) 3]
      simp [Nat.mul_comm]
  intro n hn
  apply comparison n hn
  apply collision_of_constant n (by omega)
  exact fun f hf g hg he => classified n g f hg.1 hg.2 hf.1 hf.2 he.symm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350520.main := by
  intro mixed pure
  apply count_of_classification
  suffices allDegrees : ∀ n : ℕ, ∀ f ∈ {w : (ZMod 2)[X] | w.Monic ∧ w.natDegree = n},
      ∀ g ∈ {w : (ZMod 2)[X] | w.Monic ∧ w.natDegree = n},
        f.comp f = g.comp g → (f-g).natDegree = 0 by
    exact fun n f g hf hfn hg hgn he => allDegrees n f ⟨hf,hfn⟩ g ⟨hg,hgn⟩ he
  apply separable_suffices
  intro n hn f hf g hg he hd
  by_cases h4 : 4 ∣ n
  · obtain ⟨k,d,ho,hn'⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hn)
    by_cases h1 : d = 1
    · rw [h1,mul_one] at hn'
      have hk : 2 ≤ k := by
        by_contra! h
        interval_cases k <;> norm_num at hn' <;> omega
      exact pure k hk f g hf.1 (hf.2.trans hn') hg.1 (hg.2.trans hn') hd he
    · have hdpos : 0 < d := by by_contra! h; interval_cases d; simp_all
      exact mixed n hn h4 ⟨d, by omega, ho, hn' ▸ dvd_mul_left d _⟩ f g hf.1 hf.2 hg.1 hg.2 hd he
  · exact constant_difference hn h4 hf hg he

end OMA.R_oeis_a350520_R1
