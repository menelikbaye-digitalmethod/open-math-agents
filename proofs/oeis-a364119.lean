import OMAStatements.S_oeis_a364119

/-!
# Proof of OEIS A364119

We prove that for every prime `p ≥ 7`,
`a p ≡ a 1 [ZMOD (p : ℤ) ^ 5]`, where
`a n = 7 * A364115 n - 17 * A364115 (n - 1)` and
`A364115 n = ∑_{i,j,k,l ≤ n} C(n,i) C(n+i,i) C(n,j) C(n+j,j) C(n,k) C(n+k,k) C(n,l) C(n+l,l) C(n,i+j+k+l)`.

Working directly in `ZMod (p ^ 5)`, we expand each binomial factor in terms of prefix harmonic sums
and establish:
* `A364115 p = 9 + 68 * p * H_1` in `ZMod (p ^ 5)`,
* `A364115 (p - 1) = 1 + 28 * p * H_1` in `ZMod (p ^ 5)`,
where `H_1 = ∑_{k=1}^{p-1} k⁻¹`. Since `7 * 68 - 17 * 28 = 0`, we conclude
`7 * A364115 p - 17 * A364115 (p - 1) = 46 = a 1` in `ZMod (p ^ 5)`.
-/

namespace OMA.Proof_oeis_a364119

open Finset

private lemma sigma2_ext {x₁ x₂ : Σ _ : ℕ, ℕ} (h1 : x₁.1 = x₂.1) (h2 : x₁.2 = x₂.2) :
    x₁ = x₂ := by
  cases x₁; cases x₂; dsimp at h1 h2; subst h1; subst h2; rfl

private lemma sigma3_ext {x₁ x₂ : Σ _ : (Σ _ : ℕ, ℕ), ℕ}
    (h1 : x₁.1.1 = x₂.1.1) (h2 : x₁.1.2 = x₂.1.2) (h3 : x₁.2 = x₂.2) :
    x₁ = x₂ := by
  rcases x₁ with ⟨⟨_, _⟩, _⟩; rcases x₂ with ⟨⟨_, _⟩, _⟩
  dsimp at h1 h2 h3; subst h1; subst h2; subst h3; rfl

private lemma sigma4_ext {x₁ x₂ : Σ _ : (Σ _ : (Σ _ : ℕ, ℕ), ℕ), ℕ}
    (h1 : x₁.1.1.1 = x₂.1.1.1) (h2 : x₁.1.1.2 = x₂.1.1.2)
    (h3 : x₁.1.2 = x₂.1.2) (h4 : x₁.2 = x₂.2) :
    x₁ = x₂ := by
  rcases x₁ with ⟨⟨⟨_, _⟩, _⟩, _⟩; rcases x₂ with ⟨⟨⟨_, _⟩, _⟩, _⟩
  dsimp at h1 h2 h3 h4; subst h1; subst h2; subst h3; subst h4; rfl

/-! ## Section 1: Basic `ZMod (p ^ 5)` utilities and power sums -/

section BasicZMod

variable {p : ℕ}

private lemma p_pow_five_eq_zero (p : ℕ) : ((p : ZMod (p ^ 5)) ^ 5) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

private lemma coprime_pow_five (hp : p.Prime) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    Nat.Coprime k (p ^ 5) :=
  (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk1 hkp)).symm.pow_right 5

private noncomputable def inv5 (p k : ℕ) : ZMod (p ^ 5) := (k : ZMod (p ^ 5))⁻¹

private lemma mul_inv5_cancel (hp : p.Prime) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    (k : ZMod (p ^ 5)) * inv5 p k = 1 :=
  ZMod.mul_inv_of_unit (k : ZMod (p ^ 5))
    ((ZMod.isUnit_iff_coprime k (p ^ 5)).mpr (coprime_pow_five hp hk1 hkp))

private lemma inv5_mul_cancel (hp : p.Prime) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    inv5 p k * (k : ZMod (p ^ 5)) = 1 := by
  rw [mul_comm, mul_inv5_cancel hp hk1 hkp]

private lemma isUnit_of_lt (hp : p.Prime) {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p) :
    IsUnit (c : ZMod (p ^ 5)) :=
  (ZMod.isUnit_iff_coprime c (p ^ 5)).mpr (coprime_pow_five hp hc1 hcp)

private lemma mul_left_cancel_small (hp : p.Prime) (hp7 : 7 ≤ p) {c : ℕ}
    (hc1 : 1 ≤ c) (hc6 : c ≤ 6) {x y : ZMod (p ^ 5)}
    (h : (c : ZMod (p ^ 5)) * x = (c : ZMod (p ^ 5)) * y) : x = y :=
  (isUnit_of_lt hp hc1 (lt_of_le_of_lt hc6 (by omega))).mul_left_cancel h

private lemma inv5_sub (hp : p.Prime) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    inv5 p (p - k) = -inv5 p k *
      (1 + (p : ZMod (p ^ 5)) * inv5 p k +
       (p : ZMod (p ^ 5)) ^ 2 * (inv5 p k) ^ 2 +
       (p : ZMod (p ^ 5)) ^ 3 * (inv5 p k) ^ 3 +
       (p : ZMod (p ^ 5)) ^ 4 * (inv5 p k) ^ 4) := by
  have h1 : 1 ≤ p - k := by omega
  have h2 : p - k < p := by omega
  have hpk : ((p - k : ℕ) : ZMod (p ^ 5)) = (p : ZMod (p ^ 5)) - (k : ZMod (p ^ 5)) :=
    Nat.cast_sub (le_of_lt hkp)
  have hprod : ((p - k : ℕ) : ZMod (p ^ 5)) * (-inv5 p k *
      (1 + (p : ZMod (p ^ 5)) * inv5 p k +
       (p : ZMod (p ^ 5)) ^ 2 * (inv5 p k) ^ 2 +
       (p : ZMod (p ^ 5)) ^ 3 * (inv5 p k) ^ 3 +
       (p : ZMod (p ^ 5)) ^ 4 * (inv5 p k) ^ 4)) = 1 := by
    rw [hpk]
    have hk := mul_inv5_cancel hp hk1 hkp
    have hp5 := p_pow_five_eq_zero p
    calc
      ((p : ZMod (p ^ 5)) - (k : ZMod (p ^ 5))) * (-inv5 p k *
          (1 + (p : ZMod (p ^ 5)) * inv5 p k +
           (p : ZMod (p ^ 5)) ^ 2 * (inv5 p k) ^ 2 +
           (p : ZMod (p ^ 5)) ^ 3 * (inv5 p k) ^ 3 +
           (p : ZMod (p ^ 5)) ^ 4 * (inv5 p k) ^ 4))
        = ((k : ZMod (p ^ 5)) * inv5 p k) *
            (1 + (p : ZMod (p ^ 5)) * inv5 p k +
             (p : ZMod (p ^ 5)) ^ 2 * (inv5 p k) ^ 2 +
             (p : ZMod (p ^ 5)) ^ 3 * (inv5 p k) ^ 3 +
             (p : ZMod (p ^ 5)) ^ 4 * (inv5 p k) ^ 4)
          - (p : ZMod (p ^ 5)) * inv5 p k *
            (1 + (p : ZMod (p ^ 5)) * inv5 p k +
             (p : ZMod (p ^ 5)) ^ 2 * (inv5 p k) ^ 2 +
             (p : ZMod (p ^ 5)) ^ 3 * (inv5 p k) ^ 3 +
             (p : ZMod (p ^ 5)) ^ 4 * (inv5 p k) ^ 4) := by ring
      _ = 1 - ((p : ZMod (p ^ 5)) ^ 5) * (inv5 p k) ^ 5 := by rw [hk]; ring
      _ = 1 := by rw [hp5]; ring
  calc
    inv5 p (p - k) = inv5 p (p - k) * 1 := (mul_one _).symm
    _ = inv5 p (p - k) * (((p - k : ℕ) : ZMod (p ^ 5)) * (-inv5 p k *
          (1 + (p : ZMod (p ^ 5)) * inv5 p k +
           (p : ZMod (p ^ 5)) ^ 2 * (inv5 p k) ^ 2 +
           (p : ZMod (p ^ 5)) ^ 3 * (inv5 p k) ^ 3 +
           (p : ZMod (p ^ 5)) ^ 4 * (inv5 p k) ^ 4))) := by rw [hprod]
    _ = (inv5 p (p - k) * ((p - k : ℕ) : ZMod (p ^ 5))) * (-inv5 p k *
          (1 + (p : ZMod (p ^ 5)) * inv5 p k +
           (p : ZMod (p ^ 5)) ^ 2 * (inv5 p k) ^ 2 +
           (p : ZMod (p ^ 5)) ^ 3 * (inv5 p k) ^ 3 +
           (p : ZMod (p ^ 5)) ^ 4 * (inv5 p k) ^ 4)) := by rw [mul_assoc]
    _ = _ := by rw [inv5_mul_cancel hp h1 h2, one_mul]

private def cast1 (p : ℕ) : ZMod (p ^ 5) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by norm_num : 5 ≠ 0)) (ZMod p)

private def cast2 (p : ℕ) : ZMod (p ^ 5) →+* ZMod (p ^ 2) :=
  ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 5)) (ZMod (p ^ 2))

private lemma exists_mul_p_of_cast1_eq_zero (hp : p.Prime) {x : ZMod (p ^ 5)}
    (hx : cast1 p x = 0) : ∃ a : ZMod (p ^ 5), x = (p : ZMod (p ^ 5)) * a := by
  have : NeZero (p ^ 5) := ⟨pow_ne_zero 5 hp.ne_zero⟩
  have hval : (x.val : ZMod (p ^ 5)) = x := ZMod.natCast_zmod_val x
  have h1 : (x.val : ZMod p) = 0 := by
    rw [← map_natCast (cast1 p), hval, hx]
  rcases (ZMod.natCast_eq_zero_iff x.val p).mp h1 with ⟨m, hm⟩
  refine ⟨(m : ZMod (p ^ 5)), ?_⟩
  rw [← hval, hm, Nat.cast_mul]

private lemma exists_mul_p2_of_cast2_eq_zero (hp : p.Prime) {x : ZMod (p ^ 5)}
    (hx : cast2 p x = 0) : ∃ a : ZMod (p ^ 5), x = (p : ZMod (p ^ 5)) ^ 2 * a := by
  have : NeZero (p ^ 5) := ⟨pow_ne_zero 5 hp.ne_zero⟩
  have hval : (x.val : ZMod (p ^ 5)) = x := ZMod.natCast_zmod_val x
  have h2 : (x.val : ZMod (p ^ 2)) = 0 := by
    rw [← map_natCast (cast2 p), hval, hx]
  rcases (ZMod.natCast_eq_zero_iff x.val (p ^ 2)).mp h2 with ⟨m, hm⟩
  refine ⟨(m : ZMod (p ^ 5)), ?_⟩
  rw [← hval, hm, Nat.cast_mul, Nat.cast_pow]

private lemma mul_p4_eq_zero_of_cast1_eq_zero (hp : p.Prime) {x : ZMod (p ^ 5)}
    (hx : cast1 p x = 0) : (p : ZMod (p ^ 5)) ^ 4 * x = 0 := by
  rcases exists_mul_p_of_cast1_eq_zero hp hx with ⟨a, rfl⟩
  have hp5 := p_pow_five_eq_zero p
  calc (p : ZMod (p ^ 5)) ^ 4 * ((p : ZMod (p ^ 5)) * a)
      = (p : ZMod (p ^ 5)) ^ 5 * a := by ring
    _ = 0 := by rw [hp5, zero_mul]

private lemma mul_p3_eq_zero_of_cast2_eq_zero (hp : p.Prime) {x : ZMod (p ^ 5)}
    (hx : cast2 p x = 0) : (p : ZMod (p ^ 5)) ^ 3 * x = 0 := by
  rcases exists_mul_p2_of_cast2_eq_zero hp hx with ⟨a, rfl⟩
  have hp5 := p_pow_five_eq_zero p
  calc (p : ZMod (p ^ 5)) ^ 3 * ((p : ZMod (p ^ 5)) ^ 2 * a)
      = (p : ZMod (p ^ 5)) ^ 5 * a := by ring
    _ = 0 := by rw [hp5, zero_mul]

private lemma cast2_eq_zero_of_exists_mul_p2 {x : ZMod (p ^ 5)}
    (h : ∃ a : ZMod (p ^ 5), x = (p : ZMod (p ^ 5)) ^ 2 * a) : cast2 p x = 0 := by
  rcases h with ⟨a, rfl⟩
  rw [map_mul, map_pow, map_natCast]
  have hp2 : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [hp2, zero_mul]

private lemma cast1_eq_zero_of_p_mul_cast2_eq_zero (hp : p.Prime) {x : ZMod (p ^ 5)}
    (hx : (p : ZMod (p ^ 2)) * cast2 p x = 0) : cast1 p x = 0 := by
  have : NeZero (p ^ 5) := ⟨pow_ne_zero 5 hp.ne_zero⟩
  have hval : (x.val : ZMod (p ^ 5)) = x := ZMod.natCast_zmod_val x
  have h2 : ((p * x.val : ℕ) : ZMod (p ^ 2)) = 0 := by
    rw [Nat.cast_mul, show (x.val : ZMod (p ^ 2)) = cast2 p (x.val : ZMod (p ^ 5)) from
      (map_natCast (cast2 p) x.val).symm, hval]
    exact hx
  have hdvd : p ^ 2 ∣ p * x.val := (ZMod.natCast_eq_zero_iff (p * x.val) (p ^ 2)).mp h2
  have hdvd1 : p ∣ x.val := by
    rw [sq] at hdvd
    exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd
  have h1 : (x.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff x.val p).mpr hdvd1
  rw [← hval, map_natCast]
  exact h1

private lemma cast1_inv5 (hp : p.Prime) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    cast1 p (inv5 p k) = (k : ZMod p)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have h := congrArg (cast1 p) (mul_inv5_cancel hp hk1 hkp)
  simp only [map_mul, map_natCast, map_one] at h
  exact eq_inv_of_mul_eq_one_right h

private lemma cast1_inv5_sub (hp : p.Prime) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    cast1 p (inv5 p (p - k)) = -cast1 p (inv5 p k) := by
  rw [inv5_sub hp hk1 hkp]
  simp only [map_mul, map_neg, map_add, map_one, map_pow, map_natCast]
  have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
  rw [hp0]
  ring

private lemma zmod_prime_sum_inv_pow_eq_zero (hp : p.Prime) {r : ℕ} (hr1 : 1 ≤ r)
    (hrp : r < p - 1) :
    ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ r = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hbij : ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ r =
      ∑ u : (ZMod p)ˣ, ((u : ZMod p)⁻¹) ^ r := by
    refine Finset.sum_bij (fun k hk => Units.mk0 (k : ZMod p) ?_) ?_ ?_ ?_ ?_
    · intro h0
      have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h0
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkp : k < p := (Finset.mem_Ico.mp hk).2
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    · intro k _; exact Finset.mem_univ _
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 : (k₁ : ZMod p) = (k₂ : ZMod p) := congrArg Units.val heq
      have hv := congrArg ZMod.val h1
      rwa [ZMod.val_natCast_of_lt (Finset.mem_Ico.mp hk₁).2,
           ZMod.val_natCast_of_lt (Finset.mem_Ico.mp hk₂).2] at hv
    · intro u _
      have hpos : 0 < (u : ZMod p).val := Nat.pos_of_ne_zero (fun h0 => by
        have : (u : ZMod p) = 0 := by rw [← ZMod.natCast_zmod_val (u : ZMod p), h0, Nat.cast_zero]
        exact u.ne_zero this)
      refine ⟨(u : ZMod p).val, Finset.mem_Ico.mpr ⟨hpos, (u : ZMod p).val_lt⟩, ?_⟩
      ext
      simp
    · intro k _; simp
  rw [hbij]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hgr_ne : g ^ r ≠ 1 := by
    intro h1
    have hdvd : orderOf g ∣ r := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at hdvd
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have hgr_val_ne : ((g : ZMod p) ^ r) ≠ 1 := by
    intro h1
    apply hgr_ne
    ext
    simpa [Units.val_pow_eq_pow_val] using h1
  set S : ZMod p := ∑ u : (ZMod p)ˣ, ((u : ZMod p)⁻¹) ^ r
  have hmul : ((g : ZMod p) ^ r) * S = S := by
    rw [Finset.mul_sum]
    refine Finset.sum_equiv (Equiv.mulLeft g⁻¹) (fun _ => by simp) ?_
    intro u _
    change ((g : ZMod p) ^ r) * ((u : ZMod p)⁻¹) ^ r =
      ((((g⁻¹ * u : (ZMod p)ˣ) : ZMod p))⁻¹) ^ r
    rw [Units.val_mul, mul_inv, mul_pow]
    have hginv : (((g⁻¹ : (ZMod p)ˣ) : ZMod p)⁻¹) = (g : ZMod p) := by
      have hg1 : ((g⁻¹ : (ZMod p)ˣ) : ZMod p) * (g : ZMod p) = 1 := by
        have h := congrArg Units.val (inv_mul_cancel g)
        rw [Units.val_mul, Units.val_one] at h
        exact h
      exact (eq_inv_of_mul_eq_one_right hg1).symm
    rw [hginv]
  have hdiff : ((g : ZMod p) ^ r - 1) * S = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hgr_val_ne)

end BasicZMod

/-! ## Section 2: Prefix harmonic sums and stuffle identities -/

section HarmonicDefs

private noncomputable def h1 (p m : ℕ) : ZMod (p ^ 5) :=
  ∑ k ∈ Ico 1 (m + 1), inv5 p k

private noncomputable def h2 (p m : ℕ) : ZMod (p ^ 5) :=
  ∑ k ∈ Ico 1 (m + 1), (inv5 p k) ^ 2

private noncomputable def h3 (p m : ℕ) : ZMod (p ^ 5) :=
  ∑ k ∈ Ico 1 (m + 1), (inv5 p k) ^ 3

private noncomputable def h4 (p m : ℕ) : ZMod (p ^ 5) :=
  ∑ k ∈ Ico 1 (m + 1), (inv5 p k) ^ 4

private noncomputable def h11 (p m : ℕ) : ZMod (p ^ 5) :=
  ∑ k ∈ Ico 1 (m + 1), inv5 p k * h1 p (k - 1)

private noncomputable def h111 (p m : ℕ) : ZMod (p ^ 5) :=
  ∑ k ∈ Ico 1 (m + 1), inv5 p k * h11 p (k - 1)

private noncomputable def h1111 (p m : ℕ) : ZMod (p ^ 5) :=
  ∑ k ∈ Ico 1 (m + 1), inv5 p k * h111 p (k - 1)

private noncomputable def h21 (p m : ℕ) : ZMod (p ^ 5) :=
  ∑ k ∈ Ico 1 (m + 1), (inv5 p k) ^ 2 * h1 p (k - 1)

private noncomputable def h12 (p m : ℕ) : ZMod (p ^ 5) :=
  ∑ k ∈ Ico 1 (m + 1), inv5 p k * h2 p (k - 1)

private noncomputable def h31 (p m : ℕ) : ZMod (p ^ 5) :=
  ∑ k ∈ Ico 1 (m + 1), (inv5 p k) ^ 3 * h1 p (k - 1)

private noncomputable def h22 (p m : ℕ) : ZMod (p ^ 5) :=
  ∑ k ∈ Ico 1 (m + 1), (inv5 p k) ^ 2 * h2 p (k - 1)

private noncomputable def h13 (p m : ℕ) : ZMod (p ^ 5) :=
  ∑ k ∈ Ico 1 (m + 1), inv5 p k * h3 p (k - 1)

private noncomputable def h211 (p m : ℕ) : ZMod (p ^ 5) :=
  ∑ k ∈ Ico 1 (m + 1), (inv5 p k) ^ 2 * h11 p (k - 1)

private noncomputable def h121 (p m : ℕ) : ZMod (p ^ 5) :=
  ∑ k ∈ Ico 1 (m + 1), inv5 p k * h21 p (k - 1)

private noncomputable def h112 (p m : ℕ) : ZMod (p ^ 5) :=
  ∑ k ∈ Ico 1 (m + 1), inv5 p k * h12 p (k - 1)

private lemma sum_Ico_succ_top_of_one {R : Type*} [AddCommMonoid R] (f : ℕ → R) (m : ℕ) :
    ∑ k ∈ Ico 1 (m + 2), f k = (∑ k ∈ Ico 1 (m + 1), f k) + f (m + 1) := by
  rw [Finset.sum_Ico_succ_top (by omega)]

private lemma h1_zero (p : ℕ) : h1 p 0 = 0 := by simp [h1]
private lemma h2_zero (p : ℕ) : h2 p 0 = 0 := by simp [h2]
private lemma h3_zero (p : ℕ) : h3 p 0 = 0 := by simp [h3]
private lemma h4_zero (p : ℕ) : h4 p 0 = 0 := by simp [h4]
private lemma h11_zero (p : ℕ) : h11 p 0 = 0 := by simp [h11]
private lemma h111_zero (p : ℕ) : h111 p 0 = 0 := by simp [h111]
private lemma h1111_zero (p : ℕ) : h1111 p 0 = 0 := by simp [h1111]
private lemma h21_zero (p : ℕ) : h21 p 0 = 0 := by simp [h21]
private lemma h12_zero (p : ℕ) : h12 p 0 = 0 := by simp [h12]
private lemma h31_zero (p : ℕ) : h31 p 0 = 0 := by simp [h31]
private lemma h22_zero (p : ℕ) : h22 p 0 = 0 := by simp [h22]
private lemma h13_zero (p : ℕ) : h13 p 0 = 0 := by simp [h13]
private lemma h211_zero (p : ℕ) : h211 p 0 = 0 := by simp [h211]
private lemma h121_zero (p : ℕ) : h121 p 0 = 0 := by simp [h121]
private lemma h112_zero (p : ℕ) : h112 p 0 = 0 := by simp [h112]

private lemma h1_succ (p m : ℕ) : h1 p (m + 1) = h1 p m + inv5 p (m + 1) :=
  sum_Ico_succ_top_of_one _ m
private lemma h2_succ (p m : ℕ) : h2 p (m + 1) = h2 p m + (inv5 p (m + 1)) ^ 2 :=
  sum_Ico_succ_top_of_one _ m
private lemma h3_succ (p m : ℕ) : h3 p (m + 1) = h3 p m + (inv5 p (m + 1)) ^ 3 :=
  sum_Ico_succ_top_of_one _ m
private lemma h4_succ (p m : ℕ) : h4 p (m + 1) = h4 p m + (inv5 p (m + 1)) ^ 4 :=
  sum_Ico_succ_top_of_one _ m
private lemma h11_succ (p m : ℕ) : h11 p (m + 1) = h11 p m + inv5 p (m + 1) * h1 p m := by
  simpa [h11] using sum_Ico_succ_top_of_one (fun k => inv5 p k * h1 p (k - 1)) m
private lemma h111_succ (p m : ℕ) : h111 p (m + 1) = h111 p m + inv5 p (m + 1) * h11 p m := by
  simpa [h111] using sum_Ico_succ_top_of_one (fun k => inv5 p k * h11 p (k - 1)) m
private lemma h1111_succ (p m : ℕ) : h1111 p (m + 1) = h1111 p m + inv5 p (m + 1) * h111 p m := by
  simpa [h1111] using sum_Ico_succ_top_of_one (fun k => inv5 p k * h111 p (k - 1)) m
private lemma h21_succ (p m : ℕ) : h21 p (m + 1) = h21 p m + (inv5 p (m + 1)) ^ 2 * h1 p m := by
  simpa [h21] using sum_Ico_succ_top_of_one (fun k => (inv5 p k) ^ 2 * h1 p (k - 1)) m
private lemma h12_succ (p m : ℕ) : h12 p (m + 1) = h12 p m + inv5 p (m + 1) * h2 p m := by
  simpa [h12] using sum_Ico_succ_top_of_one (fun k => inv5 p k * h2 p (k - 1)) m
private lemma h31_succ (p m : ℕ) : h31 p (m + 1) = h31 p m + (inv5 p (m + 1)) ^ 3 * h1 p m := by
  simpa [h31] using sum_Ico_succ_top_of_one (fun k => (inv5 p k) ^ 3 * h1 p (k - 1)) m
private lemma h22_succ (p m : ℕ) : h22 p (m + 1) = h22 p m + (inv5 p (m + 1)) ^ 2 * h2 p m := by
  simpa [h22] using sum_Ico_succ_top_of_one (fun k => (inv5 p k) ^ 2 * h2 p (k - 1)) m
private lemma h13_succ (p m : ℕ) : h13 p (m + 1) = h13 p m + inv5 p (m + 1) * h3 p m := by
  simpa [h13] using sum_Ico_succ_top_of_one (fun k => inv5 p k * h3 p (k - 1)) m
private lemma h211_succ (p m : ℕ) : h211 p (m + 1) = h211 p m + (inv5 p (m + 1)) ^ 2 * h11 p m := by
  simpa [h211] using sum_Ico_succ_top_of_one (fun k => (inv5 p k) ^ 2 * h11 p (k - 1)) m
private lemma h121_succ (p m : ℕ) : h121 p (m + 1) = h121 p m + inv5 p (m + 1) * h21 p m := by
  simpa [h121] using sum_Ico_succ_top_of_one (fun k => inv5 p k * h21 p (k - 1)) m
private lemma h112_succ (p m : ℕ) : h112 p (m + 1) = h112 p m + inv5 p (m + 1) * h12 p m := by
  simpa [h112] using sum_Ico_succ_top_of_one (fun k => inv5 p k * h12 p (k - 1)) m

/-! Exact stuffle and Newton identities by induction on `m`. -/

private lemma two_mul_h11 (p m : ℕ) : 2 * h11 p m = (h1 p m) ^ 2 - h2 p m := by
  induction m with
  | zero => simp [h11_zero, h1_zero, h2_zero]
  | succ m ih =>
    rw [h11_succ, h1_succ, h2_succ]
    linear_combination ih

private lemma six_mul_h111 (p m : ℕ) :
    6 * h111 p m = (h1 p m) ^ 3 - 3 * h1 p m * h2 p m + 2 * h3 p m := by
  induction m with
  | zero => simp [h111_zero, h1_zero, h2_zero, h3_zero]
  | succ m ih =>
    rw [h111_succ, h1_succ, h2_succ, h3_succ]
    have h2m := two_mul_h11 p m
    linear_combination ih + 3 * inv5 p (m + 1) * h2m

private lemma twentyfour_mul_h1111 (p m : ℕ) :
    24 * h1111 p m = (h1 p m) ^ 4 - 6 * (h1 p m) ^ 2 * h2 p m + 3 * (h2 p m) ^ 2 +
      8 * h1 p m * h3 p m - 6 * h4 p m := by
  induction m with
  | zero => simp [h1111_zero, h1_zero, h2_zero, h3_zero, h4_zero]
  | succ m ih =>
    rw [h1111_succ, h1_succ, h2_succ, h3_succ, h4_succ]
    have h6 := six_mul_h111 p m
    linear_combination ih + 4 * inv5 p (m + 1) * h6

private lemma h21_add_h12 (p m : ℕ) : h21 p m + h12 p m = h2 p m * h1 p m - h3 p m := by
  induction m with
  | zero => simp [h21_zero, h12_zero, h2_zero, h1_zero, h3_zero]
  | succ m ih =>
    rw [h21_succ, h12_succ, h2_succ, h1_succ, h3_succ]
    linear_combination ih

private lemma two_mul_h22 (p m : ℕ) : 2 * h22 p m = (h2 p m) ^ 2 - h4 p m := by
  induction m with
  | zero => simp [h22_zero, h2_zero, h4_zero]
  | succ m ih =>
    rw [h22_succ, h2_succ, h4_succ]
    linear_combination ih

private lemma h31_add_h13 (p m : ℕ) : h31 p m + h13 p m = h3 p m * h1 p m - h4 p m := by
  induction m with
  | zero => simp [h31_zero, h13_zero, h3_zero, h1_zero, h4_zero]
  | succ m ih =>
    rw [h31_succ, h13_succ, h3_succ, h1_succ, h4_succ]
    linear_combination ih

private lemma h1_mul_h11 (p m : ℕ) :
    h1 p m * h11 p m = 3 * h111 p m + h21 p m + h12 p m := by
  induction m with
  | zero => simp [h1_zero, h11_zero, h111_zero, h21_zero, h12_zero]
  | succ m ih =>
    rw [h1_succ, h11_succ, h111_succ, h21_succ, h12_succ]
    have h2m := two_mul_h11 p m
    linear_combination ih - inv5 p (m + 1) * h2m

private lemma h2_mul_h11 (p m : ℕ) :
    h2 p m * h11 p m = h211 p m + h121 p m + h112 p m + h31 p m + h13 p m := by
  induction m with
  | zero => simp [h2_zero, h11_zero, h211_zero, h121_zero, h112_zero, h31_zero, h13_zero]
  | succ m ih =>
    rw [h2_succ, h11_succ, h211_succ, h121_succ, h112_succ, h31_succ, h13_succ]
    have h21m := h21_add_h12 p m
    linear_combination ih - inv5 p (m + 1) * h21m

/-! Product expansion lemmas in `ZMod (p ^ 5)` by induction on `m`. -/

private lemma prod_one_sub_p_inv (p m : ℕ) :
    ∏ k ∈ Ico 1 (m + 1), (1 - (p : ZMod (p ^ 5)) * inv5 p k) =
      1 - (p : ZMod (p ^ 5)) * h1 p m +
      (p : ZMod (p ^ 5)) ^ 2 * h11 p m -
      (p : ZMod (p ^ 5)) ^ 3 * h111 p m +
      (p : ZMod (p ^ 5)) ^ 4 * h1111 p m := by
  induction m with
  | zero => simp [h1_zero, h11_zero, h111_zero, h1111_zero]
  | succ m ih =>
    rw [Finset.prod_Ico_succ_top (by omega), ih, h1_succ, h11_succ, h111_succ, h1111_succ]
    have hp5 := p_pow_five_eq_zero p
    linear_combination -inv5 p (m + 1) * h1111 p m * hp5

private lemma prod_one_add_p_inv (p m : ℕ) :
    ∏ k ∈ Ico 1 (m + 1), (1 + (p : ZMod (p ^ 5)) * inv5 p k) =
      1 + (p : ZMod (p ^ 5)) * h1 p m +
      (p : ZMod (p ^ 5)) ^ 2 * h11 p m +
      (p : ZMod (p ^ 5)) ^ 3 * h111 p m +
      (p : ZMod (p ^ 5)) ^ 4 * h1111 p m := by
  induction m with
  | zero => simp [h1_zero, h11_zero, h111_zero, h1111_zero]
  | succ m ih =>
    rw [Finset.prod_Ico_succ_top (by omega), ih, h1_succ, h11_succ, h111_succ, h1111_succ]
    have hp5 := p_pow_five_eq_zero p
    linear_combination inv5 p (m + 1) * h1111 p m * hp5

private lemma prod_one_sub_p2_inv2 (p m : ℕ) :
    ∏ k ∈ Ico 1 (m + 1), (1 - (p : ZMod (p ^ 5)) ^ 2 * (inv5 p k) ^ 2) =
      1 - (p : ZMod (p ^ 5)) ^ 2 * h2 p m +
      (p : ZMod (p ^ 5)) ^ 4 * h22 p m := by
  induction m with
  | zero => simp [h2_zero, h22_zero]
  | succ m ih =>
    rw [Finset.prod_Ico_succ_top (by omega), ih, h2_succ, h22_succ]
    have hp5 := p_pow_five_eq_zero p
    linear_combination -(p : ZMod (p ^ 5)) * (inv5 p (m + 1)) ^ 2 * h22 p m * hp5

private lemma p_mul_prod_one_sub_p2_inv2 (p m : ℕ) :
    (p : ZMod (p ^ 5)) * ∏ k ∈ Ico 1 (m + 1), (1 - (p : ZMod (p ^ 5)) ^ 2 * (inv5 p k) ^ 2) =
      (p : ZMod (p ^ 5)) * (1 - (p : ZMod (p ^ 5)) ^ 2 * h2 p m) := by
  rw [prod_one_sub_p2_inv2]
  have hp5 := p_pow_five_eq_zero p
  linear_combination h22 p m * hp5

end HarmonicDefs

/-! ## Section 3: Wolstenholme and weight ≤ 4 multiple harmonic sum congruences -/

section HarmonicCongruences

variable {p : ℕ}

private lemma Ico_one_p_eq (hp : p.Prime) : Ico 1 ((p - 1) + 1) = Ico 1 p := by
  have := hp.two_le
  congr 1; omega

private lemma cast1_hr_eq_zero (hp : p.Prime) (hp7 : 7 ≤ p) {r : ℕ}
    (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
    cast1 p (∑ k ∈ Ico 1 p, (inv5 p k) ^ r) = 0 := by
  rw [map_sum]
  have hcongr : ∑ k ∈ Ico 1 p, cast1 p ((inv5 p k) ^ r) =
      ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ r := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [map_pow, cast1_inv5 hp (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2]
  rw [hcongr]
  exact zmod_prime_sum_inv_pow_eq_zero hp hr1 (by omega)

private lemma cast1_H1 (hp : p.Prime) (hp7 : 7 ≤ p) : cast1 p (h1 p (p - 1)) = 0 := by
  rw [h1, Ico_one_p_eq hp]
  simpa using cast1_hr_eq_zero hp hp7 (r := 1) (by omega) (by omega)

private lemma cast1_H2 (hp : p.Prime) (hp7 : 7 ≤ p) : cast1 p (h2 p (p - 1)) = 0 := by
  rw [h2, Ico_one_p_eq hp]
  exact cast1_hr_eq_zero hp hp7 (r := 2) (by omega) (by omega)

private lemma cast1_H3 (hp : p.Prime) (hp7 : 7 ≤ p) : cast1 p (h3 p (p - 1)) = 0 := by
  rw [h3, Ico_one_p_eq hp]
  exact cast1_hr_eq_zero hp hp7 (r := 3) (by omega) (by omega)

private lemma cast1_H4 (hp : p.Prime) (hp7 : 7 ≤ p) : cast1 p (h4 p (p - 1)) = 0 := by
  rw [h4, Ico_one_p_eq hp]
  exact cast1_hr_eq_zero hp hp7 (r := 4) (by omega) (by omega)

private lemma sum_Ico_rev {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    ∑ k ∈ Ico 1 p, f (p - k) = ∑ k ∈ Ico 1 p, f k := by
  refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_Ico] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [mem_Ico] at hk₁ hk₂; omega
  · intro k hk
    simp only [mem_Ico] at hk
    exact ⟨p - k, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k _; rfl

private lemma cast2_H3 (hp : p.Prime) (hp7 : 7 ≤ p) : cast2 p (h3 p (p - 1)) = 0 := by
  have hp5 := p_pow_five_eq_zero p
  have hrev : h3 p (p - 1) = ∑ k ∈ Ico 1 p, (inv5 p (p - k)) ^ 3 := by
    rw [h3, Ico_one_p_eq hp, ← sum_Ico_rev (fun k => (inv5 p k) ^ 3)]
  have hsum : ∑ k ∈ Ico 1 p, ((inv5 p k) ^ 3 + (inv5 p (p - k)) ^ 3) =
      -3 * (p : ZMod (p ^ 5)) * h4 p (p - 1) +
      (p : ZMod (p ^ 5)) ^ 2 *
        (∑ k ∈ Ico 1 p, (-6 * (inv5 p k) ^ 5 - 10 * (p : ZMod (p ^ 5)) * (inv5 p k) ^ 6 -
          15 * (p : ZMod (p ^ 5)) ^ 2 * (inv5 p k) ^ 7)) := by
    rw [h4, Ico_one_p_eq hp, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [inv5_sub hp (mem_Ico.mp hk).1 (mem_Ico.mp hk).2]
    set P : ZMod (p ^ 5) := (p : ZMod (p ^ 5))
    set u : ZMod (p ^ 5) := inv5 p k
    linear_combination
      -(18 * u ^ 8 + 19 * P * u ^ 9 + 18 * P ^ 2 * u ^ 10 + 15 * P ^ 3 * u ^ 11 +
        10 * P ^ 4 * u ^ 12 + 6 * P ^ 5 * u ^ 13 + 3 * P ^ 6 * u ^ 14 +
        P ^ 7 * u ^ 15) * hp5
  have h2H3 : 2 * h3 p (p - 1) = ∑ k ∈ Ico 1 p, ((inv5 p k) ^ 3 + (inv5 p (p - k)) ^ 3) := by
    rw [Finset.sum_add_distrib, ← hrev, ← Ico_one_p_eq hp]
    change 2 * h3 p (p - 1) = h3 p (p - 1) + h3 p (p - 1)
    ring
  rcases exists_mul_p_of_cast1_eq_zero hp (cast1_H4 hp hp7) with ⟨a4, ha4⟩
  have h2eq : ∃ b : ZMod (p ^ 5), 2 * h3 p (p - 1) = (p : ZMod (p ^ 5)) ^ 2 * b := by
    rw [h2H3, hsum, ha4]
    refine ⟨-3 * a4 + ∑ k ∈ Ico 1 p, (-6 * (inv5 p k) ^ 5 -
      10 * (p : ZMod (p ^ 5)) * (inv5 p k) ^ 6 -
      15 * (p : ZMod (p ^ 5)) ^ 2 * (inv5 p k) ^ 7), ?_⟩
    ring
  have hc2 : cast2 p (2 * h3 p (p - 1)) = 0 := cast2_eq_zero_of_exists_mul_p2 h2eq
  rw [map_mul, map_ofNat] at hc2
  have hu2 : IsUnit ((2 : ℕ) : ZMod (p ^ 2)) := by
    rw [ZMod.isUnit_iff_coprime]
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm.pow_right 2
  exact hu2.mul_left_cancel (by simpa using hc2)

private lemma two_mul_H1_eq (hp : p.Prime) :
    2 * h1 p (p - 1) =
      -(p : ZMod (p ^ 5)) * h2 p (p - 1) -
      (p : ZMod (p ^ 5)) ^ 2 * h3 p (p - 1) -
      (p : ZMod (p ^ 5)) ^ 3 * h4 p (p - 1) -
      (p : ZMod (p ^ 5)) ^ 4 * (∑ k ∈ Ico 1 p, (inv5 p k) ^ 5) := by
  have hrev : h1 p (p - 1) = ∑ k ∈ Ico 1 p, inv5 p (p - k) := by
    rw [h1, Ico_one_p_eq hp, ← sum_Ico_rev (fun k => inv5 p k)]
  have h2H1 : 2 * h1 p (p - 1) = ∑ k ∈ Ico 1 p, (inv5 p k + inv5 p (p - k)) := by
    rw [Finset.sum_add_distrib, ← hrev, ← Ico_one_p_eq hp]
    change 2 * h1 p (p - 1) = h1 p (p - 1) + h1 p (p - 1)
    ring
  rw [h2H1, h2, h3, h4, Ico_one_p_eq hp]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [inv5_sub hp (mem_Ico.mp hk).1 (mem_Ico.mp hk).2]
  ring

private lemma cast2_H1 (hp : p.Prime) (hp7 : 7 ≤ p) : cast2 p (h1 p (p - 1)) = 0 := by
  rcases exists_mul_p_of_cast1_eq_zero hp (cast1_H2 hp hp7) with ⟨a2, ha2⟩
  have h2eq : ∃ b : ZMod (p ^ 5), 2 * h1 p (p - 1) = (p : ZMod (p ^ 5)) ^ 2 * b := by
    rw [two_mul_H1_eq hp, ha2]
    refine ⟨-a2 - h3 p (p - 1) - (p : ZMod (p ^ 5)) * h4 p (p - 1) -
      (p : ZMod (p ^ 5)) ^ 2 * (∑ k ∈ Ico 1 p, (inv5 p k) ^ 5), ?_⟩
    ring
  have hc2 : cast2 p (2 * h1 p (p - 1)) = 0 := cast2_eq_zero_of_exists_mul_p2 h2eq
  rw [map_mul, map_ofNat] at hc2
  have hu2 : IsUnit ((2 : ℕ) : ZMod (p ^ 2)) := by
    rw [ZMod.isUnit_iff_coprime]
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm.pow_right 2
  exact hu2.mul_left_cancel (by simpa using hc2)

private lemma p2_mul_H2 (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 2 * h2 p (p - 1) = -2 * (p : ZMod (p ^ 5)) * h1 p (p - 1) := by
  have h := congrArg (fun x => (p : ZMod (p ^ 5)) * x) (two_mul_H1_eq hp)
  have h3z : (p : ZMod (p ^ 5)) ^ 3 * h3 p (p - 1) = 0 :=
    mul_p3_eq_zero_of_cast2_eq_zero hp (cast2_H3 hp hp7)
  have h4z : (p : ZMod (p ^ 5)) ^ 4 * h4 p (p - 1) = 0 :=
    mul_p4_eq_zero_of_cast1_eq_zero hp (cast1_H4 hp hp7)
  have hp5 := p_pow_five_eq_zero p
  linear_combination h - h3z - h4z - (∑ k ∈ Ico 1 p, (inv5 p k) ^ 5) * hp5

private lemma p2_mul_H11 (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 2 * h11 p (p - 1) = (p : ZMod (p ^ 5)) * h1 p (p - 1) := by
  rcases exists_mul_p2_of_cast2_eq_zero hp (cast2_H1 hp hp7) with ⟨a1, ha1⟩
  have h2 := two_mul_h11 p (p - 1)
  have hH2 := p2_mul_H2 hp hp7
  have hp5 := p_pow_five_eq_zero p
  apply mul_left_cancel_small hp hp7 (c := 2) (by omega) (by omega)
  have hH1sq : (p : ZMod (p ^ 5)) ^ 2 * (h1 p (p - 1)) ^ 2 = 0 := by
    rw [ha1]
    linear_combination (p : ZMod (p ^ 5)) * a1 ^ 2 * hp5
  linear_combination (p : ZMod (p ^ 5)) ^ 2 * h2 + hH1sq - hH2

private lemma cast2_H111 (hp : p.Prime) (hp7 : 7 ≤ p) : cast2 p (h111 p (p - 1)) = 0 := by
  rcases exists_mul_p2_of_cast2_eq_zero hp (cast2_H1 hp hp7) with ⟨a1, ha1⟩
  rcases exists_mul_p_of_cast1_eq_zero hp (cast1_H2 hp hp7) with ⟨a2, ha2⟩
  rcases exists_mul_p2_of_cast2_eq_zero hp (cast2_H3 hp hp7) with ⟨a3, ha3⟩
  have h6eq : ∃ b : ZMod (p ^ 5), 6 * h111 p (p - 1) = (p : ZMod (p ^ 5)) ^ 2 * b := by
    rw [six_mul_h111, ha1, ha2, ha3]
    refine ⟨(p : ZMod (p ^ 5)) ^ 4 * a1 ^ 3 - 3 * (p : ZMod (p ^ 5)) * a1 * a2 + 2 * a3, ?_⟩
    ring
  have hc2 : cast2 p (6 * h111 p (p - 1)) = 0 := cast2_eq_zero_of_exists_mul_p2 h6eq
  rw [map_mul, map_ofNat] at hc2
  have hu6 : IsUnit ((6 : ℕ) : ZMod (p ^ 2)) := by
    rw [ZMod.isUnit_iff_coprime]
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm.pow_right 2
  exact hu6.mul_left_cancel (by simpa using hc2)

private lemma p3_mul_H111 (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 3 * h111 p (p - 1) = 0 :=
  mul_p3_eq_zero_of_cast2_eq_zero hp (cast2_H111 hp hp7)

private lemma cast1_H1111 (hp : p.Prime) (hp7 : 7 ≤ p) : cast1 p (h1111 p (p - 1)) = 0 := by
  have h24 := congrArg (cast1 p) (twentyfour_mul_h1111 p (p - 1))
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat,
    cast1_H1 hp hp7, cast1_H2 hp hp7, cast1_H3 hp hp7, cast1_H4 hp hp7] at h24
  have : Fact p.Prime := ⟨hp⟩
  have h24ne : (24 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 24 := (ZMod.natCast_eq_zero_iff 24 p).mp (by simpa using h0)
    have : p ≤ 24 := Nat.le_of_dvd (by omega) hdvd
    have hprime_cases : p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 := by
      have := hp.eq_two_or_odd
      interval_cases p <;> simp_all [Nat.Prime]
    rcases hprime_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have : (24 : ZMod p) * cast1 p (h1111 p (p - 1)) = 0 := by simpa using h24
  exact (mul_eq_zero.mp this).resolve_left h24ne

private lemma p4_mul_H1111 (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 4 * h1111 p (p - 1) = 0 :=
  mul_p4_eq_zero_of_cast1_eq_zero hp (cast1_H1111 hp hp7)

private lemma cast1_H22 (hp : p.Prime) (hp7 : 7 ≤ p) : cast1 p (h22 p (p - 1)) = 0 := by
  have h2 := congrArg (cast1 p) (two_mul_h22 p (p - 1))
  simp only [map_mul, map_sub, map_pow, map_ofNat, cast1_H2 hp hp7, cast1_H4 hp hp7] at h2
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have : (2 : ZMod p) * cast1 p (h22 p (p - 1)) = 0 := by simpa using h2
  exact (mul_eq_zero.mp this).resolve_left h2ne

private lemma p4_mul_H22 (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 4 * h22 p (p - 1) = 0 :=
  mul_p4_eq_zero_of_cast1_eq_zero hp (cast1_H22 hp hp7)

private lemma cast1_H31_eq_H13 (hp : p.Prime) :
    cast1 p (h31 p (p - 1)) = cast1 p (h13 p (p - 1)) := by
  rw [h31, h13, Ico_one_p_eq hp]
  simp only [h1, h3, map_sum, map_mul, map_pow]
  rw [show (∑ k ∈ Ico 1 p, cast1 p (inv5 p k) ^ 3 * ∑ u ∈ Ico 1 (k - 1 + 1), cast1 p (inv5 p u)) =
      ∑ k ∈ Ico 1 p, ∑ u ∈ Ico 1 k, cast1 p (inv5 p k) ^ 3 * cast1 p (inv5 p u) from by
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
    rw [show k - 1 + 1 = k by omega, Finset.mul_sum]]
  rw [show (∑ k ∈ Ico 1 p, cast1 p (inv5 p k) * ∑ u ∈ Ico 1 (k - 1 + 1), cast1 p (inv5 p u) ^ 3) =
      ∑ k ∈ Ico 1 p, ∑ u ∈ Ico 1 k, cast1 p (inv5 p k) * cast1 p (inv5 p u) ^ 3 from by
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
    rw [show k - 1 + 1 = k by omega, Finset.mul_sum]]
  -- Swap outer/inner sum via Finset.sum_sigma'
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨p - x.2, p - x.1⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_sigma, mem_Ico] at hx ⊢; omega
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [mem_sigma, mem_Ico] at hx₁ hx₂
    have h1 : p - x₁.2 = p - x₂.2 := congrArg Sigma.fst heq
    have h2 : p - x₁.1 = p - x₂.1 := by
      have := congrArg Sigma.snd heq
      simpa using this
    exact sigma2_ext (by omega) (by omega)
  · intro y hy
    simp only [mem_sigma, mem_Ico] at hy
    refine ⟨⟨p - y.2, p - y.1⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_Ico]; omega
    · exact sigma2_ext (by dsimp only; omega) (by dsimp only; omega)
  · intro x hx
    simp only [mem_sigma, mem_Ico] at hx
    dsimp only
    rw [cast1_inv5_sub hp (by omega) (by omega), cast1_inv5_sub hp (by omega) (by omega)]
    ring

private lemma cast1_H31 (hp : p.Prime) (hp7 : 7 ≤ p) : cast1 p (h31 p (p - 1)) = 0 := by
  have hsum := congrArg (cast1 p) (h31_add_h13 p (p - 1))
  simp only [map_add, map_sub, map_mul, cast1_H3 hp hp7, cast1_H1 hp hp7, cast1_H4 hp hp7] at hsum
  rw [← cast1_H31_eq_H13 hp] at hsum
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have : (2 : ZMod p) * cast1 p (h31 p (p - 1)) = 0 := by
    linear_combination hsum
  exact (mul_eq_zero.mp this).resolve_left h2ne

private lemma cast1_H13 (hp : p.Prime) (hp7 : 7 ≤ p) : cast1 p (h13 p (p - 1)) = 0 := by
  rw [← cast1_H31_eq_H13 hp]
  exact cast1_H31 hp hp7

private lemma p4_mul_H31 (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 4 * h31 p (p - 1) = 0 :=
  mul_p4_eq_zero_of_cast1_eq_zero hp (cast1_H31 hp hp7)

private lemma p4_mul_H13 (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 4 * h13 p (p - 1) = 0 :=
  mul_p4_eq_zero_of_cast1_eq_zero hp (cast1_H13 hp hp7)

/-! Partial-fraction simplex sums in `ZMod (p ^ 5)`. -/

private lemma sum_inv_pair (hp : p.Prime) {s : ℕ} (hs1 : 1 ≤ s) (hsp : s < p) :
    ∑ i ∈ Ico 1 s, inv5 p i * inv5 p (s - i) = 2 * inv5 p s * h1 p (s - 1) := by
  have hpt : ∀ i ∈ Ico 1 s, inv5 p i * inv5 p (s - i) =
      inv5 p s * (inv5 p i + inv5 p (s - i)) := by
    intro i hi
    have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
    have his : i < s := (mem_Ico.mp hi).2
    have hsi1 : 1 ≤ s - i := by omega
    have hsip : s - i < p := by omega
    have hadd : (i : ZMod (p ^ 5)) + ((s - i : ℕ) : ZMod (p ^ 5)) = (s : ZMod (p ^ 5)) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le (le_of_lt his)]
    calc
      inv5 p i * inv5 p (s - i)
        = (inv5 p s * (s : ZMod (p ^ 5))) * (inv5 p i * inv5 p (s - i)) := by
          rw [inv5_mul_cancel hp hs1 hsp, one_mul]
      _ = inv5 p s * (((i : ZMod (p ^ 5)) * inv5 p i) * inv5 p (s - i) +
            inv5 p i * (((s - i : ℕ) : ZMod (p ^ 5)) * inv5 p (s - i))) := by
          rw [← hadd]; ring
      _ = inv5 p s * (inv5 p i + inv5 p (s - i)) := by
          rw [mul_inv5_cancel hp hi1 (lt_trans his hsp), mul_inv5_cancel hp hsi1 hsip]; ring
  rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hrev : ∑ i ∈ Ico 1 s, inv5 p (s - i) = ∑ i ∈ Ico 1 s, inv5 p i := by
    refine Finset.sum_bij (fun i _ => s - i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [mem_Ico] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ heq; simp only [mem_Ico] at hi₁ hi₂; omega
    · intro i hi; simp only [mem_Ico] at hi
      exact ⟨s - i, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i _; rfl
  rw [hrev, h1, show s - 1 + 1 = s by omega]
  ring

private lemma sum_inv_triple (hp : p.Prime) {s : ℕ} (hs1 : 1 ≤ s) (hsp : s < p) :
    ∑ i ∈ Ico 1 s, ∑ j ∈ Ico 1 (s - i), inv5 p i * inv5 p j * inv5 p (s - i - j) =
      6 * inv5 p s * h11 p (s - 1) := by
  have hpt : ∀ i ∈ Ico 1 s, ∀ j ∈ Ico 1 (s - i),
      inv5 p i * inv5 p j * inv5 p (s - i - j) =
        inv5 p s * (inv5 p j * inv5 p (s - i - j) +
          inv5 p i * inv5 p (s - i - j) + inv5 p i * inv5 p j) := by
    intro i hi j hj
    have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
    have his : i < s := (mem_Ico.mp hi).2
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    have hjsi : j < s - i := (mem_Ico.mp hj).2
    have hk1 : 1 ≤ s - i - j := by omega
    have hadd : (i : ZMod (p ^ 5)) + (j : ZMod (p ^ 5)) + ((s - i - j : ℕ) : ZMod (p ^ 5)) =
        (s : ZMod (p ^ 5)) := by
      rw [← Nat.cast_add, ← Nat.cast_add]
      congr 1; omega
    calc
      inv5 p i * inv5 p j * inv5 p (s - i - j)
        = (inv5 p s * (s : ZMod (p ^ 5))) * (inv5 p i * inv5 p j * inv5 p (s - i - j)) := by
          rw [inv5_mul_cancel hp hs1 hsp, one_mul]
      _ = inv5 p s * (((i : ZMod (p ^ 5)) * inv5 p i) * inv5 p j * inv5 p (s - i - j) +
            inv5 p i * ((j : ZMod (p ^ 5)) * inv5 p j) * inv5 p (s - i - j) +
            inv5 p i * inv5 p j * (((s - i - j : ℕ) : ZMod (p ^ 5)) * inv5 p (s - i - j))) := by
          rw [← hadd]; ring
      _ = _ := by
          rw [mul_inv5_cancel hp hi1 (lt_trans his hsp),
              mul_inv5_cancel hp hj1 (by omega),
              mul_inv5_cancel hp hk1 (by omega)]
          ring
  have hsplit : ∑ i ∈ Ico 1 s, ∑ j ∈ Ico 1 (s - i), inv5 p i * inv5 p j * inv5 p (s - i - j) =
      inv5 p s * (
        (∑ i ∈ Ico 1 s, ∑ j ∈ Ico 1 (s - i), inv5 p j * inv5 p (s - i - j)) +
        (∑ i ∈ Ico 1 s, ∑ j ∈ Ico 1 (s - i), inv5 p i * inv5 p (s - i - j)) +
        (∑ i ∈ Ico 1 s, ∑ j ∈ Ico 1 (s - i), inv5 p i * inv5 p j)) := by
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [hpt i hi j hj]; ring
  -- All three inner double sums equal ∑ u ∈ Ico 1 s, ∑ a ∈ Ico 1 u, inv5 a * inv5 (u - a)
  set T : ZMod (p ^ 5) := ∑ u ∈ Ico 1 s, ∑ a ∈ Ico 1 u, inv5 p a * inv5 p (u - a)
  have hA : ∑ i ∈ Ico 1 s, ∑ j ∈ Ico 1 (s - i), inv5 p j * inv5 p (s - i - j) = T := by
    refine Finset.sum_bij (fun i _ => s - i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [mem_Ico] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ heq; simp only [mem_Ico] at hi₁ hi₂; omega
    · intro u hu; simp only [mem_Ico] at hu
      exact ⟨s - u, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i _; rfl
  have hB : ∑ i ∈ Ico 1 s, ∑ j ∈ Ico 1 (s - i), inv5 p i * inv5 p (s - i - j) =
      ∑ i ∈ Ico 1 s, ∑ j ∈ Ico 1 (s - i), inv5 p i * inv5 p j := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    refine Finset.sum_bij (fun j _ => s - i - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_Ico] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ heq; simp only [mem_Ico] at hj₁ hj₂; omega
    · intro k hk; simp only [mem_Ico] at hk
      exact ⟨s - i - k, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j _; rfl
  have hC : ∑ i ∈ Ico 1 s, ∑ j ∈ Ico 1 (s - i), inv5 p i * inv5 p j = T := by
    dsimp only [T]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ ?_
    · intro x hx; simp only [mem_sigma, mem_Ico] at hx ⊢; omega
    · intro x₁ hx₁ x₂ hx₂ heq
      have hfst : x₁.1 + x₁.2 = x₂.1 + x₂.2 := congrArg Sigma.fst heq
      have hsnd : x₁.1 = x₂.1 := by simpa using congrArg Sigma.snd heq
      exact sigma2_ext (by omega) (by omega)
    · intro y hy; simp only [mem_sigma, mem_Ico] at hy
      refine ⟨⟨y.2, y.1 - y.2⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_Ico]; omega
      · exact sigma2_ext (by dsimp only; omega) rfl
    · intro x _; dsimp only; rw [Nat.add_sub_cancel_left]
  have hT : T = 2 * h11 p (s - 1) := by
    have : T = ∑ u ∈ Ico 1 s, 2 * inv5 p u * h1 p (u - 1) := by
      refine Finset.sum_congr rfl ?_
      intro u hu
      exact sum_inv_pair hp (mem_Ico.mp hu).1 (lt_trans (mem_Ico.mp hu).2 hsp)
    rw [this, h11, show s - 1 + 1 = s by omega, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro u _; ring
  rw [hsplit, hA, hB, hC, hT]
  ring

private lemma p_mul_sum_inv_quad_eq_p (hp : p.Prime) :
    (p : ZMod (p ^ 5)) *
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
        inv5 p i * inv5 p j * inv5 p k * inv5 p (p - i - j - k)) =
      24 * h111 p (p - 1) := by
  have hpt : ∀ i ∈ Ico 1 p, ∀ j ∈ Ico 1 (p - i), ∀ k ∈ Ico 1 (p - i - j),
      (p : ZMod (p ^ 5)) * (inv5 p i * inv5 p j * inv5 p k * inv5 p (p - i - j - k)) =
        inv5 p j * inv5 p k * inv5 p (p - i - j - k) +
        inv5 p i * inv5 p k * inv5 p (p - i - j - k) +
        inv5 p i * inv5 p j * inv5 p (p - i - j - k) +
        inv5 p i * inv5 p j * inv5 p k := by
    intro i hi j hj k hk
    have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
    have hip : i < p := (mem_Ico.mp hi).2
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    have hjpi : j < p - i := (mem_Ico.mp hj).2
    have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
    have hkpij : k < p - i - j := (mem_Ico.mp hk).2
    have hl1 : 1 ≤ p - i - j - k := by omega
    have hadd : (i : ZMod (p ^ 5)) + (j : ZMod (p ^ 5)) + (k : ZMod (p ^ 5)) +
        ((p - i - j - k : ℕ) : ZMod (p ^ 5)) = (p : ZMod (p ^ 5)) := by
      rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add]
      congr 1; omega
    calc
      (p : ZMod (p ^ 5)) * (inv5 p i * inv5 p j * inv5 p k * inv5 p (p - i - j - k))
        = ((i : ZMod (p ^ 5)) * inv5 p i) * inv5 p j * inv5 p k * inv5 p (p - i - j - k) +
          inv5 p i * ((j : ZMod (p ^ 5)) * inv5 p j) * inv5 p k * inv5 p (p - i - j - k) +
          inv5 p i * inv5 p j * ((k : ZMod (p ^ 5)) * inv5 p k) * inv5 p (p - i - j - k) +
          inv5 p i * inv5 p j * inv5 p k *
            (((p - i - j - k : ℕ) : ZMod (p ^ 5)) * inv5 p (p - i - j - k)) := by
          rw [← hadd]; ring
      _ = _ := by
          rw [mul_inv5_cancel hp hi1 hip,
              mul_inv5_cancel hp hj1 (by omega),
              mul_inv5_cancel hp hk1 (by omega),
              mul_inv5_cancel hp hl1 (by omega)]
          ring
  -- Define S3 = ∑_{i+j+k < p} inv i * inv j * inv k
  set S3 : ZMod (p ^ 5) :=
    ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j), inv5 p i * inv5 p j * inv5 p k
  have hsplit : (p : ZMod (p ^ 5)) *
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
        inv5 p i * inv5 p j * inv5 p k * inv5 p (p - i - j - k)) =
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
        inv5 p j * inv5 p k * inv5 p (p - i - j - k)) +
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
        inv5 p i * inv5 p k * inv5 p (p - i - j - k)) +
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
        inv5 p i * inv5 p j * inv5 p (p - i - j - k)) + S3 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k hk => hpt i hi j hj k hk)
  -- All three sums equal S3 by reindexing (i, j, k, l) with i + j + k + l = p
  have hT3 : ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
      inv5 p i * inv5 p j * inv5 p (p - i - j - k) = S3 := by
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    refine Finset.sum_bij (fun k _ => p - i - j - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_Ico] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; simp only [mem_Ico] at hk₁ hk₂; omega
    · intro k hk; simp only [mem_Ico] at hk
      exact ⟨p - i - j - k, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k _; rfl
  have hT2 : ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
      inv5 p i * inv5 p k * inv5 p (p - i - j - k) = S3 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ⟨x.2, p - i - x.1 - x.2⟩) ?_ ?_ ?_ ?_
    · intro x hx; simp only [mem_sigma, mem_Ico] at hx ⊢; omega
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [mem_sigma, mem_Ico] at hx₁ hx₂
      have h1 : x₁.2 = x₂.2 := congrArg Sigma.fst heq
      have h2 : p - i - x₁.1 - x₁.2 = p - i - x₂.1 - x₂.2 := by simpa using congrArg Sigma.snd heq
      exact sigma2_ext (by omega) (by omega)
    · intro y hy; simp only [mem_sigma, mem_Ico] at hy
      refine ⟨⟨p - i - y.1 - y.2, y.1⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_Ico]; omega
      · exact sigma2_ext rfl (by dsimp only; omega)
    · intro x _; rfl
  have hT1 : ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
      inv5 p j * inv5 p k * inv5 p (p - i - j - k) = S3 := by
    dsimp only [S3]
    rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ⟨⟨x.1.2, x.2⟩, p - x.1.1 - x.1.2 - x.2⟩) ?_ ?_ ?_ ?_
    · intro x hx; simp only [mem_sigma, mem_Ico] at hx ⊢; omega
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [mem_sigma, mem_Ico] at hx₁ hx₂
      have h1 : x₁.1.2 = x₂.1.2 := congrArg (fun z => z.1.1) heq
      have h2 : x₁.2 = x₂.2 := congrArg (fun z => z.1.2) heq
      have h3 : p - x₁.1.1 - x₁.1.2 - x₁.2 = p - x₂.1.1 - x₂.1.2 - x₂.2 := by
        simpa using congrArg Sigma.snd heq
      exact sigma3_ext (by omega) (by omega) (by omega)
    · intro y hy; simp only [mem_sigma, mem_Ico] at hy
      refine ⟨⟨⟨p - y.1.1 - y.1.2 - y.2, y.1.1⟩, y.1.2⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_Ico]; omega
      · exact sigma3_ext rfl rfl (by dsimp only; omega)
    · intro x _; rfl
  -- Evaluate S3 by grouping by s = i + j + k ∈ Ico 1 p
  have hS3 : S3 = 6 * h111 p (p - 1) := by
    have hgroup : S3 = ∑ s ∈ Ico 1 p, ∑ i ∈ Ico 1 s, ∑ j ∈ Ico 1 (s - i),
        inv5 p i * inv5 p j * inv5 p (s - i - j) := by
      simp only [S3]
      rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨⟨x.1.1 + x.1.2 + x.2, x.1.1⟩, x.1.2⟩) ?_ ?_ ?_ ?_
      · intro x hx; simp only [mem_sigma, mem_Ico] at hx ⊢; omega
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [mem_sigma, mem_Ico] at hx₁ hx₂
        have hsum : x₁.1.1 + x₁.1.2 + x₁.2 = x₂.1.1 + x₂.1.2 + x₂.2 :=
          congrArg (fun z => z.1.1) heq
        have hi : x₁.1.1 = x₂.1.1 := congrArg (fun z => z.1.2) heq
        have hj : x₁.1.2 = x₂.1.2 := by simpa using congrArg Sigma.snd heq
        exact sigma3_ext (by omega) (by omega) (by omega)
      · intro y hy; simp only [mem_sigma, mem_Ico] at hy
        refine ⟨⟨⟨y.1.2, y.2⟩, y.1.1 - y.1.2 - y.2⟩, ?_, ?_⟩
        · simp only [mem_sigma, mem_Ico]; omega
        · exact sigma3_ext (by dsimp only; omega) rfl rfl
      · intro x _; dsimp only; congr 2; omega
    rw [hgroup]
    have : ∑ s ∈ Ico 1 p, ∑ i ∈ Ico 1 s, ∑ j ∈ Ico 1 (s - i),
        inv5 p i * inv5 p j * inv5 p (s - i - j) =
        ∑ s ∈ Ico 1 p, 6 * inv5 p s * h11 p (s - 1) := by
      refine Finset.sum_congr rfl ?_
      intro s hs
      exact sum_inv_triple hp (mem_Ico.mp hs).1 (mem_Ico.mp hs).2
    rw [this, h111, Ico_one_p_eq hp, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro s _; ring
  rw [hsplit, hT1, hT2, hT3, hS3]
  ring

private lemma cast1_sum_inv_quad_eq_p (hp : p.Prime) (hp7 : 7 ≤ p) :
    cast1 p (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
      inv5 p i * inv5 p j * inv5 p k * inv5 p (p - i - j - k)) = 0 := by
  apply cast1_eq_zero_of_p_mul_cast2_eq_zero hp
  have h := congrArg (cast2 p) (p_mul_sum_inv_quad_eq_p hp)
  simp only [map_mul, map_natCast, map_ofNat] at h
  rw [h, cast2_H111 hp hp7, mul_zero]

private lemma cast1_H211 (hp : p.Prime) (hp7 : 7 ≤ p) : cast1 p (h211 p (p - 1)) = 0 := by
  have hq := cast1_sum_inv_quad_eq_p hp hp7
  -- Rewrite the quadruple sum grouped by s = i + j + k ∈ Ico 1 p
  have hgroup : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
        inv5 p i * inv5 p j * inv5 p k * inv5 p (p - i - j - k)) =
      ∑ s ∈ Ico 1 p, inv5 p (p - s) *
        (∑ i ∈ Ico 1 s, ∑ j ∈ Ico 1 (s - i), inv5 p i * inv5 p j * inv5 p (s - i - j)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ⟨⟨x.1.1 + x.1.2 + x.2, x.1.1⟩, x.1.2⟩) ?_ ?_ ?_ ?_
    · intro x hx; simp only [mem_sigma, mem_Ico] at hx ⊢; omega
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [mem_sigma, mem_Ico] at hx₁ hx₂
      have hsum : x₁.1.1 + x₁.1.2 + x₁.2 = x₂.1.1 + x₂.1.2 + x₂.2 :=
        congrArg (fun z => z.1.1) heq
      have hi : x₁.1.1 = x₂.1.1 := congrArg (fun z => z.1.2) heq
      have hj : x₁.1.2 = x₂.1.2 := by simpa using congrArg Sigma.snd heq
      exact sigma3_ext (by omega) (by omega) (by omega)
    · intro y hy; simp only [mem_sigma, mem_Ico] at hy
      refine ⟨⟨⟨y.1.2, y.2⟩, y.1.1 - y.1.2 - y.2⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_Ico]; omega
      · exact sigma3_ext (by dsimp only; omega) rfl rfl
    · intro x _; dsimp only
      have h1 : x.1.1 + x.1.2 + x.2 - x.1.1 - x.1.2 = x.2 := by omega
      have h2 : p - (x.1.1 + x.1.2 + x.2) = p - x.1.1 - x.1.2 - x.2 := by omega
      rw [h1, h2]; ring
  rw [hgroup] at hq
  have hcast : cast1 p (∑ s ∈ Ico 1 p, inv5 p (p - s) *
        (∑ i ∈ Ico 1 s, ∑ j ∈ Ico 1 (s - i), inv5 p i * inv5 p j * inv5 p (s - i - j))) =
      -6 * cast1 p (h211 p (p - 1)) := by
    have hstep : (∑ s ∈ Ico 1 p, inv5 p (p - s) *
        (∑ i ∈ Ico 1 s, ∑ j ∈ Ico 1 (s - i), inv5 p i * inv5 p j * inv5 p (s - i - j))) =
        ∑ s ∈ Ico 1 p, inv5 p (p - s) * (6 * inv5 p s * h11 p (s - 1)) := by
      refine Finset.sum_congr rfl ?_
      intro s hs
      rw [sum_inv_triple hp (mem_Ico.mp hs).1 (mem_Ico.mp hs).2]
    rw [hstep, h211, Ico_one_p_eq hp]
    simp only [map_sum, map_mul, map_pow, map_ofNat, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro s hs
    rw [cast1_inv5_sub hp (mem_Ico.mp hs).1 (mem_Ico.mp hs).2]
    ring
  rw [hcast] at hq
  have : Fact p.Prime := ⟨hp⟩
  have h6ne : (-6 : ZMod p) ≠ 0 := by
    intro h0
    have h6 : (6 : ZMod p) = 0 := by linear_combination -h0
    have hdvd : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp (by simpa using h6)
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  exact (mul_eq_zero.mp hq).resolve_left h6ne

private lemma cast1_H112_eq_H211 (hp : p.Prime) :
    cast1 p (h112 p (p - 1)) = cast1 p (h211 p (p - 1)) := by
  rw [h112, h211, Ico_one_p_eq hp]
  have hLHS : cast1 p (∑ k ∈ Ico 1 p, inv5 p k * h12 p (k - 1)) =
      ∑ k ∈ Ico 1 p, ∑ j ∈ Ico 1 k, ∑ i ∈ Ico 1 j,
        cast1 p (inv5 p k) * cast1 p (inv5 p j) * cast1 p (inv5 p i) ^ 2 := by
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
    rw [h12, show k - 1 + 1 = k by omega, map_mul, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    rw [h2, show j - 1 + 1 = j by omega, map_mul, map_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [map_pow]; ring
  have hRHS : cast1 p (∑ k ∈ Ico 1 p, (inv5 p k) ^ 2 * h11 p (k - 1)) =
      ∑ k ∈ Ico 1 p, ∑ j ∈ Ico 1 k, ∑ i ∈ Ico 1 j,
        cast1 p (inv5 p k) ^ 2 * cast1 p (inv5 p j) * cast1 p (inv5 p i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
    rw [h11, show k - 1 + 1 = k by omega, map_mul, map_pow, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    rw [h1, show j - 1 + 1 = j by omega, map_mul, map_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _; ring
  rw [hLHS, hRHS]
  rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨⟨p - x.2, p - x.1.2⟩, p - x.1.1⟩) ?_ ?_ ?_ ?_
  · intro x hx; simp only [mem_sigma, mem_Ico] at hx ⊢; omega
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [mem_sigma, mem_Ico] at hx₁ hx₂
    have h1 : p - x₁.2 = p - x₂.2 := congrArg (fun z => z.1.1) heq
    have h2 : p - x₁.1.2 = p - x₂.1.2 := congrArg (fun z => z.1.2) heq
    have h3 : p - x₁.1.1 = p - x₂.1.1 := by simpa using congrArg Sigma.snd heq
    exact sigma3_ext (by omega) (by omega) (by omega)
  · intro y hy; simp only [mem_sigma, mem_Ico] at hy
    refine ⟨⟨⟨p - y.2, p - y.1.2⟩, p - y.1.1⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_Ico]; omega
    · exact sigma3_ext (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  · intro x hx
    simp only [mem_sigma, mem_Ico] at hx
    dsimp only
    rw [cast1_inv5_sub hp (by omega) (by omega),
        cast1_inv5_sub hp (by omega) (by omega),
        cast1_inv5_sub hp (by omega) (by omega)]
    ring

private lemma cast1_H112 (hp : p.Prime) (hp7 : 7 ≤ p) : cast1 p (h112 p (p - 1)) = 0 := by
  rw [cast1_H112_eq_H211 hp]
  exact cast1_H211 hp hp7

private lemma cast1_H121 (hp : p.Prime) (hp7 : 7 ≤ p) : cast1 p (h121 p (p - 1)) = 0 := by
  have h := congrArg (cast1 p) (h2_mul_h11 p (p - 1))
  simp only [map_mul, map_add, cast1_H2 hp hp7, zero_mul,
    cast1_H211 hp hp7, cast1_H112 hp hp7, cast1_H31 hp hp7, cast1_H13 hp hp7] at h
  linear_combination -h

private lemma p4_mul_H211 (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 4 * h211 p (p - 1) = 0 :=
  mul_p4_eq_zero_of_cast1_eq_zero hp (cast1_H211 hp hp7)

private lemma p4_mul_H112 (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 4 * h112 p (p - 1) = 0 :=
  mul_p4_eq_zero_of_cast1_eq_zero hp (cast1_H112 hp hp7)

private lemma p4_mul_H121 (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 4 * h121 p (p - 1) = 0 :=
  mul_p4_eq_zero_of_cast1_eq_zero hp (cast1_H121 hp hp7)

/-! Prefix reversal for `h1 (p - 1 - i)` and the key identity `p^3 * H21 = -3 * p * H1`. -/

private lemma h1_rev_prefix (hp : p.Prime) {i : ℕ} (hi1 : 1 ≤ i) (hip : i < p) :
    h1 p (p - 1 - i) = h1 p (p - 1) + h1 p i + (p : ZMod (p ^ 5)) * h2 p i +
      (p : ZMod (p ^ 5)) ^ 2 * h3 p i + (p : ZMod (p ^ 5)) ^ 3 * h4 p i +
      (p : ZMod (p ^ 5)) ^ 4 * (∑ t ∈ Ico 1 (i + 1), (inv5 p t) ^ 5) := by
  have hsplit : h1 p (p - 1) = h1 p (p - 1 - i) + ∑ t ∈ Ico (p - i) p, inv5 p t := by
    rw [h1, h1, Ico_one_p_eq hp, show p - 1 - i + 1 = p - i by omega]
    exact (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
  have htail : ∑ t ∈ Ico (p - i) p, inv5 p t = ∑ t ∈ Ico 1 (i + 1), inv5 p (p - t) := by
    refine Finset.sum_bij (fun t _ => p - t) ?_ ?_ ?_ ?_
    · intro t ht; simp only [mem_Ico] at ht ⊢; omega
    · intro t₁ ht₁ t₂ ht₂ heq; simp only [mem_Ico] at ht₁ ht₂; omega
    · intro u hu; simp only [mem_Ico] at hu
      exact ⟨p - u, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht; simp only [mem_Ico] at ht; congr 1; omega
  have hneg : ∑ t ∈ Ico 1 (i + 1), inv5 p (p - t) =
      -(h1 p i + (p : ZMod (p ^ 5)) * h2 p i +
        (p : ZMod (p ^ 5)) ^ 2 * h3 p i + (p : ZMod (p ^ 5)) ^ 3 * h4 p i +
        (p : ZMod (p ^ 5)) ^ 4 * (∑ t ∈ Ico 1 (i + 1), (inv5 p t) ^ 5)) := by
    rw [h1, h2, h3, h4]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro t ht
    rw [inv5_sub hp (mem_Ico.mp ht).1 (by have := (mem_Ico.mp ht).2; omega)]
    ring
  rw [htail, hneg] at hsplit
  linear_combination -hsplit

private lemma p2_mul_sum_inv_pair_lt (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 2 * (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p j) =
      -(p : ZMod (p ^ 5)) * h1 p (p - 1) - (p : ZMod (p ^ 5)) ^ 3 * h21 p (p - 1) := by
  have hinner : ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p j =
      ∑ i ∈ Ico 1 p, inv5 p i * h1 p (p - 1 - i) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hip : i < p := (mem_Ico.mp hi).2
    rw [← Finset.mul_sum, h1, show p - 1 - i + 1 = p - i by omega]
  rw [hinner, Finset.mul_sum]
  have hterm : ∀ i ∈ Ico 1 p,
      (p : ZMod (p ^ 5)) ^ 2 * (inv5 p i * h1 p (p - 1 - i)) =
        (p : ZMod (p ^ 5)) ^ 2 * (inv5 p i * h1 p (p - 1)) +
        (p : ZMod (p ^ 5)) ^ 2 * (inv5 p i * h1 p (i - 1) + (inv5 p i) ^ 2) +
        (p : ZMod (p ^ 5)) ^ 3 * (inv5 p i * h2 p (i - 1) + (inv5 p i) ^ 3) +
        (p : ZMod (p ^ 5)) ^ 4 * (inv5 p i * h3 p (i - 1) + (inv5 p i) ^ 4) := by
    intro i hi
    have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
    have hip : i < p := (mem_Ico.mp hi).2
    rw [h1_rev_prefix hp hi1 hip]
    have hs1 : h1 p i = h1 p (i - 1) + inv5 p i := by
      simpa [Nat.sub_add_cancel hi1] using h1_succ p (i - 1)
    have hs2 : h2 p i = h2 p (i - 1) + (inv5 p i) ^ 2 := by
      simpa [Nat.sub_add_cancel hi1] using h2_succ p (i - 1)
    have hs3 : h3 p i = h3 p (i - 1) + (inv5 p i) ^ 3 := by
      simpa [Nat.sub_add_cancel hi1] using h3_succ p (i - 1)
    rw [hs1, hs2, hs3]
    have hp5 := p_pow_five_eq_zero p
    linear_combination
      (inv5 p i * h4 p i + (p : ZMod (p ^ 5)) * inv5 p i *
        (∑ t ∈ Ico 1 (i + 1), (inv5 p t) ^ 5)) * hp5
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Ico_one_p_eq hp]
  change (p : ZMod (p ^ 5)) ^ 2 * (h1 p (p - 1) * h1 p (p - 1)) +
    (p : ZMod (p ^ 5)) ^ 2 * (h11 p (p - 1) + h2 p (p - 1)) +
    (p : ZMod (p ^ 5)) ^ 3 * (h12 p (p - 1) + h3 p (p - 1)) +
    (p : ZMod (p ^ 5)) ^ 4 * (h13 p (p - 1) + h4 p (p - 1)) = _
  rcases exists_mul_p2_of_cast2_eq_zero hp (cast2_H1 hp hp7) with ⟨a1, ha1⟩
  rcases exists_mul_p_of_cast1_eq_zero hp (cast1_H2 hp hp7) with ⟨a2, ha2⟩
  have hp5 := p_pow_five_eq_zero p
  have h1sq : (p : ZMod (p ^ 5)) ^ 2 * (h1 p (p - 1) * h1 p (p - 1)) = 0 := by
    rw [ha1]; linear_combination (p : ZMod (p ^ 5)) * a1 ^ 2 * hp5
  have h12sum : (p : ZMod (p ^ 5)) ^ 3 * h12 p (p - 1) =
      -(p : ZMod (p ^ 5)) ^ 3 * h21 p (p - 1) := by
    have h2112 := h21_add_h12 p (p - 1)
    have h3z := mul_p3_eq_zero_of_cast2_eq_zero hp (cast2_H3 hp hp7)
    have h12z : (p : ZMod (p ^ 5)) ^ 3 * (h2 p (p - 1) * h1 p (p - 1)) = 0 := by
      rw [ha1, ha2]; linear_combination (p : ZMod (p ^ 5)) * a1 * a2 * hp5
    linear_combination (p : ZMod (p ^ 5)) ^ 3 * h2112 + h12z - h3z
  have h3z := mul_p3_eq_zero_of_cast2_eq_zero hp (cast2_H3 hp hp7)
  have h4z := mul_p4_eq_zero_of_cast1_eq_zero hp (cast1_H4 hp hp7)
  have h13z := p4_mul_H13 hp hp7
  have hH2 := p2_mul_H2 hp hp7
  have hH11 := p2_mul_H11 hp hp7
  linear_combination h1sq + hH11 + hH2 + h12sum + h3z + h13z + h4z

private lemma p_mul_sum_inv_triple_eq_p (hp : p.Prime) :
    (p : ZMod (p ^ 5)) *
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p j * inv5 p (p - i - j)) =
      3 * (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p j) := by
  have hpt : ∀ i ∈ Ico 1 p, ∀ j ∈ Ico 1 (p - i),
      (p : ZMod (p ^ 5)) * (inv5 p i * inv5 p j * inv5 p (p - i - j)) =
        inv5 p j * inv5 p (p - i - j) +
        inv5 p i * inv5 p (p - i - j) +
        inv5 p i * inv5 p j := by
    intro i hi j hj
    have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
    have hip : i < p := (mem_Ico.mp hi).2
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    have hjpi : j < p - i := (mem_Ico.mp hj).2
    have hk1 : 1 ≤ p - i - j := by omega
    have hadd : (i : ZMod (p ^ 5)) + (j : ZMod (p ^ 5)) + ((p - i - j : ℕ) : ZMod (p ^ 5)) =
        (p : ZMod (p ^ 5)) := by
      rw [← Nat.cast_add, ← Nat.cast_add]; congr 1; omega
    calc
      (p : ZMod (p ^ 5)) * (inv5 p i * inv5 p j * inv5 p (p - i - j))
        = ((i : ZMod (p ^ 5)) * inv5 p i) * inv5 p j * inv5 p (p - i - j) +
          inv5 p i * ((j : ZMod (p ^ 5)) * inv5 p j) * inv5 p (p - i - j) +
          inv5 p i * inv5 p j * (((p - i - j : ℕ) : ZMod (p ^ 5)) * inv5 p (p - i - j)) := by
          rw [← hadd]; ring
      _ = _ := by
          rw [mul_inv5_cancel hp hi1 hip,
              mul_inv5_cancel hp hj1 (by omega),
              mul_inv5_cancel hp hk1 (by omega)]
          ring
  set S2 : ZMod (p ^ 5) := ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p j
  have hsplit : (p : ZMod (p ^ 5)) *
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p j * inv5 p (p - i - j)) =
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p j * inv5 p (p - i - j)) +
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p (p - i - j)) + S2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j hj => hpt i hi j hj)
  have hB : ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p (p - i - j) = S2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_bij (fun j _ => p - i - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_Ico] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ heq; simp only [mem_Ico] at hj₁ hj₂; omega
    · intro k hk; simp only [mem_Ico] at hk
      exact ⟨p - i - k, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j _; rfl
  have hA : ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p j * inv5 p (p - i - j) = S2 := by
    dsimp only [S2]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ⟨x.2, p - x.1 - x.2⟩) ?_ ?_ ?_ ?_
    · intro x hx; simp only [mem_sigma, mem_Ico] at hx ⊢; omega
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [mem_sigma, mem_Ico] at hx₁ hx₂
      have h1 : x₁.2 = x₂.2 := congrArg Sigma.fst heq
      have h2 : p - x₁.1 - x₁.2 = p - x₂.1 - x₂.2 := by simpa using congrArg Sigma.snd heq
      exact sigma2_ext (by omega) (by omega)
    · intro y hy; simp only [mem_sigma, mem_Ico] at hy
      refine ⟨⟨p - y.1 - y.2, y.1⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_Ico]; omega
      · exact sigma2_ext rfl (by dsimp only; omega)
    · intro x _; rfl
  rw [hsplit, hA, hB]
  ring

private lemma p4_mul_sum_inv_triple_sq_eq_p (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 4 *
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p j * (inv5 p (p - i - j)) ^ 2) = 0 := by
  apply mul_p4_eq_zero_of_cast1_eq_zero hp
  have hgroup : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i),
        inv5 p i * inv5 p j * (inv5 p (p - i - j)) ^ 2) =
      ∑ s ∈ Ico 1 p, (inv5 p (p - s)) ^ 2 * (∑ i ∈ Ico 1 s, inv5 p i * inv5 p (s - i)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ ?_
    · intro x hx; simp only [mem_sigma, mem_Ico] at hx ⊢; omega
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : x₁.1 + x₁.2 = x₂.1 + x₂.2 := congrArg Sigma.fst heq
      have h2 : x₁.1 = x₂.1 := by simpa using congrArg Sigma.snd heq
      exact sigma2_ext (by omega) (by omega)
    · intro y hy; simp only [mem_sigma, mem_Ico] at hy
      refine ⟨⟨y.2, y.1 - y.2⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_Ico]; omega
      · exact sigma2_ext (by dsimp only; omega) rfl
    · intro x _; dsimp only
      rw [Nat.add_sub_cancel_left, show p - (x.1 + x.2) = p - x.1 - x.2 by omega]; ring
  rw [hgroup, map_sum]
  have hrew : ∑ s ∈ Ico 1 p, cast1 p ((inv5 p (p - s)) ^ 2 *
        (∑ i ∈ Ico 1 s, inv5 p i * inv5 p (s - i))) =
      2 * cast1 p (h31 p (p - 1)) := by
    rw [h31, Ico_one_p_eq hp, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro s hs
    have hs1 : 1 ≤ s := (mem_Ico.mp hs).1
    have hsp : s < p := (mem_Ico.mp hs).2
    rw [sum_inv_pair hp hs1 hsp, map_mul, map_pow, cast1_inv5_sub hp hs1 hsp]
    simp only [map_mul, map_pow, map_ofNat]
    ring
  rw [hrew, cast1_H31 hp hp7, mul_zero]

private lemma p3_mul_H21 (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 3 * h21 p (p - 1) = -3 * (p : ZMod (p ^ 5)) * h1 p (p - 1) := by
  -- 2 * p^3 * H21 = p^3 * ∑_{i+j<p} inv i * inv j * inv (i + j)
  have h2H21 : 2 * h21 p (p - 1) =
      ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p j * inv5 p (i + j) := by
    have hgroup : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p j * inv5 p (i + j)) =
        ∑ s ∈ Ico 1 p, inv5 p s * (∑ i ∈ Ico 1 s, inv5 p i * inv5 p (s - i)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ ?_
      · intro x hx; simp only [mem_sigma, mem_Ico] at hx ⊢; omega
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 : x₁.1 + x₁.2 = x₂.1 + x₂.2 := congrArg Sigma.fst heq
        have h2 : x₁.1 = x₂.1 := by simpa using congrArg Sigma.snd heq
        exact sigma2_ext (by omega) (by omega)
      · intro y hy; simp only [mem_sigma, mem_Ico] at hy
        refine ⟨⟨y.2, y.1 - y.2⟩, ?_, ?_⟩
        · simp only [mem_sigma, mem_Ico]; omega
        · exact sigma2_ext (by dsimp only; omega) rfl
      · intro x _; dsimp only; rw [Nat.add_sub_cancel_left]; ring
    rw [hgroup, h21, Ico_one_p_eq hp, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro s hs
    rw [sum_inv_pair hp (mem_Ico.mp hs).1 (mem_Ico.mp hs).2]
    ring
  -- Replace inv(i + j) = inv(p - (p - i - j)) using inv5_sub!
  have hexp : (p : ZMod (p ^ 5)) ^ 3 * (2 * h21 p (p - 1)) =
      -(p : ZMod (p ^ 5)) ^ 3 *
        (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p j * inv5 p (p - i - j)) -
      (p : ZMod (p ^ 5)) ^ 4 *
        (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i),
          inv5 p i * inv5 p j * (inv5 p (p - i - j)) ^ 2) := by
    rw [h2H21]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, neg_mul]
    refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => ?_))
    have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
    have hip : i < p := (mem_Ico.mp hi).2
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    have hjpi : j < p - i := (mem_Ico.mp hj).2
    have hk1 : 1 ≤ p - i - j := by omega
    have hkp : p - i - j < p := by omega
    have hij : i + j = p - (p - i - j) := by omega
    rw [hij, inv5_sub hp hk1 hkp]
    have hp5 := p_pow_five_eq_zero p
    set P : ZMod (p ^ 5) := (p : ZMod (p ^ 5))
    set u : ZMod (p ^ 5) := inv5 p (p - i - j)
    linear_combination
      -(inv5 p i * inv5 p j * (u ^ 3 + P * u ^ 4 + P ^ 2 * u ^ 5)) * hp5
  have htrip : (p : ZMod (p ^ 5)) ^ 3 *
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p j * inv5 p (p - i - j)) =
      -3 * (p : ZMod (p ^ 5)) * h1 p (p - 1) - 3 * (p : ZMod (p ^ 5)) ^ 3 * h21 p (p - 1) := by
    have h1 := congrArg (fun x => (p : ZMod (p ^ 5)) ^ 2 * x) (p_mul_sum_inv_triple_eq_p hp)
    have h2 := p2_mul_sum_inv_pair_lt hp hp7
    linear_combination h1 + 3 * h2
  have hsq := p4_mul_sum_inv_triple_sq_eq_p hp hp7
  linear_combination htrip - hexp + hsq

private lemma p3_mul_H12 (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 3 * h12 p (p - 1) = 3 * (p : ZMod (p ^ 5)) * h1 p (p - 1) := by
  rcases exists_mul_p2_of_cast2_eq_zero hp (cast2_H1 hp hp7) with ⟨a1, ha1⟩
  rcases exists_mul_p_of_cast1_eq_zero hp (cast1_H2 hp hp7) with ⟨a2, ha2⟩
  have hp5 := p_pow_five_eq_zero p
  have h2112 := h21_add_h12 p (p - 1)
  have h3z := mul_p3_eq_zero_of_cast2_eq_zero hp (cast2_H3 hp hp7)
  have h12z : (p : ZMod (p ^ 5)) ^ 3 * (h2 p (p - 1) * h1 p (p - 1)) = 0 := by
    rw [ha1, ha2]; linear_combination (p : ZMod (p ^ 5)) * a1 * a2 * hp5
  have h21 := p3_mul_H21 hp hp7
  linear_combination (p : ZMod (p ^ 5)) ^ 3 * h2112 + h12z - h3z - h21

private lemma p3_mul_sum_inv_triple_eq_p (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 3 *
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p j * inv5 p (p - i - j)) =
      6 * (p : ZMod (p ^ 5)) * h1 p (p - 1) := by
  have h1 := congrArg (fun x => (p : ZMod (p ^ 5)) ^ 2 * x) (p_mul_sum_inv_triple_eq_p hp)
  have h2 := p2_mul_sum_inv_pair_lt hp hp7
  have h21 := p3_mul_H21 hp hp7
  linear_combination h1 + 3 * h2 - 3 * h21

end HarmonicCongruences

/-! ## Section 4: Exact binomial formulas in `ZMod (p ^ 5)` -/

section BinomialFormulas

variable {p : ℕ}

private lemma isUnit_factorial_lt (hp : p.Prime) {k : ℕ} (hkp : k < p) :
    IsUnit ((k.factorial : ℕ) : ZMod (p ^ 5)) := by
  rw [ZMod.isUnit_iff_coprime]
  have hcop : Nat.Coprime k.factorial p := by
    rw [Nat.Coprime, Nat.gcd_comm]
    exact hp.coprime_iff_not_dvd.mpr (by
      intro hdvd
      have := hp.dvd_factorial.mp hdvd
      omega)
  exact hcop.pow_right 5

private lemma factorial_eq_prod_Ico (k : ℕ) :
    k.factorial = ∏ u ∈ Ico 1 (k + 1), u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Finset.prod_Ico_succ_top (by omega), ← ih, mul_comm]

private lemma choose_p_eq (hp : p.Prime) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    (p.choose k : ZMod (p ^ 5)) =
      (-1 : ZMod (p ^ 5)) ^ (k - 1) * (p : ZMod (p ^ 5)) * inv5 p k *
        ∏ u ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p u) := by
  apply (isUnit_factorial_lt hp hkp).mul_left_cancel
  have hdesc : (k.factorial : ZMod (p ^ 5)) * (p.choose k : ZMod (p ^ 5)) =
      ∏ i ∈ range k, ((p : ZMod (p ^ 5)) - (i : ZMod (p ^ 5))) := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl ?_
    intro i hi
    have hik : i < k := mem_range.mp hi
    exact Nat.cast_sub (by omega)
  rw [hdesc]
  -- Split range k = insert 0 (Ico 1 k)
  have hrange : range k = insert 0 (Ico 1 k) := by
    ext x; simp only [mem_range, mem_insert, mem_Ico]; omega
  rw [hrange, Finset.prod_insert (by simp)]
  have hfact : (k.factorial : ZMod (p ^ 5)) =
      (k : ZMod (p ^ 5)) * ∏ u ∈ Ico 1 k, (u : ZMod (p ^ 5)) := by
    rw [factorial_eq_prod_Ico, Finset.prod_Ico_succ_top (by omega), Nat.cast_mul, Nat.cast_prod,
        mul_comm]
  rw [hfact]
  have hprod : ∏ u ∈ Ico 1 k, ((p : ZMod (p ^ 5)) - (u : ZMod (p ^ 5))) =
      (-1 : ZMod (p ^ 5)) ^ (k - 1) * (∏ u ∈ Ico 1 k, (u : ZMod (p ^ 5))) *
        ∏ u ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p u) := by
    have hcard : (Ico 1 k).card = k - 1 := by simp
    rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro u hu
    have hu1 : 1 ≤ u := (mem_Ico.mp hu).1
    have hup : u < p := lt_trans (mem_Ico.mp hu).2 hkp
    have hinv := mul_inv5_cancel hp hu1 hup
    calc
      (p : ZMod (p ^ 5)) - (u : ZMod (p ^ 5))
        = (p : ZMod (p ^ 5)) * ((u : ZMod (p ^ 5)) * inv5 p u) - (u : ZMod (p ^ 5)) := by
          rw [hinv, mul_one]
      _ = (-1 : ZMod (p ^ 5)) * (u : ZMod (p ^ 5)) * (1 - (p : ZMod (p ^ 5)) * inv5 p u) := by
          ring
  rw [hprod]
  have hk := mul_inv5_cancel hp hk1 hkp
  calc
    ((p : ZMod (p ^ 5)) - (0 : ℕ)) *
        ((-1 : ZMod (p ^ 5)) ^ (k - 1) * (∏ u ∈ Ico 1 k, (u : ZMod (p ^ 5))) *
          ∏ u ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p u))
      = ((k : ZMod (p ^ 5)) * inv5 p k) * (p : ZMod (p ^ 5)) *
          ((-1 : ZMod (p ^ 5)) ^ (k - 1) * (∏ u ∈ Ico 1 k, (u : ZMod (p ^ 5))) *
            ∏ u ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p u)) := by
        rw [hk, Nat.cast_zero, sub_zero, one_mul]
    _ = _ := by ring

private lemma choose_p_add_eq (hp : p.Prime) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    ((p + k).choose k : ZMod (p ^ 5)) =
      (1 + (p : ZMod (p ^ 5)) * inv5 p k) *
        ∏ u ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p u) := by
  apply (isUnit_factorial_lt hp hkp).mul_left_cancel
  have hdesc : (k.factorial : ZMod (p ^ 5)) * ((p + k).choose k : ZMod (p ^ 5)) =
      ∏ u ∈ Ico 1 (k + 1), ((p : ZMod (p ^ 5)) + (u : ZMod (p ^ 5))) := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_bij (fun i _ => k - i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [mem_range, mem_Ico] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ heq; simp only [mem_range] at hi₁ hi₂; omega
    · intro u hu; simp only [mem_Ico, mem_range] at hu ⊢
      exact ⟨k - u, by omega, by omega⟩
    · intro i hi; simp only [mem_range] at hi
      rw [← Nat.cast_add]; congr 1; omega
  rw [hdesc, factorial_eq_prod_Ico, Nat.cast_prod,
      mul_comm (1 + (p : ZMod (p ^ 5)) * inv5 p k),
      ← Finset.prod_Ico_succ_top (a := 1) (b := k) (by omega),
      ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro u hu
  have hu1 : 1 ≤ u := (mem_Ico.mp hu).1
  have hup : u < p := by have := (mem_Ico.mp hu).2; omega
  have hinv := mul_inv5_cancel hp hu1 hup
  calc
    (p : ZMod (p ^ 5)) + (u : ZMod (p ^ 5))
      = (u : ZMod (p ^ 5)) + (p : ZMod (p ^ 5)) * ((u : ZMod (p ^ 5)) * inv5 p u) := by
        rw [hinv, mul_one]; ring
    _ = (u : ZMod (p ^ 5)) * (1 + (p : ZMod (p ^ 5)) * inv5 p u) := by ring

private lemma choose_p_sub_one_eq (hp : p.Prime) {k : ℕ} (hkp : k < p) :
    ((p - 1).choose k : ZMod (p ^ 5)) =
      (-1 : ZMod (p ^ 5)) ^ k *
        ∏ u ∈ Ico 1 (k + 1), (1 - (p : ZMod (p ^ 5)) * inv5 p u) := by
  apply (isUnit_factorial_lt hp hkp).mul_left_cancel
  have hdesc : (k.factorial : ZMod (p ^ 5)) * ((p - 1).choose k : ZMod (p ^ 5)) =
      ∏ u ∈ Ico 1 (k + 1), ((p : ZMod (p ^ 5)) - (u : ZMod (p ^ 5))) := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [mem_range, mem_Ico] at hi ⊢; omega
    · intro i₁ _ i₂ _ heq; omega
    · intro u hu; simp only [mem_Ico, mem_range] at hu ⊢
      exact ⟨u - 1, by omega, by omega⟩
    · intro i hi; simp only [mem_range] at hi
      rw [show p - 1 - i = p - (i + 1) by omega, Nat.cast_sub (by omega)]
  rw [hdesc, factorial_eq_prod_Ico, Nat.cast_prod]
  rw [show (-1 : ZMod (p ^ 5)) ^ k = ∏ _x ∈ Ico 1 (k + 1), (-1 : ZMod (p ^ 5)) by simp,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro u hu
  have hu1 : 1 ≤ u := (mem_Ico.mp hu).1
  have hup : u < p := by have := (mem_Ico.mp hu).2; omega
  have hinv := mul_inv5_cancel hp hu1 hup
  calc
    (p : ZMod (p ^ 5)) - (u : ZMod (p ^ 5))
      = (p : ZMod (p ^ 5)) * ((u : ZMod (p ^ 5)) * inv5 p u) - (u : ZMod (p ^ 5)) := by
        rw [hinv, mul_one]
    _ = (u : ZMod (p ^ 5)) * ((-1 : ZMod (p ^ 5)) * (1 - (p : ZMod (p ^ 5)) * inv5 p u)) := by
        ring

private lemma choose_p_sub_one_add_eq (hp : p.Prime) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    ((p - 1 + k).choose k : ZMod (p ^ 5)) =
      (p : ZMod (p ^ 5)) * inv5 p k *
        ∏ u ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p u) := by
  apply (isUnit_factorial_lt hp hkp).mul_left_cancel
  have hdesc : (k.factorial : ZMod (p ^ 5)) * ((p - 1 + k).choose k : ZMod (p ^ 5)) =
      (p : ZMod (p ^ 5)) * ∏ u ∈ Ico 1 k, ((p : ZMod (p ^ 5)) + (u : ZMod (p ^ 5))) := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    have hrew : ∏ i ∈ range k, ((p - 1 + k - i : ℕ) : ZMod (p ^ 5)) =
        ∏ j ∈ range k, ((p : ZMod (p ^ 5)) + (j : ZMod (p ^ 5))) := by
      refine Finset.prod_bij (fun i _ => k - 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [mem_range] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ heq; simp only [mem_range] at hi₁ hi₂; omega
      · intro j hj; simp only [mem_range] at hj ⊢
        exact ⟨k - 1 - j, by omega, by omega⟩
      · intro i hi; simp only [mem_range] at hi
        rw [← Nat.cast_add]; congr 1; omega
    rw [hrew]
    have hrange : range k = insert 0 (Ico 1 k) := by
      ext x; simp only [mem_range, mem_insert, mem_Ico]; omega
    rw [hrange, Finset.prod_insert (by simp), Nat.cast_zero, add_zero]
  rw [hdesc]
  have hfact : (k.factorial : ZMod (p ^ 5)) =
      (k : ZMod (p ^ 5)) * ∏ u ∈ Ico 1 k, (u : ZMod (p ^ 5)) := by
    rw [factorial_eq_prod_Ico, Finset.prod_Ico_succ_top (by omega), Nat.cast_mul, Nat.cast_prod,
        mul_comm]
  rw [hfact]
  have hprod : ∏ u ∈ Ico 1 k, ((p : ZMod (p ^ 5)) + (u : ZMod (p ^ 5))) =
      (∏ u ∈ Ico 1 k, (u : ZMod (p ^ 5))) *
        ∏ u ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p u) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro u hu
    have hu1 : 1 ≤ u := (mem_Ico.mp hu).1
    have hup : u < p := lt_trans (mem_Ico.mp hu).2 hkp
    have hinv := mul_inv5_cancel hp hu1 hup
    calc
      (p : ZMod (p ^ 5)) + (u : ZMod (p ^ 5))
        = (u : ZMod (p ^ 5)) + (p : ZMod (p ^ 5)) * ((u : ZMod (p ^ 5)) * inv5 p u) := by
          rw [hinv, mul_one]; ring
      _ = (u : ZMod (p ^ 5)) * (1 + (p : ZMod (p ^ 5)) * inv5 p u) := by ring
  rw [hprod]
  have hk := mul_inv5_cancel hp hk1 hkp
  calc
    (p : ZMod (p ^ 5)) * ((∏ u ∈ Ico 1 k, (u : ZMod (p ^ 5))) *
        ∏ u ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p u))
      = ((k : ZMod (p ^ 5)) * inv5 p k) * (p : ZMod (p ^ 5)) *
          ((∏ u ∈ Ico 1 k, (u : ZMod (p ^ 5))) *
            ∏ u ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p u)) := by rw [hk, one_mul]
    _ = _ := by ring

private lemma choose_two_p (hp : p.Prime) (hp7 : 7 ≤ p) :
    ((2 * p).choose p : ZMod (p ^ 5)) = 2 + 4 * (p : ZMod (p ^ 5)) * h1 p (p - 1) := by
  have hp1 : 1 ≤ p := by omega
  have h2p_eq : (2 * p).choose p = 2 * (2 * p - 1).choose (p - 1) := by
    have h1 : (2 * p).choose p = (2 * p - 1).choose (p - 1) + (2 * p - 1).choose p := by
      simpa [show 2 * p - 1 + 1 = 2 * p by omega, show p - 1 + 1 = p by omega] using
        Nat.choose_succ_succ (2 * p - 1) (p - 1)
    have h2 : (2 * p - 1).choose p = (2 * p - 1).choose (p - 1) := by
      have := Nat.choose_symm (n := 2 * p - 1) (k := p) (by omega)
      simpa [show 2 * p - 1 - p = p - 1 by omega] using this.symm
    omega
  rw [h2p_eq, Nat.cast_mul, Nat.cast_ofNat]
  have hmid : ((2 * p - 1).choose (p - 1) : ZMod (p ^ 5)) =
      ∏ u ∈ Ico 1 p, (1 + (p : ZMod (p ^ 5)) * inv5 p u) := by
    have hlt : p - 1 < p := by omega
    apply (isUnit_factorial_lt hp hlt).mul_left_cancel
    have hdesc : ((p - 1).factorial : ZMod (p ^ 5)) * ((2 * p - 1).choose (p - 1) : ZMod (p ^ 5)) =
        ∏ u ∈ Ico 1 p, ((p : ZMod (p ^ 5)) + (u : ZMod (p ^ 5))) := by
      rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
          Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_bij (fun i _ => p - 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [mem_range, mem_Ico] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ heq; simp only [mem_range] at hi₁ hi₂; omega
      · intro u hu; simp only [mem_Ico, mem_range] at hu ⊢
        exact ⟨p - 1 - u, by omega, by omega⟩
      · intro i hi; simp only [mem_range] at hi
        rw [← Nat.cast_add]; congr 1; omega
    rw [hdesc, factorial_eq_prod_Ico, Ico_one_p_eq hp, Nat.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro u hu
    have hinv := mul_inv5_cancel hp (mem_Ico.mp hu).1 (mem_Ico.mp hu).2
    calc
      (p : ZMod (p ^ 5)) + (u : ZMod (p ^ 5))
        = (u : ZMod (p ^ 5)) + (p : ZMod (p ^ 5)) * ((u : ZMod (p ^ 5)) * inv5 p u) := by
          rw [hinv, mul_one]; ring
      _ = (u : ZMod (p ^ 5)) * (1 + (p : ZMod (p ^ 5)) * inv5 p u) := by ring
  rw [hmid, ← Ico_one_p_eq hp, prod_one_add_p_inv, p2_mul_H11 hp hp7,
      p3_mul_H111 hp hp7, p4_mul_H1111 hp hp7]
  ring

private noncomputable def fp (p k : ℕ) : ZMod (p ^ 5) :=
  (p.choose k : ZMod (p ^ 5)) * ((p + k).choose k : ZMod (p ^ 5))

private noncomputable def fm (p k : ℕ) : ZMod (p ^ 5) :=
  ((p - 1).choose k : ZMod (p ^ 5)) * ((p - 1 + k).choose k : ZMod (p ^ 5))

private lemma fp_eq (hp : p.Prime) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    fp p k = (-1 : ZMod (p ^ 5)) ^ (k - 1) * (p : ZMod (p ^ 5)) * inv5 p k *
      (1 + (p : ZMod (p ^ 5)) * inv5 p k) * (1 - (p : ZMod (p ^ 5)) ^ 2 * h2 p (k - 1)) := by
  rw [fp, choose_p_eq hp hk1 hkp, choose_p_add_eq hp hk1 hkp]
  have hprod : (∏ u ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p u)) *
      (∏ u ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p u)) =
      ∏ u ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) ^ 2 * (inv5 p u) ^ 2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro u _; ring
  have hk_eq : Ico 1 k = Ico 1 ((k - 1) + 1) := by congr 1; omega
  have hmul := p_mul_prod_one_sub_p2_inv2 p (k - 1)
  rw [← hk_eq] at hmul
  calc
    ((-1 : ZMod (p ^ 5)) ^ (k - 1) * (p : ZMod (p ^ 5)) * inv5 p k *
        ∏ u ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p u)) *
      ((1 + (p : ZMod (p ^ 5)) * inv5 p k) *
        ∏ u ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p u))
      = (-1 : ZMod (p ^ 5)) ^ (k - 1) * inv5 p k * (1 + (p : ZMod (p ^ 5)) * inv5 p k) *
          ((p : ZMod (p ^ 5)) * ((∏ u ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p u)) *
            (∏ u ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p u)))) := by ring
    _ = (-1 : ZMod (p ^ 5)) ^ (k - 1) * inv5 p k * (1 + (p : ZMod (p ^ 5)) * inv5 p k) *
          ((p : ZMod (p ^ 5)) * (1 - (p : ZMod (p ^ 5)) ^ 2 * h2 p (k - 1))) := by
        rw [hprod, hmul]
    _ = _ := by ring

private lemma fm_eq (hp : p.Prime) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    fm p k = (-1 : ZMod (p ^ 5)) ^ k * (p : ZMod (p ^ 5)) * inv5 p k *
      (1 - (p : ZMod (p ^ 5)) * inv5 p k) * (1 - (p : ZMod (p ^ 5)) ^ 2 * h2 p (k - 1)) := by
  rw [fm, choose_p_sub_one_eq hp hkp, choose_p_sub_one_add_eq hp hk1 hkp]
  have hsplit : ∏ u ∈ Ico 1 (k + 1), (1 - (p : ZMod (p ^ 5)) * inv5 p u) =
      (∏ u ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p u)) *
        (1 - (p : ZMod (p ^ 5)) * inv5 p k) :=
    Finset.prod_Ico_succ_top hk1 _
  rw [hsplit]
  have hprod : (∏ u ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p u)) *
      (∏ u ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p u)) =
      ∏ u ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) ^ 2 * (inv5 p u) ^ 2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro u _; ring
  have hk_eq : Ico 1 k = Ico 1 ((k - 1) + 1) := by congr 1; omega
  have hmul := p_mul_prod_one_sub_p2_inv2 p (k - 1)
  rw [← hk_eq] at hmul
  calc
    ((-1 : ZMod (p ^ 5)) ^ k *
        ((∏ u ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p u)) *
          (1 - (p : ZMod (p ^ 5)) * inv5 p k))) *
      ((p : ZMod (p ^ 5)) * inv5 p k *
        ∏ u ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p u))
      = (-1 : ZMod (p ^ 5)) ^ k * inv5 p k * (1 - (p : ZMod (p ^ 5)) * inv5 p k) *
          ((p : ZMod (p ^ 5)) * ((∏ u ∈ Ico 1 k, (1 - (p : ZMod (p ^ 5)) * inv5 p u)) *
            (∏ u ∈ Ico 1 k, (1 + (p : ZMod (p ^ 5)) * inv5 p u)))) := by ring
    _ = (-1 : ZMod (p ^ 5)) ^ k * inv5 p k * (1 - (p : ZMod (p ^ 5)) * inv5 p k) *
          ((p : ZMod (p ^ 5)) * (1 - (p : ZMod (p ^ 5)) ^ 2 * h2 p (k - 1))) := by
        rw [hprod, hmul]
    _ = _ := by ring

end BinomialFormulas

/-! ## Section 5: Evaluation of the pieces and proof of `OMA.solution` -/

section Pieces

variable {p : ℕ}

/-! ### Symmetry decomposition of 4-fold sums -/

private lemma sum_four_insert_zero {R : Type*} [CommRing R] (s : Finset ℕ) (h0 : 0 ∉ s)
    (g w : ℕ → R) (hg0 : g 0 = 1) :
    (∑ i ∈ insert 0 s, ∑ j ∈ insert 0 s, ∑ k ∈ insert 0 s, ∑ l ∈ insert 0 s,
      g i * g j * g k * g l * w (i + j + k + l)) =
    w 0 +
    4 * (∑ i ∈ s, g i * w i) +
    6 * (∑ i ∈ s, ∑ j ∈ s, g i * g j * w (i + j)) +
    4 * (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, g i * g j * g k * w (i + j + k)) +
    (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s, g i * g j * g k * g l * w (i + j + k + l)) := by
  simp only [Finset.sum_insert h0, hg0, one_mul, mul_one, zero_add, add_zero]
  simp only [Finset.sum_add_distrib]
  -- Normalize every 2-fold and 3-fold sum via ring inside summands
  have h1 : ∀ f : ℕ → R, (∑ i ∈ s, f i) = ∑ i ∈ s, f i := fun _ => rfl
  have h2a : (∑ j ∈ s, ∑ l ∈ s, g j * g l * w (j + l)) =
      ∑ i ∈ s, ∑ j ∈ s, g i * g j * w (i + j) := rfl
  have h3a : (∑ i ∈ s, ∑ j ∈ s, ∑ l ∈ s, g i * g j * g l * w (i + j + l)) =
      ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, g i * g j * g k * w (i + j + k) := rfl
  ring

private lemma sum_four_range_succ_of_vanish {R : Type*} [CommRing R] (n : ℕ) (hn : 0 < n)
    (g w : ℕ → R) (hg0 : g 0 = 1) (hw_gt : ∀ m, n < m → w m = 0) (hwn : w n = 1) :
    (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1), ∑ l ∈ range (n + 1),
      g i * g j * g k * g l * w (i + j + k + l)) =
    4 * g n +
    (∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n, ∑ l ∈ range n,
      g i * g j * g k * g l * w (i + j + k + l)) := by
  have h0in : 0 ∈ range n := mem_range.mpr hn
  have hsum0 : ∀ a : ℕ, 0 < a → ∑ x ∈ range n, g x * w (a + x) = 0 → True := fun _ _ _ => trivial
  -- Helper: if any index is n, all remaining indices must be 0 or else w = 0
  have h1z : ∀ (c : R), ∑ x ∈ range n, c * g x * w (n + x) = c * g 0 * w n := by
    intro c
    rw [Finset.sum_eq_single 0]
    · simp
    · intro x _ hx0
      rw [hw_gt (n + x) (by omega), mul_zero]
    · intro h; exact absurd h0in h
  have h2z : ∀ (c : R), ∑ x ∈ range n, ∑ y ∈ range n, c * g x * g y * w (n + x + y) =
      c * g 0 * g 0 * w n := by
    intro c
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro y _ hy0; rw [hw_gt (n + 0 + y) (by omega), mul_zero]
      · intro h; exact absurd h0in h
    · intro x _ hx0
      refine Finset.sum_eq_zero (fun y _ => ?_)
      rw [hw_gt (n + x + y) (by omega), mul_zero]
    · intro h; exact absurd h0in h
  have h3z : ∑ x ∈ range n, ∑ y ∈ range n, ∑ z ∈ range n,
      g n * g x * g y * g z * w (n + x + y + z) = g n := by
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 0]
        · simp [hg0, hwn]
        · intro z _ hz0; rw [hw_gt (n + 0 + 0 + z) (by omega), mul_zero]
        · intro h; exact absurd h0in h
      · intro y _ hy0
        refine Finset.sum_eq_zero (fun z _ => ?_)
        rw [hw_gt (n + 0 + y + z) (by omega), mul_zero]
      · intro h; exact absurd h0in h
    · intro x _ hx0
      refine Finset.sum_eq_zero (fun y _ => Finset.sum_eq_zero (fun z _ => ?_))
      rw [hw_gt (n + x + y + z) (by omega), mul_zero]
    · intro h; exact absurd h0in h
  simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
  -- Every term with two or more indices equal to n vanishes because n + n > n!
  have hzero_nn : ∀ (a b : ℕ), n < a + b → ∀ (c : R), c * w (a + b) = 0 := by
    intro a b hab c; rw [hw_gt _ hab, mul_zero]
  -- Eliminate all terms with ≥ 2 copies of n, and evaluate the 4 terms with 1 copy of n
  have hT_l : ∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n,
      g i * g j * g k * g n * w (i + j + k + n) = g n := by
    convert h3z using 1
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
      Finset.sum_congr rfl (fun k _ => ?_)))
    rw [show i + j + k + n = n + i + j + k by omega]; ring
  have hT_k : ∑ i ∈ range n, ∑ j ∈ range n, ∑ l ∈ range n,
      g i * g j * g n * g l * w (i + j + n + l) = g n := by
    convert h3z using 1
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
      Finset.sum_congr rfl (fun l _ => ?_)))
    rw [show i + j + n + l = n + i + j + l by omega]; ring
  have hT_j : ∑ i ∈ range n, ∑ k ∈ range n, ∑ l ∈ range n,
      g i * g n * g k * g l * w (i + n + k + l) = g n := by
    convert h3z using 1
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ =>
      Finset.sum_congr rfl (fun l _ => ?_)))
    rw [show i + n + k + l = n + i + k + l by omega]; ring
  have hkill : ∀ (a : ℕ), n < a → w a = 0 := hw_gt
  simp only [hkill (n + n + n + n) (by omega), mul_zero, add_zero]
  -- Kill all remaining sums that contain two n's
  have hk1 : ∀ i ∈ range n, g i * g n * g n * g n * w (i + n + n + n) = 0 := fun i _ => by
    rw [hw_gt _ (by omega), mul_zero]
  have hk2 : ∀ j ∈ range n, g n * g j * g n * g n * w (n + j + n + n) = 0 := fun j _ => by
    rw [hw_gt _ (by omega), mul_zero]
  have hk3 : ∀ k ∈ range n, g n * g n * g k * g n * w (n + n + k + n) = 0 := fun k _ => by
    rw [hw_gt _ (by omega), mul_zero]
  have hk4 : ∀ l ∈ range n, g n * g n * g n * g l * w (n + n + n + l) = 0 := fun l _ => by
    rw [hw_gt _ (by omega), mul_zero]
  have hk5 : ∀ i ∈ range n, ∀ j ∈ range n, g i * g j * g n * g n * w (i + j + n + n) = 0 :=
    fun i _ j _ => by rw [hw_gt _ (by omega), mul_zero]
  have hk6 : ∀ i ∈ range n, ∀ k ∈ range n, g i * g n * g k * g n * w (i + n + k + n) = 0 :=
    fun i _ k _ => by rw [hw_gt _ (by omega), mul_zero]
  have hk7 : ∀ i ∈ range n, ∀ l ∈ range n, g i * g n * g n * g l * w (i + n + n + l) = 0 :=
    fun i _ l _ => by rw [hw_gt _ (by omega), mul_zero]
  have hk8 : ∀ j ∈ range n, ∀ k ∈ range n, g n * g j * g k * g n * w (n + j + k + n) = 0 :=
    fun j _ k _ => by rw [hw_gt _ (by omega), mul_zero]
  have hk9 : ∀ j ∈ range n, ∀ l ∈ range n, g n * g j * g n * g l * w (n + j + n + l) = 0 :=
    fun j _ l _ => by rw [hw_gt _ (by omega), mul_zero]
  have hk10 : ∀ k ∈ range n, ∀ l ∈ range n, g n * g n * g k * g l * w (n + n + k + l) = 0 :=
    fun k _ l _ => by rw [hw_gt _ (by omega), mul_zero]
  rw [Finset.sum_eq_zero hk1, Finset.sum_eq_zero hk2, Finset.sum_eq_zero hk3,
      Finset.sum_eq_zero hk4,
      Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (hk5 i hi)),
      Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (hk6 i hi)),
      Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (hk7 i hi)),
      Finset.sum_eq_zero (fun j hj => Finset.sum_eq_zero (hk8 j hj)),
      Finset.sum_eq_zero (fun j hj => Finset.sum_eq_zero (hk9 j hj)),
      Finset.sum_eq_zero (fun k hk => Finset.sum_eq_zero (hk10 k hk)),
      h3z, hT_j, hT_k, hT_l]
  ring

/-! ### Evaluation of PLUS pieces (`A364115 p`) -/

private lemma piece_P1 (hp : p.Prime) (hp7 : 7 ≤ p) :
    4 * (∑ k ∈ Ico 1 p, fp p k * (p.choose k : ZMod (p ^ 5))) =
      4 * (p : ZMod (p ^ 5)) * h1 p (p - 1) := by
  have hterm : ∀ k ∈ Ico 1 p,
      fp p k * (p.choose k : ZMod (p ^ 5)) =
        (p : ZMod (p ^ 5)) ^ 2 * (inv5 p k) ^ 2 +
        (p : ZMod (p ^ 5)) ^ 3 * ((inv5 p k) ^ 3 - (inv5 p k) ^ 2 * h1 p (k - 1)) +
        (p : ZMod (p ^ 5)) ^ 4 *
          (-(inv5 p k) ^ 3 * h1 p (k - 1) + (inv5 p k) ^ 2 * h11 p (k - 1) -
            (inv5 p k) ^ 2 * h2 p (k - 1)) := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
    have hkp : k < p := (mem_Ico.mp hk).2
    rw [fp_eq hp hk1 hkp, choose_p_eq hp hk1 hkp,
        show Ico 1 k = Ico 1 ((k - 1) + 1) by congr 1; omega, prod_one_sub_p_inv]
    have hsign : (-1 : ZMod (p ^ 5)) ^ (k - 1) * (-1 : ZMod (p ^ 5)) ^ (k - 1) = 1 := by
      rw [← mul_pow]; norm_num
    have hp5 := p_pow_five_eq_zero p
    set P : ZMod (p ^ 5) := (p : ZMod (p ^ 5))
    set u : ZMod (p ^ 5) := inv5 p k
    set s1 : ZMod (p ^ 5) := h1 p (k - 1)
    set s2 : ZMod (p ^ 5) := h2 p (k - 1)
    set s11 : ZMod (p ^ 5) := h11 p (k - 1)
    set s111 : ZMod (p ^ 5) := h111 p (k - 1)
    set s1111 : ZMod (p ^ 5) := h1111 p (k - 1)
    have hmul_sign : ((-1 : ZMod (p ^ 5)) ^ (k - 1) * P * u * (1 + P * u) * (1 - P ^ 2 * s2)) *
        ((-1 : ZMod (p ^ 5)) ^ (k - 1) * P * u *
          (1 - P * s1 + P ^ 2 * s11 - P ^ 3 * s111 + P ^ 4 * s1111)) =
        P ^ 2 * u ^ 2 * (1 + P * u) * (1 - P ^ 2 * s2) *
          (1 - P * s1 + P ^ 2 * s11 - P ^ 3 * s111 + P ^ 4 * s1111) := by
      calc _ = ((-1 : ZMod (p ^ 5)) ^ (k - 1) * (-1 : ZMod (p ^ 5)) ^ (k - 1)) *
            (P ^ 2 * u ^ 2 * (1 + P * u) * (1 - P ^ 2 * s2) *
              (1 - P * s1 + P ^ 2 * s11 - P ^ 3 * s111 + P ^ 4 * s1111)) := by ring
        _ = _ := by rw [hsign, one_mul]
    rw [hmul_sign]
    linear_combination
      (u ^ 3 * s11 - u ^ 2 * s111 - u ^ 3 * s2 + u ^ 2 * s1 * s2 +
        P * (-u ^ 3 * s111 + u ^ 2 * s1111 + u ^ 3 * s1 * s2 - u ^ 2 * s11 * s2) +
        P ^ 2 * (u ^ 3 * s1111 - u ^ 3 * s11 * s2 + u ^ 2 * s111 * s2) +
        P ^ 3 * (u ^ 3 * s111 * s2 - u ^ 2 * s1111 * s2) -
        P ^ 4 * u ^ 3 * s1111 * s2) * hp5
  rw [Finset.sum_congr rfl hterm]
  simp only [neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, ← Ico_one_p_eq hp]
  have hdef : 4 * ((p : ZMod (p ^ 5)) ^ 2 * (∑ k ∈ Ico 1 (p - 1 + 1), (inv5 p k) ^ 2) +
      (p : ZMod (p ^ 5)) ^ 3 * ((∑ k ∈ Ico 1 (p - 1 + 1), (inv5 p k) ^ 3) -
        ∑ k ∈ Ico 1 (p - 1 + 1), (inv5 p k) ^ 2 * h1 p (k - 1)) +
      (p : ZMod (p ^ 5)) ^ 4 * (-(∑ k ∈ Ico 1 (p - 1 + 1), (inv5 p k) ^ 3 * h1 p (k - 1)) +
        (∑ k ∈ Ico 1 (p - 1 + 1), (inv5 p k) ^ 2 * h11 p (k - 1)) -
        ∑ k ∈ Ico 1 (p - 1 + 1), (inv5 p k) ^ 2 * h2 p (k - 1))) =
      4 * ((p : ZMod (p ^ 5)) ^ 2 * h2 p (p - 1) +
        (p : ZMod (p ^ 5)) ^ 3 * (h3 p (p - 1) - h21 p (p - 1)) +
        (p : ZMod (p ^ 5)) ^ 4 * (-h31 p (p - 1) + h211 p (p - 1) - h22 p (p - 1))) := by
    simp only [h2, h3, h21, h31, h211, h22]
  rw [hdef]
  have hH2 := p2_mul_H2 hp hp7
  have hH3 := mul_p3_eq_zero_of_cast2_eq_zero hp (cast2_H3 hp hp7)
  have hH21 := p3_mul_H21 hp hp7
  have hH31 := p4_mul_H31 hp hp7
  have hH211 := p4_mul_H211 hp hp7
  have hH22 := p4_mul_H22 hp hp7
  linear_combination 4 * hH2 + 4 * hH3 - 4 * hH21 - 4 * hH31 + 4 * hH211 - 4 * hH22

private lemma piece_P2_eq (hp : p.Prime) (hp7 : 7 ≤ p) :
    6 * (∑ i ∈ Ico 1 p, fp p i * fp p (p - i)) =
      -12 * (p : ZMod (p ^ 5)) * h1 p (p - 1) := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hterm : ∀ i ∈ Ico 1 p,
      fp p i * fp p (p - i) =
        (p : ZMod (p ^ 5)) ^ 2 * (inv5 p i) ^ 2 + (p : ZMod (p ^ 5)) ^ 3 * (inv5 p i) ^ 3 := by
    intro i hi
    have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
    have hip : i < p := (mem_Ico.mp hi).2
    have hpi1 : 1 ≤ p - i := by omega
    have hpip : p - i < p := by omega
    rw [fp_eq hp hi1 hip, fp_eq hp hpi1 hpip]
    have hsign : (-1 : ZMod (p ^ 5)) ^ (i - 1) * (-1 : ZMod (p ^ 5)) ^ (p - i - 1) = -1 := by
      rw [← pow_add, show i - 1 + (p - i - 1) = p - 2 by omega]
      rcases hodd with ⟨m, hm⟩
      rw [show p - 2 = 2 * (m - 1) + 1 by omega, pow_add, pow_mul]
      norm_num
    -- h2 (p - i - 1) = H2 - ∑ t ∈ Ico 1 (i + 1), (inv (p - t))^2 ≡ -h2 i (mod p)
    have hh2_cast : cast1 p (h2 p (i - 1) + h2 p (p - i - 1) + (inv5 p i) ^ 2) = 0 := by
      have hsplit : h2 p (p - 1) = h2 p (p - i - 1) + ∑ t ∈ Ico (p - i) p, (inv5 p t) ^ 2 := by
        rw [h2, h2, Ico_one_p_eq hp, show p - i - 1 + 1 = p - i by omega]
        exact (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
      have htail : cast1 p (∑ t ∈ Ico (p - i) p, (inv5 p t) ^ 2) = cast1 p (h2 p i) := by
        have hbij : ∑ t ∈ Ico (p - i) p, (inv5 p t) ^ 2 =
            ∑ t ∈ Ico 1 (i + 1), (inv5 p (p - t)) ^ 2 := by
          refine Finset.sum_bij (fun t _ => p - t) ?_ ?_ ?_ ?_
          · intro t ht; simp only [mem_Ico] at ht ⊢; omega
          · intro t₁ ht₁ t₂ ht₂ heq; simp only [mem_Ico] at ht₁ ht₂; omega
          · intro u hu; simp only [mem_Ico] at hu
            exact ⟨p - u, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro t ht; simp only [mem_Ico] at ht; congr 2; omega
        rw [hbij, h2, map_sum, map_sum]
        refine Finset.sum_congr rfl ?_
        intro t ht
        rw [map_pow, map_pow, cast1_inv5_sub hp (mem_Ico.mp ht).1 (by have := (mem_Ico.mp ht).2; omega)]
        ring
      have hhs : h2 p i = h2 p (i - 1) + (inv5 p i) ^ 2 := by
        simpa [Nat.sub_add_cancel hi1] using h2_succ p (i - 1)
      have hc := congrArg (cast1 p) hsplit
      rw [cast1_H2 hp hp7, map_add, htail, hhs] at hc
      simp only [map_add] at hc ⊢
      linear_combination -hc
    have hh2_p4 : (p : ZMod (p ^ 5)) ^ 4 * (h2 p (i - 1) + h2 p (p - i - 1) + (inv5 p i) ^ 2) = 0 :=
      mul_p4_eq_zero_of_cast1_eq_zero hp hh2_cast
    rw [inv5_sub hp hi1 hip]
    have hp5 := p_pow_five_eq_zero p
    set P : ZMod (p ^ 5) := (p : ZMod (p ^ 5))
    set u : ZMod (p ^ 5) := inv5 p i
    set s : ZMod (p ^ 5) := h2 p (i - 1)
    set t : ZMod (p ^ 5) := h2 p (p - i - 1)
    have h1 : ((-1 : ZMod (p ^ 5)) ^ (i - 1) * P * u * (1 + P * u) * (1 - P ^ 2 * s)) *
        ((-1 : ZMod (p ^ 5)) ^ (p - i - 1) * P *
          (-u * (1 + P * u + P ^ 2 * u ^ 2 + P ^ 3 * u ^ 3 + P ^ 4 * u ^ 4)) *
          (1 + P * (-u * (1 + P * u + P ^ 2 * u ^ 2 + P ^ 3 * u ^ 3 + P ^ 4 * u ^ 4))) *
          (1 - P ^ 2 * t)) =
        P ^ 2 * u ^ 2 * (1 + P * u) * (1 - P ^ 2 * s) *
          (1 + P * u + P ^ 2 * u ^ 2 + P ^ 3 * u ^ 3 + P ^ 4 * u ^ 4) *
          (1 - P * u * (1 + P * u + P ^ 2 * u ^ 2 + P ^ 3 * u ^ 3 + P ^ 4 * u ^ 4)) *
          (1 - P ^ 2 * t) := by
      calc _ = -((-1 : ZMod (p ^ 5)) ^ (i - 1) * (-1 : ZMod (p ^ 5)) ^ (p - i - 1)) *
            (P ^ 2 * u ^ 2 * (1 + P * u) * (1 - P ^ 2 * s) *
              (1 + P * u + P ^ 2 * u ^ 2 + P ^ 3 * u ^ 3 + P ^ 4 * u ^ 4) *
              (1 - P * u * (1 + P * u + P ^ 2 * u ^ 2 + P ^ 3 * u ^ 3 + P ^ 4 * u ^ 4)) *
              (1 - P ^ 2 * t)) := by ring
        _ = _ := by rw [hsign]; ring
    rw [h1]
    -- Expand mod P^5: the P^4 coefficient is -u^2*(s + t + u^2) = 0!
    -- Verify by checking the polynomial modulo P^5:
    -- (1 + Pu)(1 + Pu + P^2 u^2) = 1 + 2Pu + 2P^2 u^2 (mod P^3)
    -- (1 - Pu - P^2 u^2) * (1 + 2Pu + 2P^2 u^2) = 1 + Pu - P^2 u^2 (mod P^3)
    -- Multiply by (1 - P^2 s)(1 - P^2 t) = 1 - P^2 (s+t) (mod P^3)
    -- => 1 + Pu - P^2(s + t + u^2) (mod P^3)!!
    have hpoly : P ^ 2 * u ^ 2 * (1 + P * u) * (1 - P ^ 2 * s) *
        (1 + P * u + P ^ 2 * u ^ 2 + P ^ 3 * u ^ 3 + P ^ 4 * u ^ 4) *
        (1 - P * u * (1 + P * u + P ^ 2 * u ^ 2 + P ^ 3 * u ^ 3 + P ^ 4 * u ^ 4)) *
        (1 - P ^ 2 * t) -
        (P ^ 2 * u ^ 2 + P ^ 3 * u ^ 3 - P ^ 4 * u ^ 2 * (s + t + u ^ 2)) = 0 := by
      -- Every term in the difference has degree ≥ 5 in P!
      have hA : P ^ 2 * (1 + P * u + P ^ 2 * u ^ 2 + P ^ 3 * u ^ 3 + P ^ 4 * u ^ 4) =
          P ^ 2 * (1 + P * u + P ^ 2 * u ^ 2) := by
        linear_combination (u ^ 3 + P * u ^ 4) * hp5
      have hB : P ^ 2 * (1 - P * u * (1 + P * u + P ^ 2 * u ^ 2 + P ^ 3 * u ^ 3 + P ^ 4 * u ^ 4)) =
          P ^ 2 * (1 - P * u - P ^ 2 * u ^ 2) := by
        linear_combination -(u ^ 3 + P * u ^ 4 + P ^ 2 * u ^ 5) * hp5
      have hC : P ^ 2 * u ^ 2 * (1 + P * u) * (1 - P ^ 2 * s) *
          (1 + P * u + P ^ 2 * u ^ 2 + P ^ 3 * u ^ 3 + P ^ 4 * u ^ 4) *
          (1 - P * u * (1 + P * u + P ^ 2 * u ^ 2 + P ^ 3 * u ^ 3 + P ^ 4 * u ^ 4)) *
          (1 - P ^ 2 * t) =
          P ^ 2 * u ^ 2 * (1 + P * u) * (1 - P ^ 2 * s) *
          (1 + P * u + P ^ 2 * u ^ 2) * (1 - P * u - P ^ 2 * u ^ 2) * (1 - P ^ 2 * t) := by
        calc _ = u ^ 2 * (1 + P * u) * (1 - P ^ 2 * s) *
              (P ^ 2 * (1 + P * u + P ^ 2 * u ^ 2 + P ^ 3 * u ^ 3 + P ^ 4 * u ^ 4)) *
              (1 - P * u * (1 + P * u + P ^ 2 * u ^ 2 + P ^ 3 * u ^ 3 + P ^ 4 * u ^ 4)) *
              (1 - P ^ 2 * t) := by ring
          _ = u ^ 2 * (1 + P * u) * (1 - P ^ 2 * s) * (1 + P * u + P ^ 2 * u ^ 2) *
              (P ^ 2 * (1 - P * u * (1 + P * u + P ^ 2 * u ^ 2 + P ^ 3 * u ^ 3 + P ^ 4 * u ^ 4))) *
              (1 - P ^ 2 * t) := by rw [hA]; ring
          _ = _ := by rw [hB]; ring
      rw [hC]
      linear_combination
        (-u ^ 3 * t - u ^ 3 * s - 3 * u ^ 5 + P * u ^ 2 * s * t + P * u ^ 4 * t +
          P * u ^ 4 * s - 3 * P * u ^ 6 + P ^ 2 * u ^ 3 * s * t + 3 * P ^ 2 * u ^ 5 * t +
          3 * P ^ 2 * u ^ 5 * s - P ^ 2 * u ^ 7 - P ^ 3 * u ^ 4 * s * t +
          3 * P ^ 3 * u ^ 6 * t + 3 * P ^ 3 * u ^ 6 * s - 3 * P ^ 4 * u ^ 5 * s * t +
          P ^ 4 * u ^ 7 * t + P ^ 4 * u ^ 7 * s - 3 * P ^ 5 * u ^ 6 * s * t -
          P ^ 6 * u ^ 7 * s * t) * hp5
    linear_combination hpoly - u ^ 2 * hh2_p4
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Ico_one_p_eq hp]
  change 6 * ((p : ZMod (p ^ 5)) ^ 2 * h2 p (p - 1) + (p : ZMod (p ^ 5)) ^ 3 * h3 p (p - 1)) = _
  have hH2 := p2_mul_H2 hp hp7
  have hH3 := mul_p3_eq_zero_of_cast2_eq_zero hp (cast2_H3 hp hp7)
  linear_combination 6 * hH2 + 6 * hH3

private lemma sum_inv_sq_inv_pair_lt (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 4 *
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), (inv5 p i) ^ 2 * inv5 p j * inv5 p (i + j)) = 0 := by
  have hgroup : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i),
        (inv5 p i) ^ 2 * inv5 p j * inv5 p (i + j)) =
      h22 p (p - 1) + 2 * h31 p (p - 1) := by
    have hre : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i),
          (inv5 p i) ^ 2 * inv5 p j * inv5 p (i + j)) =
        ∑ s ∈ Ico 1 p, inv5 p s * ∑ i ∈ Ico 1 s, (inv5 p i) ^ 2 * inv5 p (s - i) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ ?_
      · intro x hx; simp only [mem_sigma, mem_Ico] at hx ⊢; omega
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 : x₁.1 + x₁.2 = x₂.1 + x₂.2 := congrArg Sigma.fst heq
        have h2 : x₁.1 = x₂.1 := by simpa using congrArg Sigma.snd heq
        exact sigma2_ext (by omega) (by omega)
      · intro y hy; simp only [mem_sigma, mem_Ico] at hy
        refine ⟨⟨y.2, y.1 - y.2⟩, ?_, ?_⟩
        · simp only [mem_sigma, mem_Ico]; omega
        · exact sigma2_ext (by dsimp only; omega) rfl
      · intro x _; dsimp only; rw [Nat.add_sub_cancel_left]; ring
    rw [hre]
    have hinner : ∀ s ∈ Ico 1 p,
        inv5 p s * ∑ i ∈ Ico 1 s, (inv5 p i) ^ 2 * inv5 p (s - i) =
          (inv5 p s) ^ 2 * h2 p (s - 1) + 2 * (inv5 p s) ^ 3 * h1 p (s - 1) := by
      intro s hs
      have hs1 : 1 ≤ s := (mem_Ico.mp hs).1
      have hsp : s < p := (mem_Ico.mp hs).2
      have hpt : ∀ i ∈ Ico 1 s, (inv5 p i) ^ 2 * inv5 p (s - i) =
          inv5 p s * ((inv5 p i) ^ 2 + inv5 p i * inv5 p (s - i)) := by
        intro i hi
        have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
        have his : i < s := (mem_Ico.mp hi).2
        have hadd : (i : ZMod (p ^ 5)) + ((s - i : ℕ) : ZMod (p ^ 5)) = (s : ZMod (p ^ 5)) := by
          rw [← Nat.cast_add, Nat.add_sub_of_le (le_of_lt his)]
        calc
          (inv5 p i) ^ 2 * inv5 p (s - i)
            = (inv5 p s * (s : ZMod (p ^ 5))) * ((inv5 p i) ^ 2 * inv5 p (s - i)) := by
              rw [inv5_mul_cancel hp hs1 hsp, one_mul]
          _ = inv5 p s * (((i : ZMod (p ^ 5)) * inv5 p i) * inv5 p i * inv5 p (s - i) +
                (inv5 p i) ^ 2 * (((s - i : ℕ) : ZMod (p ^ 5)) * inv5 p (s - i))) := by
              rw [← hadd]; ring
          _ = _ := by
              rw [mul_inv5_cancel hp hi1 (lt_trans his hsp),
                  mul_inv5_cancel hp (by omega) (by omega)]; ring
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, Finset.sum_add_distrib,
          sum_inv_pair hp hs1 hsp, ← show h2 p (s - 1) = ∑ i ∈ Ico 1 s, (inv5 p i) ^ 2 from by
            rw [h2, show s - 1 + 1 = s by omega]]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Ico_one_p_eq hp]
    rw [h22, h31, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun s _ => by ring)
  rw [hgroup]
  have h22 := p4_mul_H22 hp hp7
  have h31 := p4_mul_H31 hp hp7
  linear_combination h22 + 2 * h31

private lemma piece_P2_lt (hp : p.Prime) (hp7 : 7 ≤ p) :
    6 * (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i),
      fp p i * fp p j * (p.choose (i + j) : ZMod (p ^ 5))) =
      36 * (p : ZMod (p ^ 5)) * h1 p (p - 1) := by
  have hterm : ∀ i ∈ Ico 1 p, ∀ j ∈ Ico 1 (p - i),
      fp p i * fp p j * (p.choose (i + j) : ZMod (p ^ 5)) =
        -(p : ZMod (p ^ 5)) ^ 3 * (inv5 p i * inv5 p j * inv5 p (i + j)) -
        (p : ZMod (p ^ 5)) ^ 4 * ((inv5 p i) ^ 2 * inv5 p j * inv5 p (i + j)) -
        (p : ZMod (p ^ 5)) ^ 4 * (inv5 p i * (inv5 p j) ^ 2 * inv5 p (i + j)) +
        (p : ZMod (p ^ 5)) ^ 4 * (inv5 p i * inv5 p j * inv5 p (i + j) * h1 p (i + j - 1)) := by
    intro i hi j hj
    have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
    have hip : i < p := (mem_Ico.mp hi).2
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    have hjpi : j < p - i := (mem_Ico.mp hj).2
    have hij1 : 1 ≤ i + j := by omega
    have hijp : i + j < p := by omega
    rw [fp_eq hp hi1 hip, fp_eq hp hj1 (by omega), choose_p_eq hp hij1 hijp,
        show Ico 1 (i + j) = Ico 1 ((i + j - 1) + 1) by congr 1; omega, prod_one_sub_p_inv]
    have hsign : (-1 : ZMod (p ^ 5)) ^ (i - 1) * (-1 : ZMod (p ^ 5)) ^ (j - 1) *
        (-1 : ZMod (p ^ 5)) ^ (i + j - 1) = -1 := by
      rw [← pow_add, ← pow_add, show i - 1 + (j - 1) + (i + j - 1) = 2 * (i + j - 2) + 1 by omega,
          pow_add, pow_mul]
      norm_num
    have hp5 := p_pow_five_eq_zero p
    set P : ZMod (p ^ 5) := (p : ZMod (p ^ 5))
    set ui := inv5 p i
    set uj := inv5 p j
    set us := inv5 p (i + j)
    set s1 := h1 p (i + j - 1)
    set s11 := h11 p (i + j - 1)
    set s111 := h111 p (i + j - 1)
    set s1111 := h1111 p (i + j - 1)
    set a := h2 p (i - 1)
    set b := h2 p (j - 1)
    have h1 : ((-1 : ZMod (p ^ 5)) ^ (i - 1) * P * ui * (1 + P * ui) * (1 - P ^ 2 * a)) *
        ((-1 : ZMod (p ^ 5)) ^ (j - 1) * P * uj * (1 + P * uj) * (1 - P ^ 2 * b)) *
        ((-1 : ZMod (p ^ 5)) ^ (i + j - 1) * P * us *
          (1 - P * s1 + P ^ 2 * s11 - P ^ 3 * s111 + P ^ 4 * s1111)) =
        -(P ^ 3 * ui * uj * us * (1 + P * ui) * (1 + P * uj) * (1 - P ^ 2 * a) * (1 - P ^ 2 * b) *
          (1 - P * s1 + P ^ 2 * s11 - P ^ 3 * s111 + P ^ 4 * s1111)) := by
      calc _ = ((-1 : ZMod (p ^ 5)) ^ (i - 1) * (-1 : ZMod (p ^ 5)) ^ (j - 1) *
              (-1 : ZMod (p ^ 5)) ^ (i + j - 1)) *
            (P ^ 3 * ui * uj * us * (1 + P * ui) * (1 + P * uj) * (1 - P ^ 2 * a) * (1 - P ^ 2 * b) *
              (1 - P * s1 + P ^ 2 * s11 - P ^ 3 * s111 + P ^ 4 * s1111)) := by ring
        _ = _ := by rw [hsign]; ring
    rw [h1]
    -- Every P^5+ term vanishes!
    have hdrop1 : P ^ 3 * (1 - P ^ 2 * a) = P ^ 3 := by linear_combination -a * hp5
    have hdrop2 : P ^ 3 * (1 - P ^ 2 * b) = P ^ 3 := by linear_combination -b * hp5
    have hdrop3 : P ^ 3 * (1 - P * s1 + P ^ 2 * s11 - P ^ 3 * s111 + P ^ 4 * s1111) =
        P ^ 3 * (1 - P * s1) := by
      linear_combination (s11 - P * s111 + P ^ 2 * s1111) * hp5
    have hstep : P ^ 3 * ui * uj * us * (1 + P * ui) * (1 + P * uj) * (1 - P ^ 2 * a) *
        (1 - P ^ 2 * b) * (1 - P * s1 + P ^ 2 * s11 - P ^ 3 * s111 + P ^ 4 * s1111) =
        P ^ 3 * ui * uj * us * (1 + P * ui) * (1 + P * uj) * (1 - P * s1) := by
      calc _ = ui * uj * us * (1 + P * ui) * (1 + P * uj) * (P ^ 3 * (1 - P ^ 2 * a)) *
            (1 - P ^ 2 * b) * (1 - P * s1 + P ^ 2 * s11 - P ^ 3 * s111 + P ^ 4 * s1111) := by ring
        _ = ui * uj * us * (1 + P * ui) * (1 + P * uj) * (P ^ 3 * (1 - P ^ 2 * b)) *
            (1 - P * s1 + P ^ 2 * s11 - P ^ 3 * s111 + P ^ 4 * s1111) := by rw [hdrop1]; ring
        _ = ui * uj * us * (1 + P * ui) * (1 + P * uj) *
            (P ^ 3 * (1 - P * s1 + P ^ 2 * s11 - P ^ 3 * s111 + P ^ 4 * s1111)) := by
            rw [hdrop2]; ring
        _ = _ := by rw [hdrop3]; ring
    rw [hstep]
    linear_combination
      -(ui * uj * us * (ui * uj - (ui + uj) * s1 - P * ui * uj * s1)) * hp5
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (hterm i hi))]
  have hpull : ∀ (c : ZMod (p ^ 5)) (f : ℕ → ℕ → ZMod (p ^ 5)),
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), c * f i j) =
      c * ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), f i j := fun c f => by
    simp only [Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib, hpull]
  -- Evaluate the 4 sums!
  have hS1 : (p : ZMod (p ^ 5)) ^ 3 *
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p j * inv5 p (i + j)) =
      -6 * (p : ZMod (p ^ 5)) * h1 p (p - 1) := by
    have hre : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p j * inv5 p (i + j)) =
        2 * h21 p (p - 1) := by
      have hgroup : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p j * inv5 p (i + j)) =
          ∑ s ∈ Ico 1 p, inv5 p s * (∑ i ∈ Ico 1 s, inv5 p i * inv5 p (s - i)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ => ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ ?_
        · intro x hx; simp only [mem_sigma, mem_Ico] at hx ⊢; omega
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 : x₁.1 + x₁.2 = x₂.1 + x₂.2 := congrArg Sigma.fst heq
          have h2 : x₁.1 = x₂.1 := by simpa using congrArg Sigma.snd heq
          exact sigma2_ext (by omega) (by omega)
        · intro y hy; simp only [mem_sigma, mem_Ico] at hy
          refine ⟨⟨y.2, y.1 - y.2⟩, ?_, ?_⟩
          · simp only [mem_sigma, mem_Ico]; omega
          · exact sigma2_ext (by dsimp only; omega) rfl
        · intro x _; dsimp only; rw [Nat.add_sub_cancel_left]; ring
      rw [hgroup, h21, Ico_one_p_eq hp, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro s hs
      rw [sum_inv_pair hp (mem_Ico.mp hs).1 (mem_Ico.mp hs).2]; ring
    rw [hre]
    linear_combination 2 * p3_mul_H21 hp hp7
  have hS2 := sum_inv_sq_inv_pair_lt hp hp7
  have hS3 : (p : ZMod (p ^ 5)) ^ 4 *
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * (inv5 p j) ^ 2 * inv5 p (i + j)) = 0 := by
    have hsym : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * (inv5 p j) ^ 2 * inv5 p (i + j)) =
        ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), (inv5 p i) ^ 2 * inv5 p j * inv5 p (i + j) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
      · intro x hx; simp only [mem_sigma, mem_Ico] at hx ⊢; omega
      · intro x₁ _ x₂ _ heq
        have h1 : x₁.2 = x₂.2 := congrArg Sigma.fst heq
        have h2 : x₁.1 = x₂.1 := by simpa using congrArg Sigma.snd heq
        exact sigma2_ext (by omega) (by omega)
      · intro y hy; simp only [mem_sigma, mem_Ico] at hy
        exact ⟨⟨y.2, y.1⟩, by simp only [mem_sigma, mem_Ico]; omega, rfl⟩
      · intro x _; dsimp only; rw [add_comm]; ring
    rw [hsym]; exact hS2
  have hS4 : (p : ZMod (p ^ 5)) ^ 4 *
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i),
        inv5 p i * inv5 p j * inv5 p (i + j) * h1 p (i + j - 1)) = 0 := by
    have hgroup : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i),
          inv5 p i * inv5 p j * inv5 p (i + j) * h1 p (i + j - 1)) =
        4 * h211 p (p - 1) + 2 * h22 p (p - 1) := by
      have hre : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i),
            inv5 p i * inv5 p j * inv5 p (i + j) * h1 p (i + j - 1)) =
          ∑ s ∈ Ico 1 p, inv5 p s * h1 p (s - 1) * (∑ i ∈ Ico 1 s, inv5 p i * inv5 p (s - i)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ => ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ ?_
        · intro x hx; simp only [mem_sigma, mem_Ico] at hx ⊢; omega
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 : x₁.1 + x₁.2 = x₂.1 + x₂.2 := congrArg Sigma.fst heq
          have h2 : x₁.1 = x₂.1 := by simpa using congrArg Sigma.snd heq
          exact sigma2_ext (by omega) (by omega)
        · intro y hy; simp only [mem_sigma, mem_Ico] at hy
          refine ⟨⟨y.2, y.1 - y.2⟩, ?_, ?_⟩
          · simp only [mem_sigma, mem_Ico]; omega
          · exact sigma2_ext (by dsimp only; omega) rfl
        · intro x _; dsimp only; rw [Nat.add_sub_cancel_left]; ring
      rw [hre]
      have hinner : ∀ s ∈ Ico 1 p,
          inv5 p s * h1 p (s - 1) * (∑ i ∈ Ico 1 s, inv5 p i * inv5 p (s - i)) =
            4 * ((inv5 p s) ^ 2 * h11 p (s - 1)) + 2 * ((inv5 p s) ^ 2 * h2 p (s - 1)) := by
        intro s hs
        rw [sum_inv_pair hp (mem_Ico.mp hs).1 (mem_Ico.mp hs).2]
        have h2s := two_mul_h11 p (s - 1)
        linear_combination -2 * (inv5 p s) ^ 2 * h2s
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Ico_one_p_eq hp]
      rfl
    rw [hgroup]
    linear_combination 4 * p4_mul_H211 hp hp7 + 2 * p4_mul_H22 hp hp7
  linear_combination -6 * hS1 - 6 * hS2 - 6 * hS3 + 6 * hS4

private lemma piece_P3_lt (hp : p.Prime) (hp7 : 7 ≤ p) :
    4 * (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
      fp p i * fp p j * fp p k * (p.choose (i + j + k) : ZMod (p ^ 5))) = 0 := by
  have hterm : ∀ i ∈ Ico 1 p, ∀ j ∈ Ico 1 (p - i), ∀ k ∈ Ico 1 (p - i - j),
      fp p i * fp p j * fp p k * (p.choose (i + j + k) : ZMod (p ^ 5)) =
        (p : ZMod (p ^ 5)) ^ 4 * (inv5 p i * inv5 p j * inv5 p k * inv5 p (i + j + k)) := by
    intro i hi j hj k hk
    have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
    have hip : i < p := (mem_Ico.mp hi).2
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    have hjpi : j < p - i := (mem_Ico.mp hj).2
    have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
    have hkpij : k < p - i - j := (mem_Ico.mp hk).2
    rw [fp_eq hp hi1 hip, fp_eq hp hj1 (by omega), fp_eq hp hk1 (by omega),
        choose_p_eq hp (by omega) (by omega),
        show Ico 1 (i + j + k) = Ico 1 ((i + j + k - 1) + 1) by congr 1; omega,
        prod_one_sub_p_inv]
    have hsign : (-1 : ZMod (p ^ 5)) ^ (i - 1) * (-1 : ZMod (p ^ 5)) ^ (j - 1) *
        (-1 : ZMod (p ^ 5)) ^ (k - 1) * (-1 : ZMod (p ^ 5)) ^ (i + j + k - 1) = 1 := by
      rw [← pow_add, ← pow_add, ← pow_add,
          show i - 1 + (j - 1) + (k - 1) + (i + j + k - 1) = 2 * (i + j + k - 2) by omega,
          pow_mul]
      norm_num
    have hp5 := p_pow_five_eq_zero p
    set P : ZMod (p ^ 5) := (p : ZMod (p ^ 5))
    have hkill : ∀ (a : ZMod (p ^ 5)), P ^ 4 * (1 + P * a) = P ^ 4 := fun a => by
      linear_combination a * hp5
    have hkill2 : ∀ (a : ZMod (p ^ 5)), P ^ 4 * (1 - P ^ 2 * a) = P ^ 4 := fun a => by
      linear_combination -P * a * hp5
    set Q := 1 - P * h1 p (i + j + k - 1) + P ^ 2 * h11 p (i + j + k - 1) -
      P ^ 3 * h111 p (i + j + k - 1) + P ^ 4 * h1111 p (i + j + k - 1)
    have hkillQ : P ^ 4 * Q = P ^ 4 := by
      change P ^ 4 * (1 - P * h1 p (i + j + k - 1) + P ^ 2 * h11 p (i + j + k - 1) -
        P ^ 3 * h111 p (i + j + k - 1) + P ^ 4 * h1111 p (i + j + k - 1)) = P ^ 4
      linear_combination (-h1 p (i + j + k - 1) + P * h11 p (i + j + k - 1) -
        P ^ 2 * h111 p (i + j + k - 1) + P ^ 3 * h1111 p (i + j + k - 1)) * hp5
    calc
      ((-1 : ZMod (p ^ 5)) ^ (i - 1) * P * inv5 p i * (1 + P * inv5 p i) * (1 - P ^ 2 * h2 p (i - 1))) *
      ((-1 : ZMod (p ^ 5)) ^ (j - 1) * P * inv5 p j * (1 + P * inv5 p j) * (1 - P ^ 2 * h2 p (j - 1))) *
      ((-1 : ZMod (p ^ 5)) ^ (k - 1) * P * inv5 p k * (1 + P * inv5 p k) * (1 - P ^ 2 * h2 p (k - 1))) *
      ((-1 : ZMod (p ^ 5)) ^ (i + j + k - 1) * P * inv5 p (i + j + k) * Q)
        = ((-1 : ZMod (p ^ 5)) ^ (i - 1) * (-1 : ZMod (p ^ 5)) ^ (j - 1) *
            (-1 : ZMod (p ^ 5)) ^ (k - 1) * (-1 : ZMod (p ^ 5)) ^ (i + j + k - 1)) *
          (inv5 p i * inv5 p j * inv5 p k * inv5 p (i + j + k)) *
          (1 + P * inv5 p i) * (1 - P ^ 2 * h2 p (i - 1)) *
          (1 + P * inv5 p j) * (1 - P ^ 2 * h2 p (j - 1)) *
          (1 + P * inv5 p k) * (1 - P ^ 2 * h2 p (k - 1)) * (P ^ 4 * Q) := by ring
      _ = (inv5 p i * inv5 p j * inv5 p k * inv5 p (i + j + k)) *
          (1 + P * inv5 p i) * (1 - P ^ 2 * h2 p (i - 1)) *
          (1 + P * inv5 p j) * (1 - P ^ 2 * h2 p (j - 1)) *
          (1 + P * inv5 p k) * (P ^ 4 * (1 - P ^ 2 * h2 p (k - 1))) := by
          rw [hsign, one_mul, hkillQ]; ring
      _ = (inv5 p i * inv5 p j * inv5 p k * inv5 p (i + j + k)) *
          (1 + P * inv5 p i) * (1 - P ^ 2 * h2 p (i - 1)) *
          (1 + P * inv5 p j) * (1 - P ^ 2 * h2 p (j - 1)) * (P ^ 4 * (1 + P * inv5 p k)) := by
          rw [hkill2]; ring
      _ = (inv5 p i * inv5 p j * inv5 p k * inv5 p (i + j + k)) *
          (1 + P * inv5 p i) * (1 - P ^ 2 * h2 p (i - 1)) *
          (1 + P * inv5 p j) * (P ^ 4 * (1 - P ^ 2 * h2 p (j - 1))) := by
          rw [hkill]; ring
      _ = (inv5 p i * inv5 p j * inv5 p k * inv5 p (i + j + k)) *
          (1 + P * inv5 p i) * (1 - P ^ 2 * h2 p (i - 1)) * (P ^ 4 * (1 + P * inv5 p j)) := by
          rw [hkill2]; ring
      _ = (inv5 p i * inv5 p j * inv5 p k * inv5 p (i + j + k)) *
          (1 + P * inv5 p i) * (P ^ 4 * (1 - P ^ 2 * h2 p (i - 1))) := by
          rw [hkill]; ring
      _ = (inv5 p i * inv5 p j * inv5 p k * inv5 p (i + j + k)) *
          (P ^ 4 * (1 + P * inv5 p i)) := by rw [hkill2]; ring
      _ = _ := by rw [hkill]; ring
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj =>
      Finset.sum_congr rfl (hterm i hi j hj)))]
  simp only [← Finset.mul_sum]
  have hgroup : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
        inv5 p i * inv5 p j * inv5 p k * inv5 p (i + j + k)) =
      6 * h211 p (p - 1) := by
    have hre : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
          inv5 p i * inv5 p j * inv5 p k * inv5 p (i + j + k)) =
        ∑ s ∈ Ico 1 p, inv5 p s *
          (∑ i ∈ Ico 1 s, ∑ j ∈ Ico 1 (s - i), inv5 p i * inv5 p j * inv5 p (s - i - j)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨⟨x.1.1 + x.1.2 + x.2, x.1.1⟩, x.1.2⟩) ?_ ?_ ?_ ?_
      · intro x hx; simp only [mem_sigma, mem_Ico] at hx ⊢; omega
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [mem_sigma, mem_Ico] at hx₁ hx₂
        have hsum : x₁.1.1 + x₁.1.2 + x₁.2 = x₂.1.1 + x₂.1.2 + x₂.2 :=
          congrArg (fun z => z.1.1) heq
        have hi : x₁.1.1 = x₂.1.1 := congrArg (fun z => z.1.2) heq
        have hj : x₁.1.2 = x₂.1.2 := by simpa using congrArg Sigma.snd heq
        exact sigma3_ext (by omega) (by omega) (by omega)
      · intro y hy; simp only [mem_sigma, mem_Ico] at hy
        refine ⟨⟨⟨y.1.2, y.2⟩, y.1.1 - y.1.2 - y.2⟩, ?_, ?_⟩
        · simp only [mem_sigma, mem_Ico]; omega
        · exact sigma3_ext (by dsimp only; omega) rfl rfl
      · intro x _; dsimp only
        rw [show x.1.1 + x.1.2 + x.2 - x.1.1 - x.1.2 = x.2 by omega]; ring
    rw [hre, h211, Ico_one_p_eq hp, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro s hs
    rw [sum_inv_triple hp (mem_Ico.mp hs).1 (mem_Ico.mp hs).2]; ring
  rw [hgroup]
  linear_combination 24 * p4_mul_H211 hp hp7

private lemma piece_P3_eq (hp : p.Prime) (hp7 : 7 ≤ p) :
    4 * (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), fp p i * fp p j * fp p (p - i - j)) =
      24 * (p : ZMod (p ^ 5)) * h1 p (p - 1) := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hterm : ∀ i ∈ Ico 1 p, ∀ j ∈ Ico 1 (p - i),
      fp p i * fp p j * fp p (p - i - j) =
        (p : ZMod (p ^ 5)) ^ 3 * (inv5 p i * inv5 p j * inv5 p (p - i - j)) +
        (p : ZMod (p ^ 5)) ^ 4 * ((inv5 p i) ^ 2 * inv5 p j * inv5 p (p - i - j)) +
        (p : ZMod (p ^ 5)) ^ 4 * (inv5 p i * (inv5 p j) ^ 2 * inv5 p (p - i - j)) +
        (p : ZMod (p ^ 5)) ^ 4 * (inv5 p i * inv5 p j * (inv5 p (p - i - j)) ^ 2) := by
    intro i hi j hj
    have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
    have hip : i < p := (mem_Ico.mp hi).2
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    have hjpi : j < p - i := (mem_Ico.mp hj).2
    have hk1 : 1 ≤ p - i - j := by omega
    have hkp : p - i - j < p := by omega
    rw [fp_eq hp hi1 hip, fp_eq hp hj1 (by omega), fp_eq hp hk1 hkp]
    have hsign : (-1 : ZMod (p ^ 5)) ^ (i - 1) * (-1 : ZMod (p ^ 5)) ^ (j - 1) *
        (-1 : ZMod (p ^ 5)) ^ (p - i - j - 1) = 1 := by
      rw [← pow_add, ← pow_add, show i - 1 + (j - 1) + (p - i - j - 1) = p - 3 by omega]
      rcases hodd with ⟨m, hm⟩
      rw [show p - 3 = 2 * (m - 1) by omega, pow_mul]
      norm_num
    have hp5 := p_pow_five_eq_zero p
    set P : ZMod (p ^ 5) := (p : ZMod (p ^ 5))
    set ui := inv5 p i
    set uj := inv5 p j
    set uk := inv5 p (p - i - j)
    have hdrop : ∀ (a : ZMod (p ^ 5)), P ^ 3 * (1 - P ^ 2 * a) = P ^ 3 := fun a => by
      linear_combination -a * hp5
    calc
      ((-1 : ZMod (p ^ 5)) ^ (i - 1) * P * ui * (1 + P * ui) * (1 - P ^ 2 * h2 p (i - 1))) *
      ((-1 : ZMod (p ^ 5)) ^ (j - 1) * P * uj * (1 + P * uj) * (1 - P ^ 2 * h2 p (j - 1))) *
      ((-1 : ZMod (p ^ 5)) ^ (p - i - j - 1) * P * uk * (1 + P * uk) *
        (1 - P ^ 2 * h2 p (p - i - j - 1)))
        = ((-1 : ZMod (p ^ 5)) ^ (i - 1) * (-1 : ZMod (p ^ 5)) ^ (j - 1) *
            (-1 : ZMod (p ^ 5)) ^ (p - i - j - 1)) *
          (ui * uj * uk * (1 + P * ui) * (1 + P * uj) * (1 + P * uk)) *
          (1 - P ^ 2 * h2 p (i - 1)) * (1 - P ^ 2 * h2 p (j - 1)) *
          (P ^ 3 * (1 - P ^ 2 * h2 p (p - i - j - 1))) := by ring
      _ = (ui * uj * uk * (1 + P * ui) * (1 + P * uj) * (1 + P * uk)) *
          (1 - P ^ 2 * h2 p (i - 1)) * (P ^ 3 * (1 - P ^ 2 * h2 p (j - 1))) := by
          rw [hsign, one_mul, hdrop]; ring
      _ = (ui * uj * uk * (1 + P * ui) * (1 + P * uj) * (1 + P * uk)) *
          (P ^ 3 * (1 - P ^ 2 * h2 p (i - 1))) := by rw [hdrop]; ring
      _ = P ^ 3 * ui * uj * uk * (1 + P * ui) * (1 + P * uj) * (1 + P * uk) := by
          rw [hdrop]; ring
      _ = _ := by
          linear_combination (ui * uj * uk * (ui * uj + ui * uk + uj * uk + P * ui * uj * uk)) * hp5
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (hterm i hi))]
  have hpull : ∀ (c : ZMod (p ^ 5)) (f : ℕ → ℕ → ZMod (p ^ 5)),
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), c * f i j) =
      c * ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), f i j := fun c f => by
    simp only [Finset.mul_sum]
  simp only [Finset.sum_add_distrib, hpull]
  have hS0 := p3_mul_sum_inv_triple_eq_p hp hp7
  have hS3 := p4_mul_sum_inv_triple_sq_eq_p hp hp7
  have hS2 : (p : ZMod (p ^ 5)) ^ 4 *
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * (inv5 p j) ^ 2 * inv5 p (p - i - j)) = 0 := by
    have hre : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i),
          inv5 p i * (inv5 p j) ^ 2 * inv5 p (p - i - j)) =
        ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p j * (inv5 p (p - i - j)) ^ 2 := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      refine Finset.sum_bij (fun j _ => p - i - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_Ico] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; simp only [mem_Ico] at hj₁ hj₂; omega
      · intro k hk; simp only [mem_Ico] at hk
        exact ⟨p - i - k, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; simp only [mem_Ico] at hj
        rw [show p - i - (p - i - j) = j by omega]; ring
    rw [hre]; exact hS3
  have hS1 : (p : ZMod (p ^ 5)) ^ 4 *
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), (inv5 p i) ^ 2 * inv5 p j * inv5 p (p - i - j)) = 0 := by
    have hre : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i),
          (inv5 p i) ^ 2 * inv5 p j * inv5 p (p - i - j)) =
        ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * (inv5 p j) ^ 2 * inv5 p (p - i - j) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
      · intro x hx; simp only [mem_sigma, mem_Ico] at hx ⊢; omega
      · intro x₁ _ x₂ _ heq
        have h1 : x₁.2 = x₂.2 := congrArg Sigma.fst heq
        have h2 : x₁.1 = x₂.1 := by simpa using congrArg Sigma.snd heq
        exact sigma2_ext (by omega) (by omega)
      · intro y hy; simp only [mem_sigma, mem_Ico] at hy
        exact ⟨⟨y.2, y.1⟩, by simp only [mem_sigma, mem_Ico]; omega, rfl⟩
      · intro x _; dsimp only; rw [show p - x.2 - x.1 = p - x.1 - x.2 by omega]; ring
    rw [hre]; exact hS2
  linear_combination 4 * hS0 + 4 * hS1 + 4 * hS2 + 4 * hS3

private lemma piece_P4_eq (hp : p.Prime) (hp7 : 7 ≤ p) :
    ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
      fp p i * fp p j * fp p k * fp p (p - i - j - k) = 0 := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hterm : ∀ i ∈ Ico 1 p, ∀ j ∈ Ico 1 (p - i), ∀ k ∈ Ico 1 (p - i - j),
      fp p i * fp p j * fp p k * fp p (p - i - j - k) =
        -(p : ZMod (p ^ 5)) ^ 4 * (inv5 p i * inv5 p j * inv5 p k * inv5 p (p - i - j - k)) := by
    intro i hi j hj k hk
    have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
    have hip : i < p := (mem_Ico.mp hi).2
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    have hjpi : j < p - i := (mem_Ico.mp hj).2
    have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
    have hkpij : k < p - i - j := (mem_Ico.mp hk).2
    have hl1 : 1 ≤ p - i - j - k := by omega
    have hlp : p - i - j - k < p := by omega
    rw [fp_eq hp hi1 hip, fp_eq hp hj1 (by omega), fp_eq hp hk1 (by omega), fp_eq hp hl1 hlp]
    have hsign : (-1 : ZMod (p ^ 5)) ^ (i - 1) * (-1 : ZMod (p ^ 5)) ^ (j - 1) *
        (-1 : ZMod (p ^ 5)) ^ (k - 1) * (-1 : ZMod (p ^ 5)) ^ (p - i - j - k - 1) = -1 := by
      rw [← pow_add, ← pow_add, ← pow_add,
          show i - 1 + (j - 1) + (k - 1) + (p - i - j - k - 1) = p - 4 by omega]
      rcases hodd with ⟨m, hm⟩
      rw [show p - 4 = 2 * (m - 2) + 1 by omega, pow_add, pow_mul]
      norm_num
    have hp5 := p_pow_five_eq_zero p
    set P : ZMod (p ^ 5) := (p : ZMod (p ^ 5))
    have hkill : ∀ (a : ZMod (p ^ 5)), P ^ 4 * (1 + P * a) = P ^ 4 := fun a => by
      linear_combination a * hp5
    have hkill2 : ∀ (a : ZMod (p ^ 5)), P ^ 4 * (1 - P ^ 2 * a) = P ^ 4 := fun a => by
      linear_combination -P * a * hp5
    calc
      ((-1 : ZMod (p ^ 5)) ^ (i - 1) * P * inv5 p i * (1 + P * inv5 p i) * (1 - P ^ 2 * h2 p (i - 1))) *
      ((-1 : ZMod (p ^ 5)) ^ (j - 1) * P * inv5 p j * (1 + P * inv5 p j) * (1 - P ^ 2 * h2 p (j - 1))) *
      ((-1 : ZMod (p ^ 5)) ^ (k - 1) * P * inv5 p k * (1 + P * inv5 p k) * (1 - P ^ 2 * h2 p (k - 1))) *
      ((-1 : ZMod (p ^ 5)) ^ (p - i - j - k - 1) * P * inv5 p (p - i - j - k) *
        (1 + P * inv5 p (p - i - j - k)) * (1 - P ^ 2 * h2 p (p - i - j - k - 1)))
        = ((-1 : ZMod (p ^ 5)) ^ (i - 1) * (-1 : ZMod (p ^ 5)) ^ (j - 1) *
            (-1 : ZMod (p ^ 5)) ^ (k - 1) * (-1 : ZMod (p ^ 5)) ^ (p - i - j - k - 1)) *
          (inv5 p i * inv5 p j * inv5 p k * inv5 p (p - i - j - k)) *
          (1 + P * inv5 p i) * (1 - P ^ 2 * h2 p (i - 1)) *
          (1 + P * inv5 p j) * (1 - P ^ 2 * h2 p (j - 1)) *
          (1 + P * inv5 p k) * (1 - P ^ 2 * h2 p (k - 1)) *
          (1 + P * inv5 p (p - i - j - k)) *
          (P ^ 4 * (1 - P ^ 2 * h2 p (p - i - j - k - 1))) := by ring
      _ = -(inv5 p i * inv5 p j * inv5 p k * inv5 p (p - i - j - k)) *
          (1 + P * inv5 p i) * (1 - P ^ 2 * h2 p (i - 1)) *
          (1 + P * inv5 p j) * (1 - P ^ 2 * h2 p (j - 1)) *
          (1 + P * inv5 p k) * (1 - P ^ 2 * h2 p (k - 1)) *
          (P ^ 4 * (1 + P * inv5 p (p - i - j - k))) := by rw [hsign, hkill2]; ring
      _ = -(inv5 p i * inv5 p j * inv5 p k * inv5 p (p - i - j - k)) *
          (1 + P * inv5 p i) * (1 - P ^ 2 * h2 p (i - 1)) *
          (1 + P * inv5 p j) * (1 - P ^ 2 * h2 p (j - 1)) *
          (1 + P * inv5 p k) * (P ^ 4 * (1 - P ^ 2 * h2 p (k - 1))) := by rw [hkill]; ring
      _ = -(inv5 p i * inv5 p j * inv5 p k * inv5 p (p - i - j - k)) *
          (1 + P * inv5 p i) * (1 - P ^ 2 * h2 p (i - 1)) *
          (1 + P * inv5 p j) * (1 - P ^ 2 * h2 p (j - 1)) *
          (P ^ 4 * (1 + P * inv5 p k)) := by rw [hkill2]; ring
      _ = -(inv5 p i * inv5 p j * inv5 p k * inv5 p (p - i - j - k)) *
          (1 + P * inv5 p i) * (1 - P ^ 2 * h2 p (i - 1)) *
          (1 + P * inv5 p j) * (P ^ 4 * (1 - P ^ 2 * h2 p (j - 1))) := by rw [hkill]; ring
      _ = -(inv5 p i * inv5 p j * inv5 p k * inv5 p (p - i - j - k)) *
          (1 + P * inv5 p i) * (1 - P ^ 2 * h2 p (i - 1)) *
          (P ^ 4 * (1 + P * inv5 p j)) := by rw [hkill2]; ring
      _ = -(inv5 p i * inv5 p j * inv5 p k * inv5 p (p - i - j - k)) *
          (1 + P * inv5 p i) * (P ^ 4 * (1 - P ^ 2 * h2 p (i - 1))) := by rw [hkill]; ring
      _ = -(inv5 p i * inv5 p j * inv5 p k * inv5 p (p - i - j - k)) *
          (P ^ 4 * (1 + P * inv5 p i)) := by rw [hkill2]; ring
      _ = _ := by rw [hkill]; ring
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj =>
      Finset.sum_congr rfl (hterm i hi j hj)))]
  simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [mul_p4_eq_zero_of_cast1_eq_zero hp (cast1_sum_inv_quad_eq_p hp hp7), neg_zero]

private lemma A364115_p_zmod (hp : p.Prime) (hp7 : 7 ≤ p) :
    ((OMA.S_oeis_a364119.A364115 p : ℤ) : ZMod (p ^ 5)) =
      9 + 68 * (p : ZMod (p ^ 5)) * h1 p (p - 1) := by
  have hcast : ((OMA.S_oeis_a364119.A364115 p : ℤ) : ZMod (p ^ 5)) =
      ∑ i ∈ range (p + 1), ∑ j ∈ range (p + 1), ∑ k ∈ range (p + 1), ∑ l ∈ range (p + 1),
        fp p i * fp p j * fp p k * fp p l * (p.choose (i + j + k + l) : ZMod (p ^ 5)) := by
    unfold OMA.S_oeis_a364119.A364115
    push_cast
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
      Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))))
    unfold fp; ring
  rw [hcast]
  have hfg0 : fp p 0 = 1 := by simp [fp]
  have hfgp : fp p p = ((2 * p).choose p : ZMod (p ^ 5)) := by
    simp [fp, two_mul]
  rw [sum_four_range_succ_of_vanish p hp.pos (fp p) (fun m => (p.choose m : ZMod (p ^ 5)))
        hfg0 (fun m hm => by simp [Nat.choose_eq_zero_of_lt hm]) (by simp)]
  have hrange : range p = insert 0 (Ico 1 p) := by
    ext x; simp only [mem_range, mem_insert, mem_Ico]; omega
  rw [hrange, sum_four_insert_zero (Ico 1 p) (by simp) (fp p)
        (fun m => (p.choose m : ZMod (p ^ 5))) hfg0]
  -- Split W2, W3, W4 into < p and = p (terms > p vanish!)
  have hW2 : ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 p, fp p i * fp p j * (p.choose (i + j) : ZMod (p ^ 5)) =
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), fp p i * fp p j * (p.choose (i + j) : ZMod (p ^ 5))) +
      (∑ i ∈ Ico 1 p, fp p i * fp p (p - i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
    have hip : i < p := (mem_Ico.mp hi).2
    have hs1 : Ico 1 p = Ico 1 (p - i + 1) ∪ Ico (p - i + 1) p :=
      (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    rw [hs1, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 (p - i + 1) p),
        Finset.sum_Ico_succ_top (by omega)]
    have hgt : ∑ j ∈ Ico (p - i + 1) p, fp p i * fp p j * (p.choose (i + j) : ZMod (p ^ 5)) = 0 :=
      Finset.sum_eq_zero (fun j hj => by
        rw [Nat.choose_eq_zero_of_lt (by have := (mem_Ico.mp hj).1; omega), Nat.cast_zero, mul_zero])
    rw [hgt, add_zero, show i + (p - i) = p by omega, Nat.choose_self, Nat.cast_one, mul_one]
  have hW3 : ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 p, ∑ k ∈ Ico 1 p,
        fp p i * fp p j * fp p k * (p.choose (i + j + k) : ZMod (p ^ 5)) =
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
        fp p i * fp p j * fp p k * (p.choose (i + j + k) : ZMod (p ^ 5))) +
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), fp p i * fp p j * fp p (p - i - j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
    have hip : i < p := (mem_Ico.mp hi).2
    rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ p - i) (by omega : p - i ≤ p)]
    have hjgt : ∑ j ∈ Ico (p - i) p, ∑ k ∈ Ico 1 p,
        fp p i * fp p j * fp p k * (p.choose (i + j + k) : ZMod (p ^ 5)) = 0 :=
      Finset.sum_eq_zero (fun j hj => Finset.sum_eq_zero (fun k hk => by
        rw [Nat.choose_eq_zero_of_lt (by have := (mem_Ico.mp hj).1; have := (mem_Ico.mp hk).1; omega),
            Nat.cast_zero, mul_zero]))
    rw [hjgt, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    have hjpi : j < p - i := (mem_Ico.mp hj).2
    rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ p - i - j + 1) (by omega : p - i - j + 1 ≤ p),
        Finset.sum_Ico_succ_top (by omega)]
    have hkgt : ∑ k ∈ Ico (p - i - j + 1) p,
        fp p i * fp p j * fp p k * (p.choose (i + j + k) : ZMod (p ^ 5)) = 0 :=
      Finset.sum_eq_zero (fun k hk => by
        rw [Nat.choose_eq_zero_of_lt (by have := (mem_Ico.mp hk).1; omega), Nat.cast_zero, mul_zero])
    rw [hkgt, add_zero, show i + j + (p - i - j) = p by omega, Nat.choose_self, Nat.cast_one,
        mul_one]
  have hW4 : ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 p, ∑ k ∈ Ico 1 p, ∑ l ∈ Ico 1 p,
        fp p i * fp p j * fp p k * fp p l * (p.choose (i + j + k + l) : ZMod (p ^ 5)) =
      ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
        fp p i * fp p j * fp p k * fp p (p - i - j - k) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
    have hip : i < p := (mem_Ico.mp hi).2
    rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ p - i) (by omega : p - i ≤ p)]
    have hjgt : ∑ j ∈ Ico (p - i) p, ∑ k ∈ Ico 1 p, ∑ l ∈ Ico 1 p,
        fp p i * fp p j * fp p k * fp p l * (p.choose (i + j + k + l) : ZMod (p ^ 5)) = 0 :=
      Finset.sum_eq_zero (fun j hj => Finset.sum_eq_zero (fun k hk => Finset.sum_eq_zero (fun l hl => by
        rw [Nat.choose_eq_zero_of_lt (by
          have := (mem_Ico.mp hj).1; have := (mem_Ico.mp hk).1; have := (mem_Ico.mp hl).1; omega),
          Nat.cast_zero, mul_zero])))
    rw [hjgt, add_zero]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    have hjpi : j < p - i := (mem_Ico.mp hj).2
    rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ p - i - j) (by omega : p - i - j ≤ p)]
    have hkgt : ∑ k ∈ Ico (p - i - j) p, ∑ l ∈ Ico 1 p,
        fp p i * fp p j * fp p k * fp p l * (p.choose (i + j + k + l) : ZMod (p ^ 5)) = 0 :=
      Finset.sum_eq_zero (fun k hk => Finset.sum_eq_zero (fun l hl => by
        rw [Nat.choose_eq_zero_of_lt (by
          have := (mem_Ico.mp hk).1; have := (mem_Ico.mp hl).1; omega),
          Nat.cast_zero, mul_zero]))
    rw [hkgt, add_zero]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
    have hkpij : k < p - i - j := (mem_Ico.mp hk).2
    -- Only l = p - i - j - k survives (l < gives P^5 = 0, l > gives choose = 0)
    rw [Finset.sum_eq_single (p - i - j - k)]
    · rw [show i + j + k + (p - i - j - k) = p by omega, Nat.choose_self, Nat.cast_one, mul_one]
    · intro l hl hne
      have hl1 : 1 ≤ l := (mem_Ico.mp hl).1
      have hlp : l < p := (mem_Ico.mp hl).2
      by_cases hlt : i + j + k + l < p
      · rw [fp_eq hp hi1 hip, fp_eq hp hj1 (by omega), fp_eq hp hk1 (by omega),
            fp_eq hp hl1 hlp, choose_p_eq hp (by omega) hlt]
        have hp5 := p_pow_five_eq_zero p
        set P : ZMod (p ^ 5) := (p : ZMod (p ^ 5))
        calc _ = P ^ 5 * (((-1 : ZMod (p ^ 5)) ^ (i - 1) * inv5 p i * (1 + P * inv5 p i) *
              (1 - P ^ 2 * h2 p (i - 1))) *
            ((-1 : ZMod (p ^ 5)) ^ (j - 1) * inv5 p j * (1 + P * inv5 p j) *
              (1 - P ^ 2 * h2 p (j - 1))) *
            ((-1 : ZMod (p ^ 5)) ^ (k - 1) * inv5 p k * (1 + P * inv5 p k) *
              (1 - P ^ 2 * h2 p (k - 1))) *
            ((-1 : ZMod (p ^ 5)) ^ (l - 1) * inv5 p l * (1 + P * inv5 p l) *
              (1 - P ^ 2 * h2 p (l - 1))) *
            ((-1 : ZMod (p ^ 5)) ^ (i + j + k + l - 1) * inv5 p (i + j + k + l) *
              ∏ u ∈ Ico 1 (i + j + k + l), (1 - P * inv5 p u))) := by ring
          _ = 0 := by rw [hp5, zero_mul]
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    · intro hnot
      exact absurd (mem_Ico.mpr ⟨by omega, by omega⟩) hnot
  rw [hfgp, Nat.choose_zero_right, Nat.cast_one,
      hW2, hW3, hW4, mul_add 6, mul_add 4, choose_two_p hp hp7,
      piece_P1 hp hp7, piece_P2_lt hp hp7, piece_P2_eq hp hp7,
      piece_P3_lt hp hp7, piece_P3_eq hp hp7, piece_P4_eq hp hp7]
  ring

/-! ### Evaluation of MINUS pieces (`A364115 (p - 1)`) -/

private lemma piece_M1 (hp : p.Prime) (hp7 : 7 ≤ p) :
    4 * (∑ k ∈ Ico 1 p, fm p k * ((p - 1).choose k : ZMod (p ^ 5))) =
      -20 * (p : ZMod (p ^ 5)) * h1 p (p - 1) := by
  have hterm : ∀ k ∈ Ico 1 p,
      fm p k * ((p - 1).choose k : ZMod (p ^ 5)) =
        (p : ZMod (p ^ 5)) * inv5 p k +
        (p : ZMod (p ^ 5)) ^ 2 * (-2 * (inv5 p k) ^ 2 - inv5 p k * h1 p (k - 1)) +
        (p : ZMod (p ^ 5)) ^ 3 *
          ((inv5 p k) ^ 3 + 2 * (inv5 p k) ^ 2 * h1 p (k - 1) +
            inv5 p k * h11 p (k - 1) - inv5 p k * h2 p (k - 1)) +
        (p : ZMod (p ^ 5)) ^ 4 *
          (-(inv5 p k) ^ 3 * h1 p (k - 1) - 2 * (inv5 p k) ^ 2 * h11 p (k - 1) +
            2 * (inv5 p k) ^ 2 * h2 p (k - 1) - inv5 p k * h111 p (k - 1) +
            inv5 p k * h21 p (k - 1) + inv5 p k * h12 p (k - 1) +
            inv5 p k * h3 p (k - 1)) := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
    have hkp : k < p := (mem_Ico.mp hk).2
    rw [fm_eq hp hk1 hkp, choose_p_sub_one_eq hp hkp,
        Finset.prod_Ico_succ_top hk1,
        show Ico 1 k = Ico 1 ((k - 1) + 1) by congr 1; omega, prod_one_sub_p_inv]
    have hsign : (-1 : ZMod (p ^ 5)) ^ k * (-1 : ZMod (p ^ 5)) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    have h12rel := h21_add_h12 p (k - 1)
    have hp5 := p_pow_five_eq_zero p
    set P : ZMod (p ^ 5) := (p : ZMod (p ^ 5))
    set u : ZMod (p ^ 5) := inv5 p k
    set s1 := h1 p (k - 1)
    set s2 := h2 p (k - 1)
    set s3 := h3 p (k - 1)
    set s11 := h11 p (k - 1)
    set s111 := h111 p (k - 1)
    set s1111 := h1111 p (k - 1)
    set s21 := h21 p (k - 1)
    set s12 := h12 p (k - 1)
    have h1 : ((-1 : ZMod (p ^ 5)) ^ k * P * u * (1 - P * u) * (1 - P ^ 2 * s2)) *
        ((-1 : ZMod (p ^ 5)) ^ k *
          ((1 - P * s1 + P ^ 2 * s11 - P ^ 3 * s111 + P ^ 4 * s1111) * (1 - P * u))) =
        P * u * (1 - P * u) ^ 2 * (1 - P ^ 2 * s2) *
          (1 - P * s1 + P ^ 2 * s11 - P ^ 3 * s111 + P ^ 4 * s1111) := by
      calc _ = ((-1 : ZMod (p ^ 5)) ^ k * (-1 : ZMod (p ^ 5)) ^ k) *
            (P * u * (1 - P * u) ^ 2 * (1 - P ^ 2 * s2) *
              (1 - P * s1 + P ^ 2 * s11 - P ^ 3 * s111 + P ^ 4 * s1111)) := by ring
        _ = _ := by rw [hsign, one_mul]
    rw [h1]
    have hdrop : P * (1 - P * s1 + P ^ 2 * s11 - P ^ 3 * s111 + P ^ 4 * s1111) =
        P * (1 - P * s1 + P ^ 2 * s11 - P ^ 3 * s111) := by
      linear_combination s1111 * hp5
    calc
      P * u * (1 - P * u) ^ 2 * (1 - P ^ 2 * s2) *
          (1 - P * s1 + P ^ 2 * s11 - P ^ 3 * s111 + P ^ 4 * s1111)
        = u * (1 - P * u) ^ 2 * (1 - P ^ 2 * s2) *
            (P * (1 - P * s1 + P ^ 2 * s11 - P ^ 3 * s111 + P ^ 4 * s1111)) := by ring
      _ = P * u * (1 - P * u) ^ 2 * (1 - P ^ 2 * s2) *
            (1 - P * s1 + P ^ 2 * s11 - P ^ 3 * s111) := by rw [hdrop]; ring
      _ = _ := by
          linear_combination -P ^ 4 * u * h12rel +
            (u ^ 3 * s11 + 2 * u ^ 2 * s111 + u * s1111 * 0 - u ^ 3 * s2 -
              2 * u ^ 2 * s1 * s2 - u * s11 * s2 +
              P * (-u ^ 3 * s111 + u ^ 3 * s1 * s2 + 2 * u ^ 2 * s11 * s2 + u * s111 * s2) +
              P ^ 2 * (-u ^ 3 * s11 * s2 - 2 * u ^ 2 * s111 * s2) +
              P ^ 3 * u ^ 3 * s111 * s2) * hp5
  rw [Finset.sum_congr rfl hterm]
  simp only [neg_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, ← Ico_one_p_eq hp]
  have hdef : 4 * ((p : ZMod (p ^ 5)) * (∑ k ∈ Ico 1 (p - 1 + 1), inv5 p k) +
      (p : ZMod (p ^ 5)) ^ 2 *
        (-(2 * ∑ k ∈ Ico 1 (p - 1 + 1), (inv5 p k) ^ 2) -
          ∑ k ∈ Ico 1 (p - 1 + 1), inv5 p k * h1 p (k - 1)) +
      (p : ZMod (p ^ 5)) ^ 3 *
        ((∑ k ∈ Ico 1 (p - 1 + 1), (inv5 p k) ^ 3) +
          2 * (∑ k ∈ Ico 1 (p - 1 + 1), (inv5 p k) ^ 2 * h1 p (k - 1)) +
          (∑ k ∈ Ico 1 (p - 1 + 1), inv5 p k * h11 p (k - 1)) -
          ∑ k ∈ Ico 1 (p - 1 + 1), inv5 p k * h2 p (k - 1)) +
      (p : ZMod (p ^ 5)) ^ 4 *
        (-(∑ k ∈ Ico 1 (p - 1 + 1), (inv5 p k) ^ 3 * h1 p (k - 1)) -
          2 * (∑ k ∈ Ico 1 (p - 1 + 1), (inv5 p k) ^ 2 * h11 p (k - 1)) +
          2 * (∑ k ∈ Ico 1 (p - 1 + 1), (inv5 p k) ^ 2 * h2 p (k - 1)) -
          (∑ k ∈ Ico 1 (p - 1 + 1), inv5 p k * h111 p (k - 1)) +
          (∑ k ∈ Ico 1 (p - 1 + 1), inv5 p k * h21 p (k - 1)) +
          (∑ k ∈ Ico 1 (p - 1 + 1), inv5 p k * h12 p (k - 1)) +
          ∑ k ∈ Ico 1 (p - 1 + 1), inv5 p k * h3 p (k - 1))) =
      4 * ((p : ZMod (p ^ 5)) * h1 p (p - 1) +
        (p : ZMod (p ^ 5)) ^ 2 * (-(2 * h2 p (p - 1)) - h11 p (p - 1)) +
        (p : ZMod (p ^ 5)) ^ 3 * (h3 p (p - 1) + 2 * h21 p (p - 1) + h111 p (p - 1) - h12 p (p - 1)) +
        (p : ZMod (p ^ 5)) ^ 4 * (-h31 p (p - 1) - 2 * h211 p (p - 1) + 2 * h22 p (p - 1) -
          h1111 p (p - 1) + h121 p (p - 1) + h112 p (p - 1) + h13 p (p - 1))) := by
    simp only [h1, h2, h3, h11, h111, h1111, h21, h12, h31, h22, h13, h211, h121, h112]
  rw [hdef]
  have hH2 := p2_mul_H2 hp hp7
  have hH11 := p2_mul_H11 hp hp7
  have hH3 := mul_p3_eq_zero_of_cast2_eq_zero hp (cast2_H3 hp hp7)
  have hH21 := p3_mul_H21 hp hp7
  have hH111 := p3_mul_H111 hp hp7
  have hH12 := p3_mul_H12 hp hp7
  have hH31 := p4_mul_H31 hp hp7
  have hH211 := p4_mul_H211 hp hp7
  have hH22 := p4_mul_H22 hp hp7
  have hH1111 := p4_mul_H1111 hp hp7
  have hH121 := p4_mul_H121 hp hp7
  have hH112 := p4_mul_H112 hp hp7
  have hH13 := p4_mul_H13 hp hp7
  linear_combination -8 * hH2 - 4 * hH11 + 4 * hH3 + 8 * hH21 + 4 * hH111 - 4 * hH12 -
    4 * hH31 - 8 * hH211 + 8 * hH22 - 4 * hH1111 + 4 * hH121 + 4 * hH112 + 4 * hH13

private lemma sum_inv_sq_inv_lt (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 3 *
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), (inv5 p i) ^ 2 * inv5 p j) =
      -3 * (p : ZMod (p ^ 5)) * h1 p (p - 1) := by
  have hinner : ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), (inv5 p i) ^ 2 * inv5 p j =
      ∑ i ∈ Ico 1 p, (inv5 p i) ^ 2 * h1 p (p - 1 - i) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hip : i < p := (mem_Ico.mp hi).2
    rw [← Finset.mul_sum, h1, show p - 1 - i + 1 = p - i by omega]
  rw [hinner, Finset.mul_sum]
  have hterm : ∀ i ∈ Ico 1 p,
      (p : ZMod (p ^ 5)) ^ 3 * ((inv5 p i) ^ 2 * h1 p (p - 1 - i)) =
        (p : ZMod (p ^ 5)) ^ 3 * ((inv5 p i) ^ 2 * h1 p (p - 1)) +
        (p : ZMod (p ^ 5)) ^ 3 * ((inv5 p i) ^ 2 * h1 p (i - 1) + (inv5 p i) ^ 3) +
        (p : ZMod (p ^ 5)) ^ 4 * ((inv5 p i) ^ 2 * h2 p (i - 1) + (inv5 p i) ^ 4) := by
    intro i hi
    have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
    have hip : i < p := (mem_Ico.mp hi).2
    rw [h1_rev_prefix hp hi1 hip]
    have hs1 : h1 p i = h1 p (i - 1) + inv5 p i := by
      simpa [Nat.sub_add_cancel hi1] using h1_succ p (i - 1)
    have hs2 : h2 p i = h2 p (i - 1) + (inv5 p i) ^ 2 := by
      simpa [Nat.sub_add_cancel hi1] using h2_succ p (i - 1)
    rw [hs1, hs2]
    have hp5 := p_pow_five_eq_zero p
    linear_combination
      ((inv5 p i) ^ 2 * (h3 p i + (p : ZMod (p ^ 5)) * h4 p i +
        (p : ZMod (p ^ 5)) ^ 2 * (∑ t ∈ Ico 1 (i + 1), (inv5 p t) ^ 5))) * hp5
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Ico_one_p_eq hp]
  change (p : ZMod (p ^ 5)) ^ 3 * (h2 p (p - 1) * h1 p (p - 1)) +
      (p : ZMod (p ^ 5)) ^ 3 * (h21 p (p - 1) + h3 p (p - 1)) +
      (p : ZMod (p ^ 5)) ^ 4 * (h22 p (p - 1) + h4 p (p - 1)) = _
  rcases exists_mul_p2_of_cast2_eq_zero hp (cast2_H1 hp hp7) with ⟨a1, ha1⟩
  rcases exists_mul_p_of_cast1_eq_zero hp (cast1_H2 hp hp7) with ⟨a2, ha2⟩
  have hp5 := p_pow_five_eq_zero p
  have h12z : (p : ZMod (p ^ 5)) ^ 3 * (h2 p (p - 1) * h1 p (p - 1)) = 0 := by
    rw [ha1, ha2]; linear_combination (p : ZMod (p ^ 5)) * a1 * a2 * hp5
  have hH21 := p3_mul_H21 hp hp7
  have hH3 := mul_p3_eq_zero_of_cast2_eq_zero hp (cast2_H3 hp hp7)
  have hH22 := p4_mul_H22 hp hp7
  have hH4 := mul_p4_eq_zero_of_cast1_eq_zero hp (cast1_H4 hp hp7)
  linear_combination h12z + hH21 + hH3 + hH22 + hH4

private lemma sum_h1_sum_inv_pair_lt (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 3 *
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p j * h1 p (i + j)) = 0 := by
  have hgroup : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p j * h1 p (i + j)) =
      4 * h111 p (p - 1) + 2 * h12 p (p - 1) + 2 * h21 p (p - 1) := by
    have hre : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p j * h1 p (i + j)) =
        ∑ s ∈ Ico 1 p, h1 p s * (∑ i ∈ Ico 1 s, inv5 p i * inv5 p (s - i)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ ?_
      · intro x hx; simp only [mem_sigma, mem_Ico] at hx ⊢; omega
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 : x₁.1 + x₁.2 = x₂.1 + x₂.2 := congrArg Sigma.fst heq
        have h2 : x₁.1 = x₂.1 := by simpa using congrArg Sigma.snd heq
        exact sigma2_ext (by omega) (by omega)
      · intro y hy; simp only [mem_sigma, mem_Ico] at hy
        refine ⟨⟨y.2, y.1 - y.2⟩, ?_, ?_⟩
        · simp only [mem_sigma, mem_Ico]; omega
        · exact sigma2_ext (by dsimp only; omega) rfl
      · intro x _; dsimp only; rw [Nat.add_sub_cancel_left]; ring
    rw [hre]
    have hinner : ∀ s ∈ Ico 1 p,
        h1 p s * (∑ i ∈ Ico 1 s, inv5 p i * inv5 p (s - i)) =
          4 * (inv5 p s * h11 p (s - 1)) + 2 * (inv5 p s * h2 p (s - 1)) +
            2 * ((inv5 p s) ^ 2 * h1 p (s - 1)) := by
      intro s hs
      have hs1 : 1 ≤ s := (mem_Ico.mp hs).1
      rw [sum_inv_pair hp hs1 (mem_Ico.mp hs).2]
      have hss : h1 p s = h1 p (s - 1) + inv5 p s := by
        simpa [Nat.sub_add_cancel hs1] using h1_succ p (s - 1)
      have h2s := two_mul_h11 p (s - 1)
      rw [hss]
      linear_combination -2 * inv5 p s * h2s
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Ico_one_p_eq hp]
    rfl
  rw [hgroup]
  linear_combination 4 * p3_mul_H111 hp hp7 + 2 * p3_mul_H12 hp hp7 + 2 * p3_mul_H21 hp hp7

private lemma p4_mul_S4_1 (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 4 *
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), (inv5 p i) ^ 2 * (inv5 p j) ^ 2) = 0 := by
  apply mul_p4_eq_zero_of_cast1_eq_zero hp
  have hinner : ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), (inv5 p i) ^ 2 * (inv5 p j) ^ 2 =
      ∑ i ∈ Ico 1 p, (inv5 p i) ^ 2 * h2 p (p - 1 - i) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hip : i < p := (mem_Ico.mp hi).2
    rw [← Finset.mul_sum, h2, show p - 1 - i + 1 = p - i by omega]
  rw [hinner, map_sum]
  have hpt : ∀ i ∈ Ico 1 p,
      cast1 p ((inv5 p i) ^ 2 * h2 p (p - 1 - i)) =
        -cast1 p ((inv5 p i) ^ 2 * h2 p (i - 1) + (inv5 p i) ^ 4) := by
    intro i hi
    have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
    have hip : i < p := (mem_Ico.mp hi).2
    have hsplit : h2 p (p - 1) = h2 p (p - 1 - i) + ∑ t ∈ Ico (p - i) p, (inv5 p t) ^ 2 := by
      rw [h2, h2, Ico_one_p_eq hp, show p - 1 - i + 1 = p - i by omega]
      exact (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
    have htail : cast1 p (∑ t ∈ Ico (p - i) p, (inv5 p t) ^ 2) = cast1 p (h2 p i) := by
      have hbij : ∑ t ∈ Ico (p - i) p, (inv5 p t) ^ 2 =
          ∑ t ∈ Ico 1 (i + 1), (inv5 p (p - t)) ^ 2 := by
        refine Finset.sum_bij (fun t _ => p - t) ?_ ?_ ?_ ?_
        · intro t ht; simp only [mem_Ico] at ht ⊢; omega
        · intro t₁ ht₁ t₂ ht₂ heq; simp only [mem_Ico] at ht₁ ht₂; omega
        · intro u hu; simp only [mem_Ico] at hu
          exact ⟨p - u, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro t ht; simp only [mem_Ico] at ht; congr 2; omega
      rw [hbij, h2, map_sum, map_sum]
      refine Finset.sum_congr rfl ?_
      intro t ht
      rw [map_pow, map_pow, cast1_inv5_sub hp (mem_Ico.mp ht).1 (by have := (mem_Ico.mp ht).2; omega)]
      ring
    have hhs : h2 p i = h2 p (i - 1) + (inv5 p i) ^ 2 := by
      simpa [Nat.sub_add_cancel hi1] using h2_succ p (i - 1)
    have hc := congrArg (cast1 p) hsplit
    rw [cast1_H2 hp hp7, map_add, htail, hhs] at hc
    simp only [map_mul, map_add, map_pow] at hc ⊢
    linear_combination -(cast1 p (inv5 p i) ^ 2) * hc
  rw [Finset.sum_congr rfl hpt, Finset.sum_neg_distrib, ← map_sum, Finset.sum_add_distrib,
      ← Ico_one_p_eq hp]
  change -cast1 p (h22 p (p - 1) + h4 p (p - 1)) = 0
  rw [map_add, cast1_H22 hp hp7, cast1_H4 hp hp7, add_zero, neg_zero]

private lemma p4_mul_S4_2 (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 4 *
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), (inv5 p i) ^ 2 * inv5 p j * h1 p (i + j)) = 0 := by
  have hgroup : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i),
        (inv5 p i) ^ 2 * inv5 p j * h1 p (i + j)) =
      h121 p (p - 1) + h112 p (p - 1) + h13 p (p - 1) + 3 * h22 p (p - 1) +
        4 * h211 p (p - 1) + 2 * h31 p (p - 1) := by
    have hre : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i),
          (inv5 p i) ^ 2 * inv5 p j * h1 p (i + j)) =
        ∑ s ∈ Ico 1 p, h1 p s * ∑ i ∈ Ico 1 s, (inv5 p i) ^ 2 * inv5 p (s - i) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ ?_
      · intro x hx; simp only [mem_sigma, mem_Ico] at hx ⊢; omega
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 : x₁.1 + x₁.2 = x₂.1 + x₂.2 := congrArg Sigma.fst heq
        have h2 : x₁.1 = x₂.1 := by simpa using congrArg Sigma.snd heq
        exact sigma2_ext (by omega) (by omega)
      · intro y hy; simp only [mem_sigma, mem_Ico] at hy
        refine ⟨⟨y.2, y.1 - y.2⟩, ?_, ?_⟩
        · simp only [mem_sigma, mem_Ico]; omega
        · exact sigma2_ext (by dsimp only; omega) rfl
      · intro x _; dsimp only; rw [Nat.add_sub_cancel_left]; ring
    rw [hre]
    have hinner : ∀ s ∈ Ico 1 p,
        h1 p s * ∑ i ∈ Ico 1 s, (inv5 p i) ^ 2 * inv5 p (s - i) =
          inv5 p s * h21 p (s - 1) + inv5 p s * h12 p (s - 1) + inv5 p s * h3 p (s - 1) +
          3 * ((inv5 p s) ^ 2 * h2 p (s - 1)) + 4 * ((inv5 p s) ^ 2 * h11 p (s - 1)) +
          2 * ((inv5 p s) ^ 3 * h1 p (s - 1)) := by
      intro s hs
      have hs1 : 1 ≤ s := (mem_Ico.mp hs).1
      have hsp : s < p := (mem_Ico.mp hs).2
      have hpt : ∀ i ∈ Ico 1 s, (inv5 p i) ^ 2 * inv5 p (s - i) =
          inv5 p s * ((inv5 p i) ^ 2 + inv5 p i * inv5 p (s - i)) := by
        intro i hi
        have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
        have his : i < s := (mem_Ico.mp hi).2
        have hadd : (i : ZMod (p ^ 5)) + ((s - i : ℕ) : ZMod (p ^ 5)) = (s : ZMod (p ^ 5)) := by
          rw [← Nat.cast_add, Nat.add_sub_of_le (le_of_lt his)]
        calc
          (inv5 p i) ^ 2 * inv5 p (s - i)
            = (inv5 p s * (s : ZMod (p ^ 5))) * ((inv5 p i) ^ 2 * inv5 p (s - i)) := by
              rw [inv5_mul_cancel hp hs1 hsp, one_mul]
          _ = inv5 p s * (((i : ZMod (p ^ 5)) * inv5 p i) * inv5 p i * inv5 p (s - i) +
                (inv5 p i) ^ 2 * (((s - i : ℕ) : ZMod (p ^ 5)) * inv5 p (s - i))) := by
              rw [← hadd]; ring
          _ = _ := by
              rw [mul_inv5_cancel hp hi1 (lt_trans his hsp),
                  mul_inv5_cancel hp (by omega) (by omega)]; ring
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, Finset.sum_add_distrib,
          sum_inv_pair hp hs1 hsp, ← show h2 p (s - 1) = ∑ i ∈ Ico 1 s, (inv5 p i) ^ 2 from by
            rw [h2, show s - 1 + 1 = s by omega]]
      have hss : h1 p s = h1 p (s - 1) + inv5 p s := by
        simpa [Nat.sub_add_cancel hs1] using h1_succ p (s - 1)
      have h2s := two_mul_h11 p (s - 1)
      have h21s := h21_add_h12 p (s - 1)
      rw [hss]
      linear_combination -inv5 p s * h21s - 2 * (inv5 p s) ^ 2 * h2s
    rw [Finset.sum_congr rfl hinner]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Ico_one_p_eq hp]
    rfl
  rw [hgroup]
  linear_combination p4_mul_H121 hp hp7 + p4_mul_H112 hp hp7 + p4_mul_H13 hp hp7 +
    3 * p4_mul_H22 hp hp7 + 4 * p4_mul_H211 hp hp7 + 2 * p4_mul_H31 hp hp7

private lemma p4_mul_S4_3 (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 4 *
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p j * h11 p (i + j)) = 0 := by
  have hgroup : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p j * h11 p (i + j)) =
      6 * h1111 p (p - 1) + 2 * h121 p (p - 1) + 2 * h112 p (p - 1) +
        4 * h211 p (p - 1) + 2 * h22 p (p - 1) := by
    have hre : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p j * h11 p (i + j)) =
        ∑ s ∈ Ico 1 p, h11 p s * (∑ i ∈ Ico 1 s, inv5 p i * inv5 p (s - i)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ ?_
      · intro x hx; simp only [mem_sigma, mem_Ico] at hx ⊢; omega
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 : x₁.1 + x₁.2 = x₂.1 + x₂.2 := congrArg Sigma.fst heq
        have h2 : x₁.1 = x₂.1 := by simpa using congrArg Sigma.snd heq
        exact sigma2_ext (by omega) (by omega)
      · intro y hy; simp only [mem_sigma, mem_Ico] at hy
        refine ⟨⟨y.2, y.1 - y.2⟩, ?_, ?_⟩
        · simp only [mem_sigma, mem_Ico]; omega
        · exact sigma2_ext (by dsimp only; omega) rfl
      · intro x _; dsimp only; rw [Nat.add_sub_cancel_left]; ring
    rw [hre]
    have hinner : ∀ s ∈ Ico 1 p,
        h11 p s * (∑ i ∈ Ico 1 s, inv5 p i * inv5 p (s - i)) =
          6 * (inv5 p s * h111 p (s - 1)) + 2 * (inv5 p s * h21 p (s - 1)) +
          2 * (inv5 p s * h12 p (s - 1)) + 4 * ((inv5 p s) ^ 2 * h11 p (s - 1)) +
          2 * ((inv5 p s) ^ 2 * h2 p (s - 1)) := by
      intro s hs
      have hs1 : 1 ≤ s := (mem_Ico.mp hs).1
      rw [sum_inv_pair hp hs1 (mem_Ico.mp hs).2]
      have hss : h11 p s = h11 p (s - 1) + inv5 p s * h1 p (s - 1) := by
        simpa [Nat.sub_add_cancel hs1] using h11_succ p (s - 1)
      have h1_11 := h1_mul_h11 p (s - 1)
      have h2s := two_mul_h11 p (s - 1)
      rw [hss]
      linear_combination 2 * inv5 p s * h1_11 - 2 * (inv5 p s) ^ 2 * h2s
    rw [Finset.sum_congr rfl hinner]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Ico_one_p_eq hp]
    rfl
  rw [hgroup]
  linear_combination 6 * p4_mul_H1111 hp hp7 + 2 * p4_mul_H121 hp hp7 +
    2 * p4_mul_H112 hp hp7 + 4 * p4_mul_H211 hp hp7 + 2 * p4_mul_H22 hp hp7

private lemma p4_mul_S4_4 (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 4 *
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p j * h2 p (i - 1)) = 0 := by
  apply mul_p4_eq_zero_of_cast1_eq_zero hp
  have hinner : ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p j * h2 p (i - 1) =
      ∑ i ∈ Ico 1 p, inv5 p i * h2 p (i - 1) * h1 p (p - 1 - i) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hip : i < p := (mem_Ico.mp hi).2
    have : ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p j * h2 p (i - 1) =
        inv5 p i * h2 p (i - 1) * ∑ j ∈ Ico 1 (p - i), inv5 p j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [this, h1, show p - 1 - i + 1 = p - i by omega]
  rw [hinner, map_sum]
  have hpt : ∀ i ∈ Ico 1 p,
      cast1 p (inv5 p i * h2 p (i - 1) * h1 p (p - 1 - i)) =
        cast1 p (inv5 p i * h21 p (i - 1) + inv5 p i * h12 p (i - 1) + inv5 p i * h3 p (i - 1) +
          (inv5 p i) ^ 2 * h2 p (i - 1)) := by
    intro i hi
    have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
    have hip : i < p := (mem_Ico.mp hi).2
    have hrev := congrArg (cast1 p) (h1_rev_prefix hp hi1 hip)
    have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
    simp only [map_add, map_mul, map_pow, map_natCast, hp0, cast1_H1 hp hp7,
      zero_mul, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
      zero_pow (by norm_num : 4 ≠ 0), add_zero, zero_add] at hrev
    have hhs : h1 p i = h1 p (i - 1) + inv5 p i := by
      simpa [Nat.sub_add_cancel hi1] using h1_succ p (i - 1)
    have h21s := congrArg (cast1 p) (h21_add_h12 p (i - 1))
    rw [hhs] at hrev
    simp only [map_mul, map_add, map_sub, map_pow] at hrev h21s ⊢
    rw [hrev]
    linear_combination -cast1 p (inv5 p i) * h21s
  rw [Finset.sum_congr rfl hpt, ← map_sum]
  simp only [Finset.sum_add_distrib, ← Ico_one_p_eq hp]
  change cast1 p (h121 p (p - 1) + h112 p (p - 1) + h13 p (p - 1) + h22 p (p - 1)) = 0
  simp only [map_add, cast1_H121 hp hp7, cast1_H112 hp hp7, cast1_H13 hp hp7,
    cast1_H22 hp hp7, add_zero]

private lemma piece_M2 (hp : p.Prime) (hp7 : 7 ≤ p) :
    6 * (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i),
      fm p i * fm p j * ((p - 1).choose (i + j) : ZMod (p ^ 5))) =
      48 * (p : ZMod (p ^ 5)) * h1 p (p - 1) := by
  have hterm : ∀ i ∈ Ico 1 p, ∀ j ∈ Ico 1 (p - i),
      fm p i * fm p j * ((p - 1).choose (i + j) : ZMod (p ^ 5)) =
        (p : ZMod (p ^ 5)) ^ 2 * (inv5 p i * inv5 p j) -
        (p : ZMod (p ^ 5)) ^ 3 * ((inv5 p i) ^ 2 * inv5 p j) -
        (p : ZMod (p ^ 5)) ^ 3 * (inv5 p i * (inv5 p j) ^ 2) -
        (p : ZMod (p ^ 5)) ^ 3 * (inv5 p i * inv5 p j * h1 p (i + j)) +
        (p : ZMod (p ^ 5)) ^ 4 * ((inv5 p i) ^ 2 * (inv5 p j) ^ 2) +
        (p : ZMod (p ^ 5)) ^ 4 * ((inv5 p i) ^ 2 * inv5 p j * h1 p (i + j)) +
        (p : ZMod (p ^ 5)) ^ 4 * (inv5 p i * (inv5 p j) ^ 2 * h1 p (i + j)) +
        (p : ZMod (p ^ 5)) ^ 4 * (inv5 p i * inv5 p j * h11 p (i + j)) -
        (p : ZMod (p ^ 5)) ^ 4 * (inv5 p i * inv5 p j * h2 p (i - 1)) -
        (p : ZMod (p ^ 5)) ^ 4 * (inv5 p i * inv5 p j * h2 p (j - 1)) := by
    intro i hi j hj
    have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
    have hip : i < p := (mem_Ico.mp hi).2
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    have hjpi : j < p - i := (mem_Ico.mp hj).2
    rw [fm_eq hp hi1 hip, fm_eq hp hj1 (by omega), choose_p_sub_one_eq hp (by omega),
        prod_one_sub_p_inv]
    have hsign : (-1 : ZMod (p ^ 5)) ^ i * (-1 : ZMod (p ^ 5)) ^ j *
        (-1 : ZMod (p ^ 5)) ^ (i + j) = 1 := by
      rw [← pow_add, ← pow_add, show i + j + (i + j) = 2 * (i + j) by omega, pow_mul]
      norm_num
    have hp5 := p_pow_five_eq_zero p
    set P : ZMod (p ^ 5) := (p : ZMod (p ^ 5))
    set ui := inv5 p i
    set uj := inv5 p j
    set a := h2 p (i - 1)
    set b := h2 p (j - 1)
    set s1 := h1 p (i + j)
    set s11 := h11 p (i + j)
    set s111 := h111 p (i + j)
    set s1111 := h1111 p (i + j)
    have h1 : ((-1 : ZMod (p ^ 5)) ^ i * P * ui * (1 - P * ui) * (1 - P ^ 2 * a)) *
        ((-1 : ZMod (p ^ 5)) ^ j * P * uj * (1 - P * uj) * (1 - P ^ 2 * b)) *
        ((-1 : ZMod (p ^ 5)) ^ (i + j) *
          (1 - P * s1 + P ^ 2 * s11 - P ^ 3 * s111 + P ^ 4 * s1111)) =
        P ^ 2 * ui * uj * (1 - P * ui) * (1 - P * uj) * (1 - P ^ 2 * a) * (1 - P ^ 2 * b) *
          (1 - P * s1 + P ^ 2 * s11 - P ^ 3 * s111 + P ^ 4 * s1111) := by
      calc _ = ((-1 : ZMod (p ^ 5)) ^ i * (-1 : ZMod (p ^ 5)) ^ j *
              (-1 : ZMod (p ^ 5)) ^ (i + j)) *
            (P ^ 2 * ui * uj * (1 - P * ui) * (1 - P * uj) * (1 - P ^ 2 * a) * (1 - P ^ 2 * b) *
              (1 - P * s1 + P ^ 2 * s11 - P ^ 3 * s111 + P ^ 4 * s1111)) := by ring
        _ = _ := by rw [hsign, one_mul]
    rw [h1]
    have hdrop : P ^ 2 * (1 - P * s1 + P ^ 2 * s11 - P ^ 3 * s111 + P ^ 4 * s1111) =
        P ^ 2 * (1 - P * s1 + P ^ 2 * s11) := by
      linear_combination (-s111 + P * s1111) * hp5
    have hstep : P ^ 2 * ui * uj * (1 - P * ui) * (1 - P * uj) * (1 - P ^ 2 * a) *
        (1 - P ^ 2 * b) * (1 - P * s1 + P ^ 2 * s11 - P ^ 3 * s111 + P ^ 4 * s1111) =
        P ^ 2 * ui * uj * (1 - P * ui) * (1 - P * uj) * (1 - P ^ 2 * a) * (1 - P ^ 2 * b) *
          (1 - P * s1 + P ^ 2 * s11) := by
      calc _ = ui * uj * (1 - P * ui) * (1 - P * uj) * (1 - P ^ 2 * a) * (1 - P ^ 2 * b) *
            (P ^ 2 * (1 - P * s1 + P ^ 2 * s11 - P ^ 3 * s111 + P ^ 4 * s1111)) := by ring
        _ = _ := by rw [hdrop]; ring
    rw [hstep]
    linear_combination
      (ui * uj * (-ui * uj * s1 - (ui + uj) * s11 + (ui + uj) * (a + b) + s1 * (a + b) +
        P * (ui * uj * s11 - ui * uj * (a + b) - (ui + uj) * s1 * (a + b) - s11 * (a + b) + a * b) +
        P ^ 2 * (ui * uj * s1 * (a + b) + (ui + uj) * s11 * (a + b) - (ui + uj) * a * b - s1 * a * b) +
        P ^ 3 * (-ui * uj * s11 * (a + b) + ui * uj * a * b + (ui + uj) * s1 * a * b + s11 * a * b) +
        P ^ 4 * (-ui * uj * s1 * a * b - (ui + uj) * s11 * a * b) +
        P ^ 5 * ui * uj * s11 * a * b)) * hp5
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (hterm i hi))]
  have hpull : ∀ (c : ZMod (p ^ 5)) (f : ℕ → ℕ → ZMod (p ^ 5)),
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), c * f i j) =
      c * ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), f i j := fun c f => by
    simp only [Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hpull]
  have hT2 : (p : ZMod (p ^ 5)) ^ 2 *
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p j) =
      2 * (p : ZMod (p ^ 5)) * h1 p (p - 1) := by
    linear_combination p2_mul_sum_inv_pair_lt hp hp7 - p3_mul_H21 hp hp7
  have hT3a := sum_inv_sq_inv_lt hp hp7
  have hsym : ∀ f : ℕ → ℕ → ZMod (p ^ 5),
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), f j i) =
      ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), f i j := by
    intro f
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
    · intro x hx; simp only [mem_sigma, mem_Ico] at hx ⊢; omega
    · intro x₁ _ x₂ _ heq
      have h1 : x₁.2 = x₂.2 := congrArg Sigma.fst heq
      have h2 : x₁.1 = x₂.1 := by simpa using congrArg Sigma.snd heq
      exact sigma2_ext (by omega) (by omega)
    · intro y hy; simp only [mem_sigma, mem_Ico] at hy
      exact ⟨⟨y.2, y.1⟩, by simp only [mem_sigma, mem_Ico]; omega, rfl⟩
    · intro x _; rfl
  have hT3a' : (p : ZMod (p ^ 5)) ^ 3 *
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * (inv5 p j) ^ 2) =
      -3 * (p : ZMod (p ^ 5)) * h1 p (p - 1) := by
    have : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * (inv5 p j) ^ 2) =
        ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), (inv5 p i) ^ 2 * inv5 p j := by
      convert hsym (fun i j => (inv5 p i) ^ 2 * inv5 p j) using 1
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [this]; exact hT3a
  have hT3b := sum_h1_sum_inv_pair_lt hp hp7
  have hS1 := p4_mul_S4_1 hp hp7
  have hS2 := p4_mul_S4_2 hp hp7
  have hS2' : (p : ZMod (p ^ 5)) ^ 4 *
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * (inv5 p j) ^ 2 * h1 p (i + j)) = 0 := by
    have : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * (inv5 p j) ^ 2 * h1 p (i + j)) =
        ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), (inv5 p i) ^ 2 * inv5 p j * h1 p (i + j) := by
      have := hsym (fun i j => (inv5 p i) ^ 2 * inv5 p j * h1 p (i + j))
      convert this using 1
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [add_comm i j]; ring
    rw [this]; exact hS2
  have hS3 := p4_mul_S4_3 hp hp7
  have hS4 := p4_mul_S4_4 hp hp7
  have hS4' : (p : ZMod (p ^ 5)) ^ 4 *
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p j * h2 p (j - 1)) = 0 := by
    have : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p j * h2 p (j - 1)) =
        ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), inv5 p i * inv5 p j * h2 p (i - 1) := by
      have := hsym (fun i j => inv5 p i * inv5 p j * h2 p (i - 1))
      convert this using 1
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [this]; exact hS4
  linear_combination 6 * hT2 - 6 * hT3a - 6 * hT3a' - 6 * hT3b + 6 * hS1 + 6 * hS2 + 6 * hS2' +
    6 * hS3 - 6 * hS4 - 6 * hS4'

private lemma piece_M3 (hp : p.Prime) (hp7 : 7 ≤ p) :
    4 * (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
      fm p i * fm p j * fm p k * ((p - 1).choose (i + j + k) : ZMod (p ^ 5))) = 0 := by
  have hterm : ∀ i ∈ Ico 1 p, ∀ j ∈ Ico 1 (p - i), ∀ k ∈ Ico 1 (p - i - j),
      fm p i * fm p j * fm p k * ((p - 1).choose (i + j + k) : ZMod (p ^ 5)) =
        (p : ZMod (p ^ 5)) ^ 3 * (inv5 p i * inv5 p j * inv5 p k) -
        (p : ZMod (p ^ 5)) ^ 4 * ((inv5 p i) ^ 2 * inv5 p j * inv5 p k) -
        (p : ZMod (p ^ 5)) ^ 4 * (inv5 p i * (inv5 p j) ^ 2 * inv5 p k) -
        (p : ZMod (p ^ 5)) ^ 4 * (inv5 p i * inv5 p j * (inv5 p k) ^ 2) -
        (p : ZMod (p ^ 5)) ^ 4 * (inv5 p i * inv5 p j * inv5 p k * h1 p (i + j + k)) := by
    intro i hi j hj k hk
    have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
    have hip : i < p := (mem_Ico.mp hi).2
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    have hjpi : j < p - i := (mem_Ico.mp hj).2
    have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
    have hkpij : k < p - i - j := (mem_Ico.mp hk).2
    rw [fm_eq hp hi1 hip, fm_eq hp hj1 (by omega), fm_eq hp hk1 (by omega),
        choose_p_sub_one_eq hp (by omega), prod_one_sub_p_inv]
    have hsign : (-1 : ZMod (p ^ 5)) ^ i * (-1 : ZMod (p ^ 5)) ^ j *
        (-1 : ZMod (p ^ 5)) ^ k * (-1 : ZMod (p ^ 5)) ^ (i + j + k) = 1 := by
      rw [← pow_add, ← pow_add, ← pow_add,
          show i + j + k + (i + j + k) = 2 * (i + j + k) by omega, pow_mul]
      norm_num
    have hp5 := p_pow_five_eq_zero p
    set P : ZMod (p ^ 5) := (p : ZMod (p ^ 5))
    set ui := inv5 p i
    set uj := inv5 p j
    set uk := inv5 p k
    set s1 := h1 p (i + j + k)
    set s11 := h11 p (i + j + k)
    set s111 := h111 p (i + j + k)
    set s1111 := h1111 p (i + j + k)
    have hdrop2 : ∀ (a : ZMod (p ^ 5)), P ^ 3 * (1 - P ^ 2 * a) = P ^ 3 := fun a => by
      linear_combination -a * hp5
    have hdropQ : P ^ 3 * (1 - P * s1 + P ^ 2 * s11 - P ^ 3 * s111 + P ^ 4 * s1111) =
        P ^ 3 * (1 - P * s1) := by
      linear_combination (s11 - P * s111 + P ^ 2 * s1111) * hp5
    calc
      ((-1 : ZMod (p ^ 5)) ^ i * P * ui * (1 - P * ui) * (1 - P ^ 2 * h2 p (i - 1))) *
      ((-1 : ZMod (p ^ 5)) ^ j * P * uj * (1 - P * uj) * (1 - P ^ 2 * h2 p (j - 1))) *
      ((-1 : ZMod (p ^ 5)) ^ k * P * uk * (1 - P * uk) * (1 - P ^ 2 * h2 p (k - 1))) *
      ((-1 : ZMod (p ^ 5)) ^ (i + j + k) *
        (1 - P * s1 + P ^ 2 * s11 - P ^ 3 * s111 + P ^ 4 * s1111))
        = ((-1 : ZMod (p ^ 5)) ^ i * (-1 : ZMod (p ^ 5)) ^ j *
            (-1 : ZMod (p ^ 5)) ^ k * (-1 : ZMod (p ^ 5)) ^ (i + j + k)) *
          (ui * uj * uk * (1 - P * ui) * (1 - P * uj) * (1 - P * uk)) *
          (1 - P ^ 2 * h2 p (i - 1)) * (1 - P ^ 2 * h2 p (j - 1)) * (1 - P ^ 2 * h2 p (k - 1)) *
          (P ^ 3 * (1 - P * s1 + P ^ 2 * s11 - P ^ 3 * s111 + P ^ 4 * s1111)) := by ring
      _ = (ui * uj * uk * (1 - P * ui) * (1 - P * uj) * (1 - P * uk) * (1 - P * s1)) *
          (1 - P ^ 2 * h2 p (i - 1)) * (1 - P ^ 2 * h2 p (j - 1)) *
          (P ^ 3 * (1 - P ^ 2 * h2 p (k - 1))) := by rw [hsign, one_mul, hdropQ]; ring
      _ = (ui * uj * uk * (1 - P * ui) * (1 - P * uj) * (1 - P * uk) * (1 - P * s1)) *
          (1 - P ^ 2 * h2 p (i - 1)) * (P ^ 3 * (1 - P ^ 2 * h2 p (j - 1))) := by
          rw [hdrop2]; ring
      _ = (ui * uj * uk * (1 - P * ui) * (1 - P * uj) * (1 - P * uk) * (1 - P * s1)) *
          (P ^ 3 * (1 - P ^ 2 * h2 p (i - 1))) := by rw [hdrop2]; ring
      _ = P ^ 3 * ui * uj * uk * (1 - P * ui) * (1 - P * uj) * (1 - P * uk) * (1 - P * s1) := by
          rw [hdrop2]; ring
      _ = _ := by
          linear_combination
            (ui * uj * uk * (ui * uj + ui * uk + uj * uk + (ui + uj + uk) * s1 -
              P * (ui * uj * uk + (ui * uj + ui * uk + uj * uk) * s1) +
              P ^ 2 * ui * uj * uk * s1)) * hp5
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj =>
      Finset.sum_congr rfl (hterm i hi j hj)))]
  have hpull3 : ∀ (c : ZMod (p ^ 5)) (f : ℕ → ℕ → ℕ → ZMod (p ^ 5)),
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j), c * f i j k) =
      c * ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j), f i j k := fun c f => by
    simp only [Finset.mul_sum]
  simp only [Finset.sum_sub_distrib, hpull3]
  -- 1. P^3 * ∑_{i+j+k < p} inv i * inv j * inv k = 6 * P^3 * H111 = 0
  have hS0 : (p : ZMod (p ^ 5)) ^ 3 *
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
        inv5 p i * inv5 p j * inv5 p k) = 0 := by
    have hre : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
          inv5 p i * inv5 p j * inv5 p k) = 6 * h111 p (p - 1) := by
      have hgroup : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
            inv5 p i * inv5 p j * inv5 p k) =
          ∑ s ∈ Ico 1 p, ∑ i ∈ Ico 1 s, ∑ j ∈ Ico 1 (s - i), inv5 p i * inv5 p j * inv5 p (s - i - j) := by
        rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ => ⟨⟨x.1.1 + x.1.2 + x.2, x.1.1⟩, x.1.2⟩) ?_ ?_ ?_ ?_
        · intro x hx; simp only [mem_sigma, mem_Ico] at hx ⊢; omega
        · intro x₁ hx₁ x₂ hx₂ heq
          simp only [mem_sigma, mem_Ico] at hx₁ hx₂
          have hsum : x₁.1.1 + x₁.1.2 + x₁.2 = x₂.1.1 + x₂.1.2 + x₂.2 :=
            congrArg (fun z => z.1.1) heq
          have hi : x₁.1.1 = x₂.1.1 := congrArg (fun z => z.1.2) heq
          have hj : x₁.1.2 = x₂.1.2 := by simpa using congrArg Sigma.snd heq
          exact sigma3_ext (by omega) (by omega) (by omega)
        · intro y hy; simp only [mem_sigma, mem_Ico] at hy
          refine ⟨⟨⟨y.1.2, y.2⟩, y.1.1 - y.1.2 - y.2⟩, ?_, ?_⟩
          · simp only [mem_sigma, mem_Ico]; omega
          · exact sigma3_ext (by dsimp only; omega) rfl rfl
        · intro x _; dsimp only; congr 2; omega
      rw [hgroup, h111, Ico_one_p_eq hp, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro s hs
      rw [sum_inv_triple hp (mem_Ico.mp hs).1 (mem_Ico.mp hs).2]; ring
    rw [hre]
    linear_combination 6 * p3_mul_H111 hp hp7
  -- 2. P^4 * ∑_{i+j+k < p} inv i * inv j * (inv k)^2 = 0 (by k ↦ p - t => 2 * H211)
  have hS3 : (p : ZMod (p ^ 5)) ^ 4 *
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
        inv5 p i * inv5 p j * (inv5 p k) ^ 2) = 0 := by
    apply mul_p4_eq_zero_of_cast1_eq_zero hp
    -- Group by u = i + j, and substitute t = p - k (so u < t < p)!
    have hgroup : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
          inv5 p i * inv5 p j * (inv5 p k) ^ 2) =
        ∑ t ∈ Ico 1 p, (inv5 p (p - t)) ^ 2 *
          ∑ u ∈ Ico 1 t, ∑ i ∈ Ico 1 u, inv5 p i * inv5 p (u - i) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨⟨p - x.2, x.1.1 + x.1.2⟩, x.1.1⟩) ?_ ?_ ?_ ?_
      · intro x hx; simp only [mem_sigma, mem_Ico] at hx ⊢; omega
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [mem_sigma, mem_Ico] at hx₁ hx₂
        have hk : p - x₁.2 = p - x₂.2 := congrArg (fun z => z.1.1) heq
        have hu : x₁.1.1 + x₁.1.2 = x₂.1.1 + x₂.1.2 := congrArg (fun z => z.1.2) heq
        have hi : x₁.1.1 = x₂.1.1 := by simpa using congrArg Sigma.snd heq
        exact sigma3_ext (by omega) (by omega) (by omega)
      · intro y hy; simp only [mem_sigma, mem_Ico] at hy
        refine ⟨⟨⟨y.2, y.1.2 - y.2⟩, p - y.1.1⟩, ?_, ?_⟩
        · simp only [mem_sigma, mem_Ico]; omega
        · exact sigma3_ext (by dsimp only; omega) (by dsimp only; omega) rfl
      · intro x hx; simp only [mem_sigma, mem_Ico] at hx; dsimp only
        rw [Nat.add_sub_cancel_left, show p - (p - x.2) = x.2 by omega]; ring
    rw [hgroup, map_sum]
    have hrew : ∑ t ∈ Ico 1 p, cast1 p ((inv5 p (p - t)) ^ 2 *
          ∑ u ∈ Ico 1 t, ∑ i ∈ Ico 1 u, inv5 p i * inv5 p (u - i)) =
        2 * cast1 p (h211 p (p - 1)) := by
      rw [h211, Ico_one_p_eq hp, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro t ht
      have ht1 : 1 ≤ t := (mem_Ico.mp ht).1
      have htp : t < p := (mem_Ico.mp ht).2
      have hinner : ∑ u ∈ Ico 1 t, ∑ i ∈ Ico 1 u, inv5 p i * inv5 p (u - i) =
          2 * h11 p (t - 1) := by
        rw [h11, show t - 1 + 1 = t by omega, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro u hu
        rw [sum_inv_pair hp (mem_Ico.mp hu).1 (lt_trans (mem_Ico.mp hu).2 htp)]; ring
      rw [hinner, map_mul, map_pow, cast1_inv5_sub hp ht1 htp, map_mul, map_ofNat,
          map_mul, map_pow]
      ring
    rw [hrew, cast1_H211 hp hp7, mul_zero]
  -- By symmetry in (i, j, k), hS1 and hS2 also vanish!
  have hS2 : (p : ZMod (p ^ 5)) ^ 4 *
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
        inv5 p i * (inv5 p j) ^ 2 * inv5 p k) = 0 := by
    have hre : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
          inv5 p i * (inv5 p j) ^ 2 * inv5 p k) =
        ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
          inv5 p i * inv5 p j * (inv5 p k) ^ 2 := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
      · intro x hx; simp only [mem_sigma, mem_Ico] at hx ⊢; omega
      · intro x₁ _ x₂ _ heq
        have h1 : x₁.2 = x₂.2 := congrArg Sigma.fst heq
        have h2 : x₁.1 = x₂.1 := by simpa using congrArg Sigma.snd heq
        exact sigma2_ext (by omega) (by omega)
      · intro y hy; simp only [mem_sigma, mem_Ico] at hy
        exact ⟨⟨y.2, y.1⟩, by simp only [mem_sigma, mem_Ico]; omega, rfl⟩
      · intro x _; dsimp only; ring
    rw [hre]; exact hS3
  have hS1 : (p : ZMod (p ^ 5)) ^ 4 *
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
        (inv5 p i) ^ 2 * inv5 p j * inv5 p k) = 0 := by
    have hre : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
          (inv5 p i) ^ 2 * inv5 p j * inv5 p k) =
        ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
          inv5 p i * (inv5 p j) ^ 2 * inv5 p k := by
      rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨⟨x.1.2, x.1.1⟩, x.2⟩) ?_ ?_ ?_ ?_
      · intro x hx; simp only [mem_sigma, mem_Ico] at hx ⊢; omega
      · intro x₁ _ x₂ _ heq
        have h1 : x₁.1.2 = x₂.1.2 := congrArg (fun z => z.1.1) heq
        have h2 : x₁.1.1 = x₂.1.1 := congrArg (fun z => z.1.2) heq
        have h3 : x₁.2 = x₂.2 := by simpa using congrArg Sigma.snd heq
        exact sigma3_ext (by omega) (by omega) (by omega)
      · intro y hy; simp only [mem_sigma, mem_Ico] at hy
        exact ⟨⟨⟨y.1.2, y.1.1⟩, y.2⟩, by simp only [mem_sigma, mem_Ico]; omega, rfl⟩
      · intro x _; dsimp only; ring
    rw [hre]; exact hS2
  -- 3. P^4 * ∑_{i+j+k < p} inv i * inv j * inv k * h1 (i + j + k) = 0
  have hS4 : (p : ZMod (p ^ 5)) ^ 4 *
      (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
        inv5 p i * inv5 p j * inv5 p k * h1 p (i + j + k)) = 0 := by
    have hgroup : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
          inv5 p i * inv5 p j * inv5 p k * h1 p (i + j + k)) =
        18 * h1111 p (p - 1) + 6 * h121 p (p - 1) + 6 * h112 p (p - 1) + 6 * h211 p (p - 1) := by
      have hre : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
            inv5 p i * inv5 p j * inv5 p k * h1 p (i + j + k)) =
          ∑ s ∈ Ico 1 p, h1 p s *
            (∑ i ∈ Ico 1 s, ∑ j ∈ Ico 1 (s - i), inv5 p i * inv5 p j * inv5 p (s - i - j)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ => ⟨⟨x.1.1 + x.1.2 + x.2, x.1.1⟩, x.1.2⟩) ?_ ?_ ?_ ?_
        · intro x hx; simp only [mem_sigma, mem_Ico] at hx ⊢; omega
        · intro x₁ hx₁ x₂ hx₂ heq
          simp only [mem_sigma, mem_Ico] at hx₁ hx₂
          have hsum : x₁.1.1 + x₁.1.2 + x₁.2 = x₂.1.1 + x₂.1.2 + x₂.2 :=
            congrArg (fun z => z.1.1) heq
          have hi : x₁.1.1 = x₂.1.1 := congrArg (fun z => z.1.2) heq
          have hj : x₁.1.2 = x₂.1.2 := by simpa using congrArg Sigma.snd heq
          exact sigma3_ext (by omega) (by omega) (by omega)
        · intro y hy; simp only [mem_sigma, mem_Ico] at hy
          refine ⟨⟨⟨y.1.2, y.2⟩, y.1.1 - y.1.2 - y.2⟩, ?_, ?_⟩
          · simp only [mem_sigma, mem_Ico]; omega
          · exact sigma3_ext (by dsimp only; omega) rfl rfl
        · intro x _; dsimp only
          rw [show x.1.1 + x.1.2 + x.2 - x.1.1 - x.1.2 = x.2 by omega]; ring
      rw [hre]
      have hinner : ∀ s ∈ Ico 1 p,
          h1 p s * (∑ i ∈ Ico 1 s, ∑ j ∈ Ico 1 (s - i), inv5 p i * inv5 p j * inv5 p (s - i - j)) =
            18 * (inv5 p s * h111 p (s - 1)) + 6 * (inv5 p s * h21 p (s - 1)) +
            6 * (inv5 p s * h12 p (s - 1)) + 6 * ((inv5 p s) ^ 2 * h11 p (s - 1)) := by
        intro s hs
        have hs1 : 1 ≤ s := (mem_Ico.mp hs).1
        rw [sum_inv_triple hp hs1 (mem_Ico.mp hs).2]
        have hss : h1 p s = h1 p (s - 1) + inv5 p s := by
          simpa [Nat.sub_add_cancel hs1] using h1_succ p (s - 1)
        have h1_11 := h1_mul_h11 p (s - 1)
        rw [hss]
        linear_combination 6 * inv5 p s * h1_11
      rw [Finset.sum_congr rfl hinner]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Ico_one_p_eq hp]
      rfl
    rw [hgroup]
    linear_combination 18 * p4_mul_H1111 hp hp7 + 6 * p4_mul_H121 hp hp7 +
      6 * p4_mul_H112 hp hp7 + 6 * p4_mul_H211 hp hp7
  linear_combination 4 * hS0 - 4 * hS1 - 4 * hS2 - 4 * hS3 - 4 * hS4

private lemma sum_inv_quad (hp : p.Prime) {s : ℕ} (hs1 : 1 ≤ s) (hsp : s < p) :
    (∑ i ∈ Ico 1 s, ∑ j ∈ Ico 1 (s - i), ∑ k ∈ Ico 1 (s - i - j),
      inv5 p i * inv5 p j * inv5 p k * inv5 p (s - i - j - k)) =
    24 * inv5 p s * h111 p (s - 1) := by
  have hmul_s : (s : ZMod (p ^ 5)) *
      (∑ i ∈ Ico 1 s, ∑ j ∈ Ico 1 (s - i), ∑ k ∈ Ico 1 (s - i - j),
        inv5 p i * inv5 p j * inv5 p k * inv5 p (s - i - j - k)) =
      24 * h111 p (s - 1) := by
    have hpt : ∀ i ∈ Ico 1 s, ∀ j ∈ Ico 1 (s - i), ∀ k ∈ Ico 1 (s - i - j),
        (s : ZMod (p ^ 5)) * (inv5 p i * inv5 p j * inv5 p k * inv5 p (s - i - j - k)) =
          inv5 p j * inv5 p k * inv5 p (s - i - j - k) +
          inv5 p i * inv5 p k * inv5 p (s - i - j - k) +
          inv5 p i * inv5 p j * inv5 p (s - i - j - k) +
          inv5 p i * inv5 p j * inv5 p k := by
      intro i hi j hj k hk
      have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
      have his : i < s := (mem_Ico.mp hi).2
      have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
      have hjsi : j < s - i := (mem_Ico.mp hj).2
      have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
      have hksij : k < s - i - j := (mem_Ico.mp hk).2
      have hl1 : 1 ≤ s - i - j - k := by omega
      have hadd : (i : ZMod (p ^ 5)) + (j : ZMod (p ^ 5)) + (k : ZMod (p ^ 5)) +
          ((s - i - j - k : ℕ) : ZMod (p ^ 5)) = (s : ZMod (p ^ 5)) := by
        rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add]; congr 1; omega
      calc
        (s : ZMod (p ^ 5)) * (inv5 p i * inv5 p j * inv5 p k * inv5 p (s - i - j - k))
          = ((i : ZMod (p ^ 5)) * inv5 p i) * inv5 p j * inv5 p k * inv5 p (s - i - j - k) +
            inv5 p i * ((j : ZMod (p ^ 5)) * inv5 p j) * inv5 p k * inv5 p (s - i - j - k) +
            inv5 p i * inv5 p j * ((k : ZMod (p ^ 5)) * inv5 p k) * inv5 p (s - i - j - k) +
            inv5 p i * inv5 p j * inv5 p k *
              (((s - i - j - k : ℕ) : ZMod (p ^ 5)) * inv5 p (s - i - j - k)) := by
            rw [← hadd]; ring
        _ = _ := by
            rw [mul_inv5_cancel hp hi1 (lt_trans his hsp),
                mul_inv5_cancel hp hj1 (by omega),
                mul_inv5_cancel hp hk1 (by omega),
                mul_inv5_cancel hp hl1 (by omega)]
            ring
    set S3 : ZMod (p ^ 5) :=
      ∑ i ∈ Ico 1 s, ∑ j ∈ Ico 1 (s - i), ∑ k ∈ Ico 1 (s - i - j),
        inv5 p i * inv5 p j * inv5 p k
    have hsplit : (s : ZMod (p ^ 5)) *
        (∑ i ∈ Ico 1 s, ∑ j ∈ Ico 1 (s - i), ∑ k ∈ Ico 1 (s - i - j),
          inv5 p i * inv5 p j * inv5 p k * inv5 p (s - i - j - k)) =
        (∑ i ∈ Ico 1 s, ∑ j ∈ Ico 1 (s - i), ∑ k ∈ Ico 1 (s - i - j),
          inv5 p j * inv5 p k * inv5 p (s - i - j - k)) +
        (∑ i ∈ Ico 1 s, ∑ j ∈ Ico 1 (s - i), ∑ k ∈ Ico 1 (s - i - j),
          inv5 p i * inv5 p k * inv5 p (s - i - j - k)) +
        (∑ i ∈ Ico 1 s, ∑ j ∈ Ico 1 (s - i), ∑ k ∈ Ico 1 (s - i - j),
          inv5 p i * inv5 p j * inv5 p (s - i - j - k)) + S3 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k hk => hpt i hi j hj k hk)
    have hT3 : ∑ i ∈ Ico 1 s, ∑ j ∈ Ico 1 (s - i), ∑ k ∈ Ico 1 (s - i - j),
        inv5 p i * inv5 p j * inv5 p (s - i - j - k) = S3 := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      refine Finset.sum_bij (fun k _ => s - i - j - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [mem_Ico] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ heq; simp only [mem_Ico] at hk₁ hk₂; omega
      · intro k hk; simp only [mem_Ico] at hk
        exact ⟨s - i - j - k, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k _; rfl
    have hT2 : ∑ i ∈ Ico 1 s, ∑ j ∈ Ico 1 (s - i), ∑ k ∈ Ico 1 (s - i - j),
        inv5 p i * inv5 p k * inv5 p (s - i - j - k) = S3 := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.2, s - i - x.1 - x.2⟩) ?_ ?_ ?_ ?_
      · intro x hx; simp only [mem_sigma, mem_Ico] at hx ⊢; omega
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [mem_sigma, mem_Ico] at hx₁ hx₂
        have h1 : x₁.2 = x₂.2 := congrArg Sigma.fst heq
        have h2 : s - i - x₁.1 - x₁.2 = s - i - x₂.1 - x₂.2 := by
          simpa using congrArg Sigma.snd heq
        exact sigma2_ext (by omega) (by omega)
      · intro y hy; simp only [mem_sigma, mem_Ico] at hy
        refine ⟨⟨s - i - y.1 - y.2, y.1⟩, ?_, ?_⟩
        · simp only [mem_sigma, mem_Ico]; omega
        · exact sigma2_ext rfl (by dsimp only; omega)
      · intro x _; rfl
    have hT1 : ∑ i ∈ Ico 1 s, ∑ j ∈ Ico 1 (s - i), ∑ k ∈ Ico 1 (s - i - j),
        inv5 p j * inv5 p k * inv5 p (s - i - j - k) = S3 := by
      dsimp only [S3]
      rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨⟨x.1.2, x.2⟩, s - x.1.1 - x.1.2 - x.2⟩) ?_ ?_ ?_ ?_
      · intro x hx; simp only [mem_sigma, mem_Ico] at hx ⊢; omega
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [mem_sigma, mem_Ico] at hx₁ hx₂
        have h1 : x₁.1.2 = x₂.1.2 := congrArg (fun z => z.1.1) heq
        have h2 : x₁.2 = x₂.2 := congrArg (fun z => z.1.2) heq
        have h3 : s - x₁.1.1 - x₁.1.2 - x₁.2 = s - x₂.1.1 - x₂.1.2 - x₂.2 := by
          simpa using congrArg Sigma.snd heq
        exact sigma3_ext (by omega) (by omega) (by omega)
      · intro y hy; simp only [mem_sigma, mem_Ico] at hy
        refine ⟨⟨⟨s - y.1.1 - y.1.2 - y.2, y.1.1⟩, y.1.2⟩, ?_, ?_⟩
        · simp only [mem_sigma, mem_Ico]; omega
        · exact sigma3_ext rfl rfl (by dsimp only; omega)
      · intro x _; rfl
    have hS3 : S3 = 6 * h111 p (s - 1) := by
      have hgr : S3 = ∑ u ∈ Ico 1 s, ∑ i ∈ Ico 1 u, ∑ j ∈ Ico 1 (u - i),
          inv5 p i * inv5 p j * inv5 p (u - i - j) := by
        simp only [S3]
        rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ => ⟨⟨x.1.1 + x.1.2 + x.2, x.1.1⟩, x.1.2⟩) ?_ ?_ ?_ ?_
        · intro x hx; simp only [mem_sigma, mem_Ico] at hx ⊢; omega
        · intro x₁ hx₁ x₂ hx₂ heq
          simp only [mem_sigma, mem_Ico] at hx₁ hx₂
          have hsum : x₁.1.1 + x₁.1.2 + x₁.2 = x₂.1.1 + x₂.1.2 + x₂.2 :=
            congrArg (fun z => z.1.1) heq
          have hi : x₁.1.1 = x₂.1.1 := congrArg (fun z => z.1.2) heq
          have hj : x₁.1.2 = x₂.1.2 := by simpa using congrArg Sigma.snd heq
          exact sigma3_ext (by omega) (by omega) (by omega)
        · intro y hy; simp only [mem_sigma, mem_Ico] at hy
          refine ⟨⟨⟨y.1.2, y.2⟩, y.1.1 - y.1.2 - y.2⟩, ?_, ?_⟩
          · simp only [mem_sigma, mem_Ico]; omega
          · exact sigma3_ext (by dsimp only; omega) rfl rfl
        · intro x _; dsimp only; congr 2; omega
      rw [hgr, h111, show s - 1 + 1 = s by omega, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro u hu
      rw [sum_inv_triple hp (mem_Ico.mp hu).1 (lt_trans (mem_Ico.mp hu).2 hsp)]; ring
    rw [hsplit, hT1, hT2, hT3, hS3]; ring
  calc _ = (inv5 p s * (s : ZMod (p ^ 5))) * _ := by rw [inv5_mul_cancel hp hs1 hsp, one_mul]
    _ = inv5 p s * ((s : ZMod (p ^ 5)) * _) := by rw [mul_assoc]
    _ = inv5 p s * (24 * h111 p (s - 1)) := by rw [hmul_s]
    _ = _ := by ring

private lemma fm_mod_p2 (hp : p.Prime) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    ∃ c : ZMod (p ^ 5), fm p k = (-1 : ZMod (p ^ 5)) ^ k * (p : ZMod (p ^ 5)) * inv5 p k +
      (p : ZMod (p ^ 5)) ^ 2 * c := by
  rw [fm_eq hp hk1 hkp]
  refine ⟨(-1 : ZMod (p ^ 5)) ^ k * inv5 p k *
    (-inv5 p k - (p : ZMod (p ^ 5)) * h2 p (k - 1) +
      (p : ZMod (p ^ 5)) ^ 2 * inv5 p k * h2 p (k - 1)), ?_⟩
  ring

private lemma choose_p_sub_one_mod_p (hp : p.Prime) {k : ℕ} (hkp : k < p) :
    ∃ d : ZMod (p ^ 5), ((p - 1).choose k : ZMod (p ^ 5)) =
      (-1 : ZMod (p ^ 5)) ^ k + (p : ZMod (p ^ 5)) * d := by
  rw [choose_p_sub_one_eq hp hkp, prod_one_sub_p_inv]
  refine ⟨(-1 : ZMod (p ^ 5)) ^ k *
    (-h1 p k + (p : ZMod (p ^ 5)) * h11 p k - (p : ZMod (p ^ 5)) ^ 2 * h111 p k +
      (p : ZMod (p ^ 5)) ^ 3 * h1111 p k), ?_⟩
  ring

private lemma piece_M4 (hp : p.Prime) (hp7 : 7 ≤ p) :
    ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j), ∑ l ∈ Ico 1 (p - i - j - k),
      fm p i * fm p j * fm p k * fm p l * ((p - 1).choose (i + j + k + l) : ZMod (p ^ 5)) = 0 := by
  have hterm : ∀ i ∈ Ico 1 p, ∀ j ∈ Ico 1 (p - i), ∀ k ∈ Ico 1 (p - i - j),
      ∀ l ∈ Ico 1 (p - i - j - k),
      fm p i * fm p j * fm p k * fm p l * ((p - 1).choose (i + j + k + l) : ZMod (p ^ 5)) =
        (p : ZMod (p ^ 5)) ^ 4 * (inv5 p i * inv5 p j * inv5 p k * inv5 p l) := by
    intro i hi j hj k hk l hl
    have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
    have hip : i < p := (mem_Ico.mp hi).2
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    have hjpi : j < p - i := (mem_Ico.mp hj).2
    have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
    have hkpij : k < p - i - j := (mem_Ico.mp hk).2
    have hl1 : 1 ≤ l := (mem_Ico.mp hl).1
    have hlpijk : l < p - i - j - k := (mem_Ico.mp hl).2
    rcases fm_mod_p2 hp hi1 hip with ⟨ci, hci⟩
    rcases fm_mod_p2 hp hj1 (by omega) with ⟨cj, hcj⟩
    rcases fm_mod_p2 hp hk1 (by omega) with ⟨ck, hck⟩
    rcases fm_mod_p2 hp hl1 (by omega) with ⟨cl, hcl⟩
    rcases choose_p_sub_one_mod_p hp (k := i + j + k + l) (by omega) with ⟨d, hd⟩
    rw [hci, hcj, hck, hcl, hd]
    have hsign : (-1 : ZMod (p ^ 5)) ^ i * (-1 : ZMod (p ^ 5)) ^ j *
        (-1 : ZMod (p ^ 5)) ^ k * (-1 : ZMod (p ^ 5)) ^ l *
        (-1 : ZMod (p ^ 5)) ^ (i + j + k + l) = 1 := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add,
          show i + j + k + l + (i + j + k + l) = 2 * (i + j + k + l) by omega, pow_mul]
      norm_num
    have hp5 := p_pow_five_eq_zero p
    set P : ZMod (p ^ 5) := (p : ZMod (p ^ 5))
    set ai : ZMod (p ^ 5) := (-1 : ZMod (p ^ 5)) ^ i * inv5 p i
    set aj : ZMod (p ^ 5) := (-1 : ZMod (p ^ 5)) ^ j * inv5 p j
    set ak : ZMod (p ^ 5) := (-1 : ZMod (p ^ 5)) ^ k * inv5 p k
    set al : ZMod (p ^ 5) := (-1 : ZMod (p ^ 5)) ^ l * inv5 p l
    set sgn : ZMod (p ^ 5) := (-1 : ZMod (p ^ 5)) ^ (i + j + k + l)
    have hkill : (P * ai + P ^ 2 * ci) * (P * aj + P ^ 2 * cj) * (P * ak + P ^ 2 * ck) *
        (P * al + P ^ 2 * cl) * (sgn + P * d) = P ^ 4 * ai * aj * ak * al * sgn := by
      have h1 : (P * ai + P ^ 2 * ci) * (P * aj + P ^ 2 * cj) =
          P ^ 2 * (ai * aj + P * (ai * cj + aj * ci + P * ci * cj)) := by ring
      have h2 : (P * ak + P ^ 2 * ck) * (P * al + P ^ 2 * cl) =
          P ^ 2 * (ak * al + P * (ak * cl + al * ck + P * ck * cl)) := by ring
      have hassoc : (P * ai + P ^ 2 * ci) * (P * aj + P ^ 2 * cj) *
          (P * ak + P ^ 2 * ck) * (P * al + P ^ 2 * cl) =
          ((P * ai + P ^ 2 * ci) * (P * aj + P ^ 2 * cj)) *
          ((P * ak + P ^ 2 * ck) * (P * al + P ^ 2 * cl)) := by ring
      rw [hassoc, h1, h2]
      set x := ai * cj + aj * ci + P * ci * cj
      set y := ak * cl + al * ck + P * ck * cl
      linear_combination
        ((ai * aj * y + ak * al * x + P * x * y) * sgn +
          (ai * aj + P * x) * (ak * al + P * y) * d) * hp5
    have hnorm : ((-1 : ZMod (p ^ 5)) ^ i * P * inv5 p i + P ^ 2 * ci) *
        ((-1 : ZMod (p ^ 5)) ^ j * P * inv5 p j + P ^ 2 * cj) *
        ((-1 : ZMod (p ^ 5)) ^ k * P * inv5 p k + P ^ 2 * ck) *
        ((-1 : ZMod (p ^ 5)) ^ l * P * inv5 p l + P ^ 2 * cl) *
        (sgn + P * d) = P ^ 4 * ai * aj * ak * al * sgn := by
      have hmi : (-1 : ZMod (p ^ 5)) ^ i * P * inv5 p i = P * ai := by simp only [ai]; ring
      have hmj : (-1 : ZMod (p ^ 5)) ^ j * P * inv5 p j = P * aj := by simp only [aj]; ring
      have hmk : (-1 : ZMod (p ^ 5)) ^ k * P * inv5 p k = P * ak := by simp only [ak]; ring
      have hml : (-1 : ZMod (p ^ 5)) ^ l * P * inv5 p l = P * al := by simp only [al]; ring
      rw [hmi, hmj, hmk, hml]
      exact hkill
    rw [hnorm]
    calc P ^ 4 * ai * aj * ak * al * sgn
        = ((-1 : ZMod (p ^ 5)) ^ i * (-1 : ZMod (p ^ 5)) ^ j * (-1 : ZMod (p ^ 5)) ^ k *
            (-1 : ZMod (p ^ 5)) ^ l * (-1 : ZMod (p ^ 5)) ^ (i + j + k + l)) *
          (P ^ 4 * (inv5 p i * inv5 p j * inv5 p k * inv5 p l)) := by
          simp only [ai, aj, ak, al, sgn]; ring
      _ = _ := by rw [hsign, one_mul]
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj =>
      Finset.sum_congr rfl (fun k hk => Finset.sum_congr rfl (hterm i hi j hj k hk))))]
  have hpull4 : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
        ∑ l ∈ Ico 1 (p - i - j - k),
        (p : ZMod (p ^ 5)) ^ 4 * (inv5 p i * inv5 p j * inv5 p k * inv5 p l)) =
      (p : ZMod (p ^ 5)) ^ 4 *
        ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
          ∑ l ∈ Ico 1 (p - i - j - k), inv5 p i * inv5 p j * inv5 p k * inv5 p l := by
    simp only [Finset.mul_sum]
  rw [hpull4]
  have hgroup : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
        ∑ l ∈ Ico 1 (p - i - j - k), inv5 p i * inv5 p j * inv5 p k * inv5 p l) =
      24 * h1111 p (p - 1) := by
    have hre : (∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
          ∑ l ∈ Ico 1 (p - i - j - k), inv5 p i * inv5 p j * inv5 p k * inv5 p l) =
        ∑ s ∈ Ico 1 p, ∑ i ∈ Ico 1 s, ∑ j ∈ Ico 1 (s - i), ∑ k ∈ Ico 1 (s - i - j),
          inv5 p i * inv5 p j * inv5 p k * inv5 p (s - i - j - k) := by
      rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma',
          Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij
        (fun x _ => ⟨⟨⟨x.1.1.1 + x.1.1.2 + x.1.2 + x.2, x.1.1.1⟩, x.1.1.2⟩, x.1.2⟩) ?_ ?_ ?_ ?_
      · intro x hx; simp only [mem_sigma, mem_Ico] at hx ⊢; omega
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [mem_sigma, mem_Ico] at hx₁ hx₂
        have hsum : x₁.1.1.1 + x₁.1.1.2 + x₁.1.2 + x₁.2 =
            x₂.1.1.1 + x₂.1.1.2 + x₂.1.2 + x₂.2 := congrArg (fun z => z.1.1.1) heq
        have hi : x₁.1.1.1 = x₂.1.1.1 := congrArg (fun z => z.1.1.2) heq
        have hj : x₁.1.1.2 = x₂.1.1.2 := congrArg (fun z => z.1.2) heq
        have hk : x₁.1.2 = x₂.1.2 := by simpa using congrArg Sigma.snd heq
        exact sigma4_ext (by omega) (by omega) (by omega) (by omega)
      · intro y hy; simp only [mem_sigma, mem_Ico] at hy
        refine ⟨⟨⟨⟨y.1.1.2, y.1.2⟩, y.2⟩, y.1.1.1 - y.1.1.2 - y.1.2 - y.2⟩, ?_, ?_⟩
        · simp only [mem_sigma, mem_Ico]; omega
        · exact sigma4_ext (by dsimp only; omega) rfl rfl rfl
      · intro x _; dsimp only; congr 2; omega
    rw [hre, h1111, Ico_one_p_eq hp, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro s hs
    rw [sum_inv_quad hp (mem_Ico.mp hs).1 (mem_Ico.mp hs).2]; ring
  rw [hgroup]
  linear_combination 24 * p4_mul_H1111 hp hp7

private lemma A364115_p_sub_one_zmod (hp : p.Prime) (hp7 : 7 ≤ p) :
    ((OMA.S_oeis_a364119.A364115 (p - 1) : ℤ) : ZMod (p ^ 5)) =
      1 + 28 * (p : ZMod (p ^ 5)) * h1 p (p - 1) := by
  have hcast : ((OMA.S_oeis_a364119.A364115 (p - 1) : ℤ) : ZMod (p ^ 5)) =
      ∑ i ∈ range p, ∑ j ∈ range p, ∑ k ∈ range p, ∑ l ∈ range p,
        fm p i * fm p j * fm p k * fm p l * ((p - 1).choose (i + j + k + l) : ZMod (p ^ 5)) := by
    unfold OMA.S_oeis_a364119.A364115
    rw [show p - 1 + 1 = p by omega]
    push_cast
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
      Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))))
    unfold fm; ring
  rw [hcast]
  have hfm0 : fm p 0 = 1 := by simp [fm]
  have hrange : range p = insert 0 (Ico 1 p) := by
    ext x; simp only [mem_range, mem_insert, mem_Ico]; omega
  rw [hrange, sum_four_insert_zero (Ico 1 p) (by simp) (fm p)
        (fun m => ((p - 1).choose m : ZMod (p ^ 5))) hfm0]
  -- Trim W2, W3, W4 to sums with index sum < p (since (p - 1).choose m = 0 for m ≥ p)
  have hW2 : ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 p,
        fm p i * fm p j * ((p - 1).choose (i + j) : ZMod (p ^ 5)) =
      ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i),
        fm p i * fm p j * ((p - 1).choose (i + j) : ZMod (p ^ 5)) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
    have hip : i < p := (mem_Ico.mp hi).2
    have hsp : Ico 1 p = Ico 1 (p - i) ∪ Ico (p - i) p :=
      (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    rw [hsp, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 (p - i) p)]
    have hgt : ∑ j ∈ Ico (p - i) p,
        fm p i * fm p j * ((p - 1).choose (i + j) : ZMod (p ^ 5)) = 0 :=
      Finset.sum_eq_zero (fun j hj => by
        rw [Nat.choose_eq_zero_of_lt (by have := (mem_Ico.mp hj).1; omega), Nat.cast_zero, mul_zero])
    rw [hgt, add_zero]
  have hW3 : ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 p, ∑ k ∈ Ico 1 p,
        fm p i * fm p j * fm p k * ((p - 1).choose (i + j + k) : ZMod (p ^ 5)) =
      ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j),
        fm p i * fm p j * fm p k * ((p - 1).choose (i + j + k) : ZMod (p ^ 5)) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
    have hip : i < p := (mem_Ico.mp hi).2
    rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ p - i) (by omega : p - i ≤ p)]
    have hjgt : ∑ j ∈ Ico (p - i) p, ∑ k ∈ Ico 1 p,
        fm p i * fm p j * fm p k * ((p - 1).choose (i + j + k) : ZMod (p ^ 5)) = 0 :=
      Finset.sum_eq_zero (fun j hj => Finset.sum_eq_zero (fun k hk => by
        rw [Nat.choose_eq_zero_of_lt (by have := (mem_Ico.mp hj).1; have := (mem_Ico.mp hk).1; omega),
            Nat.cast_zero, mul_zero]))
    rw [hjgt, add_zero]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    have hjpi : j < p - i := (mem_Ico.mp hj).2
    rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ p - i - j) (by omega : p - i - j ≤ p)]
    have hkgt : ∑ k ∈ Ico (p - i - j) p,
        fm p i * fm p j * fm p k * ((p - 1).choose (i + j + k) : ZMod (p ^ 5)) = 0 :=
      Finset.sum_eq_zero (fun k hk => by
        rw [Nat.choose_eq_zero_of_lt (by have := (mem_Ico.mp hk).1; omega), Nat.cast_zero, mul_zero])
    rw [hkgt, add_zero]
  have hW4 : ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 p, ∑ k ∈ Ico 1 p, ∑ l ∈ Ico 1 p,
        fm p i * fm p j * fm p k * fm p l * ((p - 1).choose (i + j + k + l) : ZMod (p ^ 5)) =
      ∑ i ∈ Ico 1 p, ∑ j ∈ Ico 1 (p - i), ∑ k ∈ Ico 1 (p - i - j), ∑ l ∈ Ico 1 (p - i - j - k),
        fm p i * fm p j * fm p k * fm p l * ((p - 1).choose (i + j + k + l) : ZMod (p ^ 5)) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
    have hip : i < p := (mem_Ico.mp hi).2
    rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ p - i) (by omega : p - i ≤ p)]
    have hjgt : ∑ j ∈ Ico (p - i) p, ∑ k ∈ Ico 1 p, ∑ l ∈ Ico 1 p,
        fm p i * fm p j * fm p k * fm p l * ((p - 1).choose (i + j + k + l) : ZMod (p ^ 5)) = 0 :=
      Finset.sum_eq_zero (fun j hj => Finset.sum_eq_zero (fun k hk => Finset.sum_eq_zero (fun l hl => by
        rw [Nat.choose_eq_zero_of_lt (by
          have := (mem_Ico.mp hj).1; have := (mem_Ico.mp hk).1; have := (mem_Ico.mp hl).1; omega),
          Nat.cast_zero, mul_zero])))
    rw [hjgt, add_zero]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    have hjpi : j < p - i := (mem_Ico.mp hj).2
    rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ p - i - j) (by omega : p - i - j ≤ p)]
    have hkgt : ∑ k ∈ Ico (p - i - j) p, ∑ l ∈ Ico 1 p,
        fm p i * fm p j * fm p k * fm p l * ((p - 1).choose (i + j + k + l) : ZMod (p ^ 5)) = 0 :=
      Finset.sum_eq_zero (fun k hk => Finset.sum_eq_zero (fun l hl => by
        rw [Nat.choose_eq_zero_of_lt (by
          have := (mem_Ico.mp hk).1; have := (mem_Ico.mp hl).1; omega),
          Nat.cast_zero, mul_zero]))
    rw [hkgt, add_zero]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
    have hkpij : k < p - i - j := (mem_Ico.mp hk).2
    rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ p - i - j - k) (by omega : p - i - j - k ≤ p)]
    have hlgt : ∑ l ∈ Ico (p - i - j - k) p,
        fm p i * fm p j * fm p k * fm p l * ((p - 1).choose (i + j + k + l) : ZMod (p ^ 5)) = 0 :=
      Finset.sum_eq_zero (fun l hl => by
        rw [Nat.choose_eq_zero_of_lt (by have := (mem_Ico.mp hl).1; omega), Nat.cast_zero, mul_zero])
    rw [hlgt, add_zero]
  rw [Nat.choose_zero_right, Nat.cast_one, hW2, hW3, hW4,
      piece_M1 hp hp7, piece_M2 hp hp7, piece_M3 hp hp7, piece_M4 hp hp7]
  ring

private lemma a_one_eq : OMA.S_oeis_a364119.a 1 = 46 := by
  decide

end Pieces

end OMA.Proof_oeis_a364119

theorem OMA.solution : type_of% @OMA.S_oeis_a364119.main := by
  intro p hp hp7
  have hcast : ((p : ℤ) ^ 5) = ((p ^ 5 : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast, ← ZMod.intCast_eq_intCast_iff]
  rw [OMA.S_oeis_a364119.a, OMA.Proof_oeis_a364119.a_one_eq]
  push_cast
  rw [OMA.Proof_oeis_a364119.A364115_p_zmod hp hp7,
      OMA.Proof_oeis_a364119.A364115_p_sub_one_zmod hp hp7]
  ring

