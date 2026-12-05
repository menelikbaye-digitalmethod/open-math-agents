import OMAStatements.S_mo_486548
import Mathlib

namespace DesPair

open Finset Filter OMA.S_mo_486548
open scoped Topology

/-- key values realising a prescribed up/down pattern -/
def key (α : ℕ → Bool) (a : ℕ) : ℤ := ∑ c ∈ range a, (if α c then -1 else 1) * 3 ^ c

lemma key_bd (α : ℕ → Bool) (a d : ℕ) :
    |key α (a + d) - key α a| * 2 ≤ 3 ^ (a + d) - 3 ^ a := by
  induction d with
  | zero => simp
  | succ d ih =>
    have e : key α (a + (d+1)) = key α (a+d) + (if α (a+d) then -1 else 1) * 3 ^ (a+d) := by
      unfold key; rw [← add_assoc, sum_range_succ]
    have h1 : |(if α (a+d) then (-1:ℤ) else 1) * 3 ^ (a+d)| = 3 ^ (a+d) := by
      split_ifs <;> simp
    have h2 : |key α (a + (d+1)) - key α a| ≤ |key α (a+d) - key α a| + 3 ^ (a+d) := by
      rw [e]
      calc _ = |(key α (a+d) - key α a) + (if α (a+d) then (-1:ℤ) else 1) * 3 ^ (a+d)| := by congr 1; ring
        _ ≤ |key α (a+d) - key α a| + |(if α (a+d) then (-1:ℤ) else 1) * 3 ^ (a+d)| := abs_add_le _ _
        _ = _ := by rw [h1]
    rw [← add_assoc] at h2 ⊢
    rw [pow_succ]
    linarith

lemma key_ne (α : ℕ → Bool) (a b : ℕ) (h : a < b) : key α a ≠ key α b := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d + 1 := ⟨b - a - 1, by omega⟩
  have e : key α (a + d + 1) = key α (a+d) + (if α (a+d) then -1 else 1) * 3 ^ (a+d) := by
    unfold key; rw [sum_range_succ]
  have hb := key_bd α a d
  have h1 : |(if α (a+d) then (-1:ℤ) else 1) * 3 ^ (a+d)| = 3 ^ (a+d) := by
    split_ifs <;> simp
  intro hc
  rw [e] at hc
  have : (if α (a+d) then (-1:ℤ) else 1) * 3 ^ (a+d) = -(key α (a+d) - key α a) := by linarith
  rw [this, abs_neg] at h1
  have hp : (0:ℤ) < 3 ^ a := by positivity
  have hp2 : (0:ℤ) < 3 ^ (a+d) := by positivity
  linarith

/-- a permutation with prescribed descents -/
lemma exists_perm (m : ℕ) (α : ℕ → Bool) :
    ∃ σ : Equiv.Perm (Fin m), ∀ a b : Fin m, b.1 = a.1 + 1 → (σ b < σ a ↔ α a.1 = true) := by
  set k : Fin m → ℤ := fun a => key α a.1 with hk
  have hinj : Function.Injective k := by
    intro a b h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h' => hne (Fin.ext h')) with hl | hl
    · exact key_ne α _ _ hl h
    · exact key_ne α _ _ hl h.symm
  have hm := Tuple.monotone_sort k
  refine ⟨(Tuple.sort k)⁻¹, fun a b hab => ?_⟩
  have hsm : StrictMono (k ∘ Tuple.sort k) := hm.strictMono_of_injective (hinj.comp (Equiv.injective _))
  have hiff : (Tuple.sort k)⁻¹ b < (Tuple.sort k)⁻¹ a ↔ k b < k a := by
    rw [← hsm.lt_iff_lt]
    simp [Function.comp]
  rw [hiff]
  simp only [hk]
  have e : key α b.1 = key α a.1 + (if α a.1 then -1 else 1) * 3 ^ a.1 := by
    unfold key; rw [hab, sum_range_succ]
  have hp : (0:ℤ) < 3 ^ a.1 := by positivity
  rw [e]
  cases h : α a.1 <;> simp [hp.le]

section
variable {m n : ℕ} (σ τ : Fin m → Equiv.Perm (Fin m))

/-- one point in every cell of the grid -/
def w0 : Equiv.Perm (Fin m × Fin m) where
  toFun x := (σ x.1 x.2, (τ (σ x.1 x.2))⁻¹ x.1)
  invFun y := (τ y.1 y.2, (σ (τ y.1 y.2))⁻¹ y.1)
  left_inv x := by simp
  right_inv y := by simp

def emb (h : m * m ≤ n) : Fin m × Fin m ↪ Fin n where
  toFun x := ⟨m * x.1.1 + x.2.1, by
    have h1 := x.1.2
    have h2 := x.2.2
    have : m * x.1.1 + m ≤ m * m := by nlinarith
    omega⟩
  inj' := by
    intro x y hxy
    have h' : m * x.1.1 + x.2.1 = m * y.1.1 + y.2.1 := congrArg Fin.val hxy
    have hx := x.2.2
    have hy := y.2.2
    have hm : 0 < m := by omega
    have e1 : x.1.1 = y.1.1 := by
      have a1 : (m * x.1.1 + x.2.1) / m = x.1.1 := by
        rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hx, add_zero]
      have a2 : (m * y.1.1 + y.2.1) / m = y.1.1 := by
        rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hy, add_zero]
      rw [← a1, ← a2, h']
    have e2 : x.2.1 = y.2.1 := by rw [e1] at h'; omega
    exact Prod.ext (Fin.ext e1) (Fin.ext e2)

lemma emb_lt (h : m * m ≤ n) (x y : Fin m × Fin m) (hxy : x.1 < y.1) : emb h x < emb h y := by
  have h1 : x.1.1 + 1 ≤ y.1.1 := hxy
  have h2 := x.2.2
  show m * x.1.1 + x.2.1 < m * y.1.1 + y.2.1
  nlinarith

def W (h : m * m ≤ n) (w : Equiv.Perm (Fin m × Fin m)) : Equiv.Perm (Fin n) := w.viaFintypeEmbedding (emb h)

lemma W_apply (h : m * m ≤ n) (w : Equiv.Perm (Fin m × Fin m)) (x : Fin m × Fin m) :
    W h w (emb h x) = emb h (w x) := by
  unfold W; exact Equiv.Perm.viaFintypeEmbedding_apply_image _ _ _

lemma W_inv (h : m * m ≤ n) (w : Equiv.Perm (Fin m × Fin m)) (x : Fin m × Fin m) :
    (W h w)⁻¹ (emb h x) = emb h (w⁻¹ x) := by
  rw [Equiv.Perm.inv_eq_iff_eq, W_apply]; simp

/-- a descent of the big permutation inside a block -/
lemma mem_desc (h : m * m ≤ n) (v : Equiv.Perm (Fin n)) (u : Fin m × Fin m → Fin m × Fin m)
    (hv : ∀ x, v (emb h x) = emb h (u x)) (i a b : Fin m) (hab : b.1 = a.1 + 1)
    (hne : (u (i, a)).1 ≠ (u (i, b)).1) :
    emb h (i, a) ∈ descents v ↔ (u (i, b)).1 < (u (i, a)).1 := by
  unfold descents
  have hnext : ∀ hh : (emb h (i, a)).val + 1 < n, (⟨(emb h (i, a)).val + 1, hh⟩ : Fin n) = emb h (i, b) := by
    intro hh
    apply Fin.ext
    show m * i.1 + a.1 + 1 = m * i.1 + b.1
    omega
  have hlt : (emb h (i, a)).val + 1 < n := by
    have := (emb h (i, b)).2
    have e : (emb h (i, b)).val = (emb h (i, a)).val + 1 := by
      show m * i.1 + b.1 = m * i.1 + a.1 + 1
      omega
    omega
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hh, hd⟩
    rw [hnext hh, hv, hv] at hd
    rcases lt_or_gt_of_ne hne with hc | hc
    · exact absurd (hd.trans (emb_lt h _ _ hc)) (lt_irrefl _)
    · exact hc
  · intro hc
    refine ⟨hlt, ?_⟩
    rw [hnext hlt, hv, hv]
    exact emb_lt h _ _ hc

end

/-- extend a pattern on `Fin (m-1)` to naturals -/
def ext {m : ℕ} (α : Fin m × Fin (m-1) → Bool) (i : Fin m) (a : ℕ) : Bool :=
  if h : a < m - 1 then α (i, ⟨a, h⟩) else false

lemma lower (m n : ℕ) (h : m * m ≤ n) : 4 ^ (m * (m-1)) ≤ f n := by
  classical
  let T := Fin m × Fin (m-1) → Bool
  have hσ : ∀ (α : T) (i : Fin m), ∃ σ : Equiv.Perm (Fin m), ∀ a b : Fin m, b.1 = a.1 + 1 →
      (σ b < σ a ↔ ext α i a.1 = true) := fun α i => exists_perm m (ext α i)
  choose σ hs using hσ
  let w : T × T → Equiv.Perm (Fin n) := fun p => W h (w0 (σ p.1) (σ p.2))
  let Φ : T × T → Finset (Fin n) × Finset (Fin n) := fun p => (descents (w p), descents (w p)⁻¹)
  have hd1 : ∀ (p : T × T) (i : Fin m) (a : Fin (m-1)),
      emb h (i, ⟨a.1, by omega⟩) ∈ descents (w p) ↔ p.1 (i, a) = true := by
    intro p i a
    have ha := a.2
    rw [mem_desc h (w p) (w0 (σ p.1) (σ p.2)) (fun x => W_apply h _ x) i ⟨a.1, by omega⟩ ⟨a.1+1, by omega⟩ rfl]
    · have := hs p.1 i ⟨a.1, by omega⟩ ⟨a.1+1, by omega⟩ rfl
      unfold ext at this
      rw [dif_pos ha] at this
      exact this
    · intro hc
      have hc' : σ p.1 i ⟨a.1, by omega⟩ = σ p.1 i ⟨a.1+1, by omega⟩ := hc
      have := congrArg Fin.val ((σ p.1 i).injective hc')
      simp at this
  have hd2 : ∀ (p : T × T) (i : Fin m) (a : Fin (m-1)),
      emb h (i, ⟨a.1, by omega⟩) ∈ descents (w p)⁻¹ ↔ p.2 (i, a) = true := by
    intro p i a
    have ha := a.2
    rw [mem_desc h (w p)⁻¹ (fun x => (w0 (σ p.1) (σ p.2))⁻¹ x) (fun x => W_inv h _ x) i ⟨a.1, by omega⟩ ⟨a.1+1, by omega⟩ rfl]
    · have := hs p.2 i ⟨a.1, by omega⟩ ⟨a.1+1, by omega⟩ rfl
      unfold ext at this
      rw [dif_pos ha] at this
      exact this
    · intro hc
      have hc' : σ p.2 i ⟨a.1, by omega⟩ = σ p.2 i ⟨a.1+1, by omega⟩ := hc
      have := congrArg Fin.val ((σ p.2 i).injective hc')
      simp at this
  have hinj : Function.Injective Φ := by
    intro p q hpq
    have h1 : descents (w p) = descents (w q) := congrArg Prod.fst hpq
    have h2 : descents (w p)⁻¹ = descents (w q)⁻¹ := congrArg Prod.snd hpq
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · rw [Bool.eq_iff_iff, ← hd1 p x.1 x.2, ← hd1 q x.1 x.2, h1]
    · rw [Bool.eq_iff_iff, ← hd2 p x.1 x.2, ← hd2 q x.1 x.2, h2]
  have hcard : Fintype.card (T × T) = 4 ^ (m * (m-1)) := by
    simp only [T, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← mul_pow]
    norm_num
  rw [← hcard, ← card_univ, ← card_image_of_injective univ hinj]
  unfold f
  refine card_le_card fun y hy => ?_
  obtain ⟨p, _, rfl⟩ := mem_image.1 hy
  exact mem_image.2 ⟨w p, mem_univ _, rfl⟩

lemma upper (n : ℕ) : f n ≤ 4 ^ n := by
  unfold f
  refine (card_le_univ _).trans (le_of_eq ?_)
  rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, ← mul_pow]
  norm_num

end DesPair

open DesPair Filter OMA.S_mo_486548 in
theorem OMA.solution : type_of% @OMA.S_mo_486548.main := by
  have hz : Tendsto (fun n : ℕ => (3:ℝ) * (n:ℝ) ^ (-(1/2) : ℝ)) atTop (nhds 0) := by
    have := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num)).comp tendsto_natCast_atTop_atTop
    simpa using this.const_mul 3
  have hlo : Tendsto (fun n : ℕ => (4:ℝ) ^ (1 - 3 * (n:ℝ) ^ (-(1/2) : ℝ))) atTop (nhds 4) := by
    have h1 := hz.const_sub 1
    rw [sub_zero] at h1
    have := (Real.continuous_const_rpow (show (4:ℝ) ≠ 0 by norm_num)).tendsto 1 |>.comp h1
    rw [Real.rpow_one] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    set m := n.sqrt with hm
    have h1 : m * m ≤ n := Nat.sqrt_le n
    have h2 : n < (m+1) * (m+1) := Nat.lt_succ_sqrt n
    have hl := lower m n h1
    have hl' : (4:ℝ) ^ (m * (m-1)) ≤ f n := by exact_mod_cast hl
    have hs : (m:ℝ) ≤ (n:ℝ) ^ (1/2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      apply Real.le_sqrt_of_sq_le
      rw [pow_two]; exact_mod_cast h1
    have hexp : (n:ℝ) * (1 - 3 * (n:ℝ) ^ (-(1/2) : ℝ)) ≤ ((m * (m-1) : ℕ) : ℝ) := by
      have e : (n:ℝ) * (n:ℝ) ^ (-(1/2) : ℝ) = (n:ℝ) ^ (1/2 : ℝ) := by
        nth_rewrite 1 [← Real.rpow_one (n:ℝ)]
        rw [← Real.rpow_add hn0]; norm_num
      have h3 : n ≤ m * (m-1) + 3 * m := by
        rcases m with _ | k
        · omega
        · simp only [Nat.add_sub_cancel]; nlinarith
      have h3' : (n:ℝ) ≤ ((m * (m-1) : ℕ) : ℝ) + 3 * m := by exact_mod_cast h3
      calc (n:ℝ) * (1 - 3 * (n:ℝ) ^ (-(1/2) : ℝ)) = n - 3 * (n * (n:ℝ) ^ (-(1/2) : ℝ)) := by ring
        _ ≤ _ := by rw [e]; linarith
    calc (4:ℝ) ^ (1 - 3 * (n:ℝ) ^ (-(1/2) : ℝ))
        = ((4:ℝ) ^ ((n:ℝ) * (1 - 3 * (n:ℝ) ^ (-(1/2) : ℝ)))) ^ ((1:ℝ) / n) := by
          rw [← Real.rpow_mul (by norm_num)]; congr 1; field_simp
      _ ≤ ((4:ℝ) ^ (((m * (m-1) : ℕ) : ℝ))) ^ ((1:ℝ) / n) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ ≤ (f n : ℝ) ^ ((1:ℝ) / n) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
          rw [Real.rpow_natCast]; exact hl'
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n:ℝ) ≠ 0 := by positivity
    have hu : (f n : ℝ) ≤ (4:ℝ) ^ n := by exact_mod_cast upper n
    calc (f n : ℝ) ^ ((1:ℝ) / n) ≤ ((4:ℝ) ^ n) ^ ((1:ℝ) / n) :=
          Real.rpow_le_rpow (by positivity) hu (by positivity)
      _ = 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hn0, Real.rpow_one]
