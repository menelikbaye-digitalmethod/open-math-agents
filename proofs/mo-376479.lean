import OMAStatements.S_mo_376479
namespace OMA.P_mo_376479
open OMA.S_mo_376479

section Generic
variable {G : Type*} [Group G]

/-- Evaluation of a positive word in three letters. -/
def ev (a b c : G) : List ℕ → G
  | [] => 1
  | 0 :: r => a * ev a b c r
  | 1 :: r => b * ev a b c r
  | _ :: r => c * ev a b c r

/-- One braid move at the head of a word (identity if no move applies). -/
def rw3 : List ℕ → List ℕ
  | 0 :: 1 :: 0 :: r => 1 :: 0 :: 1 :: r
  | 1 :: 0 :: 1 :: r => 0 :: 1 :: 0 :: r
  | 1 :: 2 :: 1 :: r => 2 :: 1 :: 2 :: r
  | 2 :: 1 :: 2 :: r => 1 :: 2 :: 1 :: r
  | 0 :: 2 :: r => 2 :: 0 :: r
  | 2 :: 0 :: r => 0 :: 2 :: r
  | w => w

/-- One braid move at position `p`. -/
def stepAt (w : List ℕ) (p : ℕ) : List ℕ := w.take p ++ rw3 (w.drop p)

theorem ev_append (a b c : G) (x y : List ℕ) :
    ev a b c (x ++ y) = ev a b c x * ev a b c y := by
  induction x with
  | nil => simp [ev]
  | cons h t ih =>
    rcases h with _ | _ | h <;> simp [ev, ih, mul_assoc]

theorem ev_rw3 (a b c : G) (h12 : a * b * a = b * a * b) (h23 : b * c * b = c * b * c)
    (h13 : a * c = c * a) (w : List ℕ) : ev a b c (rw3 w) = ev a b c w := by
  unfold rw3
  split <;> simp only [ev] <;> simp only [← mul_assoc, h12, h23, h13]

theorem cert (a b c : G) (h12 : a * b * a = b * a * b) (h23 : b * c * b = c * b * c)
    (h13 : a * c = c * a) (ps : List ℕ) (u v : List ℕ) (h : ps.foldl stepAt u = v) :
    ev a b c u = ev a b c v := by
  subst h
  induction ps generalizing u with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons, ← ih, stepAt, ev_append, ev_rw3 a b c h12 h23 h13, ← ev_append,
      List.take_append_drop]

/-- The algebraic facts about `d = s1 s2 s3`, `D` (Garside element) and `t = s1 d⁻¹`. -/
theorem kfacts (a b c d D t : G) (h12 : a * b * a = b * a * b) (h23 : b * c * b = c * b * c)
    (h13 : a * c = c * a) (hR : a * b * c * c * b * a = 1)
    (hd : d = a * b * c) (hD : D = d * a * b * a) (ht : t = a * d⁻¹) :
    (a = t * d ∧ b = d * t ∧ c = d * d * t * d⁻¹) ∧ t ^ 3 = (d ^ 4)⁻¹ ∧ D * d = d⁻¹ * D ∧
      D * D = d ^ 4 ∧ D * t = d ^ 2 * t * D ∧ t * d ^ 2 * t ^ 2 = D := by
  have f1a : d * a = b * d := by
    have := cert a b c h12 h23 h13 [2, 0] [0, 1, 2, 0] [1, 0, 1, 2] (by decide)
    rw [hd]; simpa [ev, mul_assoc] using this
  have f1b : d * b = c * d := by
    have := cert a b c h12 h23 h13 [1, 0] [0, 1, 2, 1] [2, 0, 1, 2] (by decide)
    rw [hd]; simpa [ev, mul_assoc] using this
  have f2a : D * a = c * D := by
    have := cert a b c h12 h23 h13 [3, 1, 0] [0, 1, 2, 0, 1, 0, 0] [2, 0, 1, 2, 0, 1, 0] (by decide)
    rw [hD, hd]; simpa [ev, mul_assoc] using this
  have f2b : D * b = b * D := by
    have := cert a b c h12 h23 h13 [2, 0, 4] [0, 1, 2, 0, 1, 0, 1] [1, 0, 1, 2, 0, 1, 0] (by decide)
    rw [hD, hd]; simpa [ev, mul_assoc] using this
  have f2c : D * c = a * D := by
    have := cert a b c h12 h23 h13 [2, 5, 3, 1, 3] [0, 1, 2, 0, 1, 0, 2] [0, 0, 1, 2, 0, 1, 0]
      (by decide)
    rw [hD, hd]; simpa [ev, mul_assoc] using this
  have f3 : D * D = d ^ 4 := by
    have := cert a b c h12 h23 h13 [8, 6, 8, 7, 10, 8, 6, 5] [0, 1, 2, 0, 1, 0, 0, 1, 2, 0, 1, 0]
      [0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2] (by decide)
    rw [hD, hd]; simpa [ev, mul_assoc, pow_succ] using this
  have hR' : d * (c * b * a) = 1 := by rw [hd, ← hR]; simp only [mul_assoc]
  have hcba : c * b * a = d⁻¹ := eq_inv_of_mul_eq_one_right hR'
  have ha : a = t * d := by rw [ht, inv_mul_cancel_right]
  have hb : b = d * t := by rw [ht, ← mul_assoc, f1a, mul_inv_cancel_right]
  have hc : c = d * d * t * d⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, ← f1b, hb, mul_assoc]
  have K2 : D * d = d⁻¹ * D := by
    calc D * d = D * a * b * c := by rw [hd]; simp only [mul_assoc]
      _ = c * (D * b) * c := by rw [f2a]; simp only [mul_assoc]
      _ = c * b * (D * c) := by rw [f2b]; simp only [mul_assoc]
      _ = c * b * a * D := by rw [f2c]; simp only [mul_assoc]
      _ = d⁻¹ * D := by rw [hcba]
  have hDdi : D * d⁻¹ = d * D := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, K2, mul_inv_cancel_left]
  have hD' : D = d * (t * d) * (d * t) * (t * d) := by rw [← ha, ← hb]; exact hD
  refine ⟨⟨ha, hb, hc⟩, ?_, K2, f3, ?_, ?_⟩
  · have h := hR'
    rw [hc, hb, ha] at h
    have e : t ^ 3 = d⁻¹ ^ 3 * (d * (d * d * t * d⁻¹ * (d * t) * (t * d))) * d⁻¹ := by simp [pow_succ, mul_assoc]
    rw [e, h]; simp [pow_succ, mul_assoc]
  · calc D * t = D * a * d⁻¹ := by rw [ht, mul_assoc]
      _ = c * (D * d⁻¹) := by rw [f2a, mul_assoc]
      _ = c * (d * D) := by rw [hDdi]
      _ = d ^ 2 * t * D := by rw [hc]; simp [pow_succ, mul_assoc]
  · have e : t * d ^ 2 * t ^ 2 = d⁻¹ * (d * (t * d) * (d * t) * (t * d)) * d⁻¹ := by simp [pow_succ, mul_assoc]
    rw [e, ← hD', ← K2, mul_inv_cancel_right]

/-- A property stable under left multiplication by generators and their inverses holds on the
closure. -/
theorem closure_act (s : Set G) (P : G → Prop) (h1 : P 1)
    (hs : ∀ g ∈ s, ∀ y, P y → P (g * y) ∧ P (g⁻¹ * y)) : ∀ x ∈ Subgroup.closure s, P x := by
  let T : Subgroup G :=
    { carrier := {g | ∀ y, P y → P (g * y) ∧ P (g⁻¹ * y)}
      mul_mem' := by
        intro g h hg hh y hy
        refine ⟨?_, ?_⟩
        · rw [mul_assoc]; exact (hg _ (hh y hy).1).1
        · rw [mul_inv_rev, mul_assoc]; exact (hh _ (hg y hy).2).2
      one_mem' := by
        intro y hy
        simpa using hy
      inv_mem' := by
        intro g hg y hy
        exact ⟨(hg y hy).2, by simpa using (hg y hy).1⟩ }
  have hT : Subgroup.closure s ≤ T := (Subgroup.closure_le T).2 hs
  intro x hx
  simpa using (hT hx 1 h1).1

/-- Product of blocks `d t` (false) and `d t t` (true). -/
def X (d t : G) (l : List Bool) : G := (l.map fun e => cond e (d * t * t) (d * t)).prod

theorem X_nil (d t : G) : X d t [] = 1 := by simp [X]

theorem X_cons (d t : G) (e : Bool) (l : List Bool) :
    X d t (e :: l) = cond e (d * t * t) (d * t) * X d t l := by simp [X]

theorem d8 (d D : G) (K2 : D * d = d⁻¹ * D) (K3 : D * D = d ^ 4) : d ^ 8 = 1 := by
  have hc : D * d * D⁻¹ = d⁻¹ := by rw [mul_inv_eq_iff_eq_mul, K2]
  have h4 : D * d ^ 4 * D⁻¹ = d⁻¹ ^ 4 := by rw [← conj_pow, hc]
  rw [← K3] at h4
  have e : D * (D * D) * D⁻¹ = D * D := by simp [mul_assoc]
  rw [e, K3] at h4
  have e2 : d ^ 8 = d ^ 4 * d ^ 4 := by simp [pow_succ, mul_assoc]
  rw [e2]; nth_rewrite 1 [h4]; simp [pow_succ, mul_assoc]

theorem conjN (d D g : G) (h1 : g * d ^ 2 * g⁻¹ ∈ Subgroup.closure {d ^ 2, D})
    (h2 : g * D * g⁻¹ ∈ Subgroup.closure {d ^ 2, D}) :
    ∀ n ∈ Subgroup.closure {d ^ 2, D}, g * n * g⁻¹ ∈ Subgroup.closure {d ^ 2, D} := by
  have h : Subgroup.closure {d ^ 2, D} ≤
      (Subgroup.closure {d ^ 2, D}).comap (MulAut.conj g).toMonoidHom := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · simpa [MulAut.conj_apply] using h1
    · simpa [MulAut.conj_apply] using h2
  intro n hn
  simpa [MulAut.conj_apply] using h hn

theorem normalForm (d t D : G) (K1 : t ^ 3 = (d ^ 4)⁻¹) (K2 : D * d = d⁻¹ * D)
    (K5 : D * t = d ^ 2 * t * D) (K6 : t * d ^ 2 * t ^ 2 = D)
    (hgen : Subgroup.closure {d, t} = ⊤) (x : G) :
    ∃ n ∈ Subgroup.closure {d ^ 2, D}, ∃ e0 < 3, ∃ l : List Bool, ∃ f < 2,
      x = n * t ^ e0 * X d t l * d ^ f := by
  set N := Subgroup.closure {d ^ 2, D} with hN
  have hd2 : d ^ 2 ∈ N := Subgroup.subset_closure (by simp)
  have hDN : D ∈ N := Subgroup.subset_closure (by simp)
  have hDdi : D * d⁻¹ = d * D := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, K2, mul_inv_cancel_left]
  have ht3 : t ^ 3 ∈ N := by
    rw [K1, show d ^ 4 = d ^ 2 * d ^ 2 by simp [pow_succ, mul_assoc]]
    exact N.inv_mem (N.mul_mem hd2 hd2)
  have cd : ∀ n ∈ N, d * n * d⁻¹ ∈ N := by
    apply conjN
    · rw [show d * d ^ 2 * d⁻¹ = d ^ 2 by simp [pow_succ, mul_assoc]]; exact hd2
    · rw [show d * D * d⁻¹ = D * d⁻¹ * d⁻¹ by rw [hDdi],
        show D * d⁻¹ * d⁻¹ = D * (d ^ 2)⁻¹ by simp [pow_succ, mul_assoc]]
      exact N.mul_mem hDN (N.inv_mem hd2)
  have ct : ∀ n ∈ N, t * n * t⁻¹ ∈ N := by
    apply conjN
    · have e : t * d ^ 2 * t⁻¹ = (t * d ^ 2 * t ^ 2) * (t ^ 3)⁻¹ := by simp [pow_succ, mul_assoc]
      rw [e, K6]; exact N.mul_mem hDN (N.inv_mem ht3)
    · have e : t * D * t⁻¹ = (d ^ 2)⁻¹ * (d ^ 2 * t * D) * t⁻¹ := by simp [pow_succ, mul_assoc]
      rw [e, ← K5, show (d ^ 2)⁻¹ * (D * t) * t⁻¹ = (d ^ 2)⁻¹ * D by simp [pow_succ, mul_assoc]]
      exact N.mul_mem (N.inv_mem hd2) hDN
  let P : G → Prop := fun x => ∃ n ∈ N, ∃ e0 < 3, ∃ l : List Bool, ∃ f < 2,
      x = n * t ^ e0 * X d t l * d ^ f
  have PN : ∀ m ∈ N, ∀ y, P y → P (m * y) := by
    rintro m hm y ⟨n, hn, e0, he0, l, f, hf, rfl⟩
    exact ⟨m * n, N.mul_mem hm hn, e0, he0, l, f, hf, by simp only [mul_assoc]⟩
  have Pd : ∀ y, P y → P (d * y) := by
    rintro y ⟨n, hn, e0, he0, l, f, hf, rfl⟩
    have hn' := cd n hn
    interval_cases e0
    · cases l with
      | nil =>
        interval_cases f
        · exact ⟨d * n * d⁻¹, hn', 0, by norm_num, [], 1, by norm_num, by rw [X_nil]; simp [pow_succ, mul_assoc]⟩
        · exact ⟨d * n * d⁻¹ * d ^ 2, N.mul_mem hn' hd2, 0, by norm_num, [], 0, by norm_num,
            by rw [X_nil]; simp [pow_succ, mul_assoc]⟩
      | cons e l =>
        refine ⟨d * n * d⁻¹ * d ^ 2, N.mul_mem hn' hd2, cond e 2 1, by cases e <;> norm_num,
          l, f, hf, ?_⟩
        rw [X_cons]
        cases e <;> simp only [cond_true, cond_false] <;> simp [pow_succ, mul_assoc]
    · exact ⟨d * n * d⁻¹, hn', 0, by norm_num, false :: l, f, hf, by
        rw [X_cons]; simp only [cond_false]; simp [pow_succ, mul_assoc]⟩
    · exact ⟨d * n * d⁻¹, hn', 0, by norm_num, true :: l, f, hf, by
        rw [X_cons]; simp only [cond_true]; simp [pow_succ, mul_assoc]⟩
  have Pt : ∀ y, P y → P (t * y) := by
    rintro y ⟨n, hn, e0, he0, l, f, hf, rfl⟩
    have hn' := ct n hn
    interval_cases e0
    · exact ⟨t * n * t⁻¹, hn', 1, by norm_num, l, f, hf, by simp [pow_succ, mul_assoc]⟩
    · exact ⟨t * n * t⁻¹, hn', 2, by norm_num, l, f, hf, by simp [pow_succ, mul_assoc]⟩
    · exact ⟨t * n * t⁻¹ * t ^ 3, N.mul_mem hn' ht3, 0, by norm_num, l, f, hf, by simp [pow_succ, mul_assoc]⟩
  have P1 : P 1 := ⟨1, N.one_mem, 0, by norm_num, [], 0, by norm_num, by simp [X_nil]⟩
  have key := closure_act {d, t} P P1 (by
    rintro g (rfl | rfl) y hy
    · refine ⟨Pd y hy, ?_⟩
      have := PN _ (N.inv_mem hd2) _ (Pd y hy)
      rwa [show (g ^ 2)⁻¹ * (g * y) = g⁻¹ * y by simp [pow_succ, mul_assoc]] at this
    · refine ⟨Pt y hy, ?_⟩
      have := PN _ (N.inv_mem ht3) _ (Pt _ (Pt y hy))
      rwa [show (g ^ 3)⁻¹ * (g * (g * y)) = g⁻¹ * y by simp [pow_succ, mul_assoc]] at this)
  exact key x (by rw [hgen]; trivial)

theorem Nelim (d D : G) (K2 : D * d = d⁻¹ * D) (K3 : D * D = d ^ 4) :
    ∀ n ∈ Subgroup.closure {d ^ 2, D}, ∃ i < 4, ∃ j < 4, n = (d ^ 2) ^ i * D ^ j := by
  have h8 := d8 d D K2 K3
  have he4 : (d ^ 2) ^ 4 = 1 := by rw [← pow_mul]; exact h8
  have hD4 : D ^ 4 = 1 := by
    rw [show D ^ 4 = D * D * (D * D) by simp [pow_succ, mul_assoc], K3, ← pow_add]; exact h8
  have hc : D * d * D⁻¹ = d⁻¹ := by rw [mul_inv_eq_iff_eq_mul, K2]
  have hce : D * d ^ 2 * D⁻¹ = (d ^ 2) ^ 3 := by
    rw [← conj_pow, hc, show d⁻¹ ^ 2 = (d ^ 2) ^ 3 * (d ^ 8)⁻¹ by simp [pow_succ, mul_assoc], h8]; simp
  have hcei : ∀ i : ℕ, D * (d ^ 2) ^ i = ((d ^ 2) ^ 3) ^ i * D := by
    intro i
    rw [← hce, conj_pow, inv_mul_cancel_right]
  have hmodE : ∀ i : ℕ, (d ^ 2) ^ i = (d ^ 2) ^ (i % 4) := by
    intro i
    conv_lhs => rw [← Nat.mod_add_div i 4, pow_add, pow_mul, he4, one_pow, mul_one]
  have hmodD : ∀ i : ℕ, D ^ i = D ^ (i % 4) := by
    intro i
    conv_lhs => rw [← Nat.mod_add_div i 4, pow_add, pow_mul, hD4, one_pow, mul_one]
  let P : G → Prop := fun x => ∃ i j : ℕ, x = (d ^ 2) ^ i * D ^ j
  have Pe : ∀ y, P y → P (d ^ 2 * y) := by
    rintro y ⟨i, j, rfl⟩
    exact ⟨i + 1, j, by rw [pow_succ' (d ^ 2) i, mul_assoc]⟩
  have PD : ∀ y, P y → P (D * y) := by
    rintro y ⟨i, j, rfl⟩
    exact ⟨3 * i, j + 1, by rw [← mul_assoc, hcei, pow_mul, mul_assoc, ← pow_succ' D j]⟩
  have key := closure_act {d ^ 2, D} P ⟨0, 0, by simp⟩ (by
    rintro g (rfl | rfl) y hy
    · refine ⟨Pe y hy, ?_⟩
      have := Pe _ (Pe _ (Pe y hy))
      rwa [show d ^ 2 * (d ^ 2 * (d ^ 2 * y)) = (d ^ 2)⁻¹ * ((d ^ 2) ^ 4 * y) by simp [pow_succ, mul_assoc], he4,
        one_mul] at this
    · refine ⟨PD y hy, ?_⟩
      have := PD _ (PD _ (PD y hy))
      rwa [show g * (g * (g * y)) = g⁻¹ * (g ^ 4 * y) by simp [pow_succ, mul_assoc], hD4, one_mul] at this)
  intro n hn
  obtain ⟨i, j, rfl⟩ := key n hn
  exact ⟨i % 4, Nat.mod_lt _ (by norm_num), j % 4, Nat.mod_lt _ (by norm_num), by
    rw [← hmodE, ← hmodD]⟩

end Generic

abbrev M8 := Matrix (Fin 8) (Fin 8) ℤ
abbrev M3 := Matrix (Fin 3) (Fin 3) ℤ

def A0 : M8 := !![0, 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0, 0]
def A0i : M8 := !![0, 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0]
def A1 : M8 := !![0, 0, 0, 1, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, -1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 0, 0, 1, 0; 0, 1, 0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 0, 0]
def A1i : M8 := !![0, 0, 0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 0, 0, 1, 0; 0, -1, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, -1, 0, 0, 0]
def A2 : M8 := !![0, 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0]
def A2i : M8 := !![0, 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0, 0]
def B0 : M3 := !![1, -1, 1; 0, 1, -2; 0, 0, 1]
def B0i : M3 := !![1, 1, 1; 0, 1, 2; 0, 0, 1]
def B1 : M3 := !![1, 0, 0; 2, 1, 0; 1, 1, 1]
def B1i : M3 := !![1, 0, 0; -2, 1, 0; 1, -1, 1]

def uA0 : M8ˣ := ⟨A0, A0i, by decide, by decide⟩
def uA1 : M8ˣ := ⟨A1, A1i, by decide, by decide⟩
def uA2 : M8ˣ := ⟨A2, A2i, by decide, by decide⟩
def uB0 : M3ˣ := ⟨B0, B0i, by decide, by decide⟩
def uB1 : M3ˣ := ⟨B1, B1i, by decide, by decide⟩

def gA : Fin 3 → M8ˣ := ![uA0, uA1, uA2]
def gB : Fin 3 → M3ˣ := ![uB0, uB1, uB0]

theorem relA : ∀ r ∈ rels, FreeGroup.lift gA r = 1 := by
  intro r hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp only [s, map_mul, map_inv, FreeGroup.lift_apply_of] <;> decide

theorem relB : ∀ r ∈ rels, FreeGroup.lift gB r = 1 := by
  intro r hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp only [s, map_mul, map_inv, FreeGroup.lift_apply_of] <;> decide

def rho1 : H4 →* M8ˣ := PresentedGroup.toGroup relA
def rho2 : H4 →* M3ˣ := PresentedGroup.toGroup relB

theorem r1 (i : Fin 3) : rho1 (PresentedGroup.of i) = gA i := PresentedGroup.toGroup.of relA

theorem r2 (i : Fin 3) : rho2 (PresentedGroup.of i) = gB i := PresentedGroup.toGroup.of relB

def Pm : M3 := !![1, 0, 0; 2, 1, 0; 1, 1, 1]
def Qm : M3 := !![1, 1, 1; 0, 1, 2; 0, 0, 1]

/-- Matrix of a product of blocks. -/
def Xm (l : List Bool) : M3 := (l.map fun e => cond e Qm Pm).prod

theorem Xm_cons (e : Bool) (l : List Bool) : Xm (e :: l) = cond e Qm Pm * Xm l := by simp [Xm]

theorem mulge (M Y : M3) (hM : ∀ i j, 0 ≤ M i j) (hY : ∀ i j, (1 : M3) i j ≤ Y i j) :
    ∀ i j, M i j ≤ (M * Y) i j := by
  intro i j
  calc M i j = (M * 1) i j := by rw [mul_one]
    _ ≤ (M * Y) i j := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hY k j) (hM i k)

/-- Boolean entrywise comparison of matrices. -/
def leB (A B : M3) : Bool :=
  (List.finRange 3).all fun i => (List.finRange 3).all fun j => decide (A i j ≤ B i j)

theorem leB_iff (A B : M3) : leB A B = true ↔ ∀ i j, A i j ≤ B i j := by
  simp [leB, List.all_eq_true]

theorem PQnonnegB : ∀ e : Bool, leB 0 (cond e Qm Pm) = true := by decide

theorem PQgeB : ∀ e : Bool, leB 1 (cond e Qm Pm) = true := by decide

theorem key3 : ∀ e : Bool, leB (cond e Qm Pm) 1 = false := by decide

theorem PQnonneg (e : Bool) (i j : Fin 3) : 0 ≤ (cond e Qm Pm) i j := by
  simpa using (leB_iff _ _).1 (PQnonnegB e) i j

theorem PQge (e : Bool) (i j : Fin 3) : (1 : M3) i j ≤ (cond e Qm Pm) i j :=
  (leB_iff _ _).1 (PQgeB e) i j

theorem Xm_ge : ∀ (l : List Bool) (i j : Fin 3), (1 : M3) i j ≤ Xm l i j
  | [], i, j => by simp [Xm]
  | e :: l, i, j => by
    rw [Xm_cons]
    exact (PQge e i j).trans (mulge _ _ (PQnonneg e) (Xm_ge l) i j)

def ud : M3ˣ := uB0 * uB1 * uB0
def ut : M3ˣ := uB0 * ud⁻¹
def vd : M8ˣ := uA0 * uA1 * uA2
def vD : M8ˣ := vd * uA0 * uA1 * uA0

theorem PQ : (ud * ut).val = Pm ∧ (ud * ut * ut).val = Qm := by decide

theorem key1 : ∀ (e0 : Fin 3) (f : Fin 2),
    leB 1 ((ut ^ (e0 : ℕ))⁻¹ * (ud ^ (f : ℕ))⁻¹).val = true →
      (e0 : ℕ) = 0 ∧ (f : ℕ) = 0 := by decide

theorem key2 : ∀ i j : Fin 4, (vd ^ 2) ^ (i : ℕ) * vD ^ (j : ℕ) = 1 →
    ((i : ℕ) = 0 ∧ (j : ℕ) = 0) ∨ ((i : ℕ) = 2 ∧ (j : ℕ) = 2) := by decide

theorem kerB : ud ^ 2 = 1 ∧ ud * uB0 * uB1 * uB0 = 1 := by decide

def a : H4 := PresentedGroup.of 0
def b : H4 := PresentedGroup.of 1
def c : H4 := PresentedGroup.of 2
def dd : H4 := a * b * c
def DD : H4 := dd * a * b * a
def tt : H4 := a * dd⁻¹

theorem h12 : a * b * a = b * a * b := by
  have h := PresentedGroup.one_of_mem (rels := rels)
    (x := s 0 * s 1 * s 0 * (s 1 * s 0 * s 1)⁻¹) (Or.inl rfl)
  simp only [map_mul, map_inv, s] at h
  exact mul_inv_eq_one.1 h

theorem h23 : b * c * b = c * b * c := by
  have h := PresentedGroup.one_of_mem (rels := rels)
    (x := s 1 * s 2 * s 1 * (s 2 * s 1 * s 2)⁻¹) (Or.inr (Or.inl rfl))
  simp only [map_mul, map_inv, s] at h
  exact mul_inv_eq_one.1 h

theorem h13 : a * c = c * a := by
  have h := PresentedGroup.one_of_mem (rels := rels)
    (x := s 0 * s 2 * (s 2 * s 0)⁻¹) (Or.inr (Or.inr (Or.inl rfl)))
  simp only [map_mul, map_inv, s] at h
  exact mul_inv_eq_one.1 h

theorem hR : a * b * c * c * b * a = 1 := by
  have h := PresentedGroup.one_of_mem (rels := rels)
    (x := s 0 * s 1 * s 2 * s 2 * s 1 * s 0) (Or.inr (Or.inr (Or.inr rfl)))
  simp only [map_mul, s] at h
  exact h

theorem h2d : rho2 dd = ud := by
  simp only [dd, a, b, c, map_mul, r2]; rfl

theorem h2t : rho2 tt = ut := by
  simp only [tt, map_mul, map_inv, h2d]; simp only [a, r2]; rfl

theorem h2D : rho2 DD = ud * uB0 * uB1 * uB0 := by
  simp only [DD, map_mul, h2d]; simp only [a, b, r2]; rfl

theorem h1d : rho1 dd = vd := by
  simp only [dd, a, b, c, map_mul, r1]; rfl

theorem h1D : rho1 DD = vD := by
  simp only [DD, map_mul, h1d]; simp only [a, b, r1]; rfl

theorem rho2X : ∀ l : List Bool, (rho2 (X dd tt l)).val = Xm l
  | [] => by simp [X_nil, Xm]
  | e :: l => by
    rw [X_cons, map_mul, Units.val_mul, rho2X l, Xm_cons]
    cases e
    · simp only [cond_false, map_mul, h2d, h2t]; rw [PQ.1]
    · simp only [cond_true, map_mul, h2d, h2t]; rw [PQ.2]

theorem inj (x : H4) (h1 : rho1 x = 1) (h2 : rho2 x = 1) : x = 1 := by
  obtain ⟨⟨ha, hb, hc⟩, K1, K2, K3, K5, K6⟩ :=
    kfacts a b c dd DD tt h12 h23 h13 hR rfl rfl rfl
  have hgen : Subgroup.closure {dd, tt} = ⊤ := by
    rw [eq_top_iff, ← PresentedGroup.closure_range_of rels, Subgroup.closure_le]
    have hdm : dd ∈ Subgroup.closure {dd, tt} := Subgroup.subset_closure (by simp)
    have htm : tt ∈ Subgroup.closure {dd, tt} := Subgroup.subset_closure (by simp)
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change a ∈ Subgroup.closure {dd, tt}
      rw [ha]; exact mul_mem htm hdm
    · change b ∈ Subgroup.closure {dd, tt}
      rw [hb]; exact mul_mem hdm htm
    · change c ∈ Subgroup.closure {dd, tt}
      rw [hc]; exact mul_mem (mul_mem (mul_mem hdm hdm) htm) (inv_mem hdm)
  obtain ⟨n, hn, e0, he0, l, f, hf, rfl⟩ := normalForm dd tt DD K1 K2 K5 K6 hgen x
  have hn2 : rho2 n = 1 := by
    have hle : Subgroup.closure {dd ^ 2, DD} ≤ rho2.ker := by
      rw [Subgroup.closure_le]
      rintro y (rfl | rfl)
      · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, h2d]; exact kerB.1
      · rw [SetLike.mem_coe, MonoidHom.mem_ker, h2D]; exact kerB.2
    exact hle hn
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, hn2, one_mul, h2t, h2d] at h2
  have hy : rho2 (X dd tt l) = (ut ^ e0)⁻¹ * (ud ^ f)⁻¹ := by
    have e : rho2 (X dd tt l) =
        (ut ^ e0)⁻¹ * (ut ^ e0 * rho2 (X dd tt l) * ud ^ f) * (ud ^ f)⁻¹ := by
      simp [mul_assoc]
    rw [e, h2, mul_one]
  have hge := Xm_ge l
  rw [← rho2X, hy] at hge
  obtain ⟨rfl, rfl⟩ : e0 = 0 ∧ f = 0 := key1 ⟨e0, he0⟩ ⟨f, hf⟩ ((leB_iff _ _).2 hge)
  have hl : l = [] := by
    cases l with
    | nil => rfl
    | cons e l =>
      exfalso
      have h3 : Xm (e :: l) = 1 := by rw [← rho2X, hy]; simp
      have h4 := mulge (cond e Qm Pm) (Xm l) (PQnonneg e) (Xm_ge l)
      rw [← Xm_cons, h3] at h4
      rw [← leB_iff, key3] at h4
      exact Bool.false_ne_true h4
  subst hl
  simp only [pow_zero, mul_one, X_nil] at h1 ⊢
  obtain ⟨i, hi, j, hj, rfl⟩ := Nelim dd DD K2 K3 n hn
  rw [map_mul, map_pow, map_pow, map_pow, h1d, h1D] at h1
  rcases key2 ⟨i, hi⟩ ⟨j, hj⟩ h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp
  · rw [pow_two DD, K3, ← pow_mul, ← pow_add]; exact d8 dd DD K2 K3

/-- Block diagonal embedding into `11 × 11` complex matrices. -/
def Phi : M8 × M3 →* Matrix (Fin (8 + 3)) (Fin (8 + 3)) ℂ where
  toFun p := ((Matrix.fromBlocks p.1 0 0 p.2).submatrix finSumFinEquiv.symm
    finSumFinEquiv.symm).map (Int.castRingHom ℂ)
  map_one' := by
    simp [Matrix.fromBlocks_one]
  map_mul' p q := by
    rw [← Matrix.map_mul, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp

theorem Phi_inj : Function.Injective Phi := by
  intro p q h
  have h' := Matrix.map_injective (Int.cast_injective (α := ℂ)) h
  have h'' : Matrix.fromBlocks p.1 0 0 p.2 = Matrix.fromBlocks q.1 0 0 q.2 :=
    (Matrix.reindex finSumFinEquiv finSumFinEquiv).injective h'
  rw [Matrix.fromBlocks_inj] at h''
  exact Prod.ext h''.1 h''.2.2.2

/-- The faithful representation of degree `11`. -/
def F : H4 →* Matrix.GeneralLinearGroup (Fin (8 + 3)) ℂ :=
  (Phi.comp (((Units.coeHom M8).comp rho1).prod ((Units.coeHom M3).comp rho2))).toHomUnits

theorem F_inj : Function.Injective F := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have h := congrArg Units.val hx
  rw [F, MonoidHom.coe_toHomUnits] at h
  have h' := Phi_inj (h.trans Phi.map_one.symm)
  have e1 : (rho1 x).val = 1 := congrArg Prod.fst h'
  have e2 : (rho2 x).val = 1 := congrArg Prod.snd h'
  exact inj x (Units.ext e1) (Units.ext e2)

end OMA.P_mo_376479

theorem OMA.solution : type_of% @OMA.S_mo_376479.main :=
  ⟨8 + 3, by norm_num, OMA.P_mo_376479.F, OMA.P_mo_376479.F_inj⟩
