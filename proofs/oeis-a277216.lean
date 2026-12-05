import OMAStatements.S_oeis_a277216

namespace OMA.A277216

structure Prefix where
  val : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def start : Prefix := ⟨0, 0, 0, 0, 0⟩

def product (s : Prefix) : ℕ := 2^s.a * 3^s.b * 5^s.c * 7^s.d

def push (s : Prefix) (x : ℕ) : Prefix :=
  ⟨10 * s.val + x,
   s.a + (if x = 8 then 3 else if x = 4 then 2 else if x = 2 ∨ x = 6 then 1 else 0),
   s.b + (if x = 9 then 2 else if x = 3 ∨ x = 6 then 1 else 0),
   s.c + (if x = 5 then 1 else 0), s.d + (if x = 7 then 1 else 0)⟩

def scaledSigma (s : Prefix) : ℕ :=
  (2 * 2^s.a - 1) * (3 * 3^s.b - 1) * (5 * 5^s.c - 1) * (7 * 7^s.d - 1)

lemma product_push (s : Prefix) (x : ℕ) (h₁ : 1 ≤ x) (h₉ : x ≤ 9) :
    product (push s x) = product s * x := by
  interval_cases x <;> simp [push, product, pow_add] <;> ring

lemma sigma_factor (p e : ℕ) (hp : p.Prime) :
    (p - 1) * ArithmeticFunction.sigma 1 (p^e) = p * p^e - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Nat.geomSum_eq hp.two_le]
  have h := geom_sum_mul_of_one_le (R := ℕ) hp.one_le (e+1)
  rw [Nat.geomSum_eq hp.two_le] at h
  simpa [mul_comm, pow_succ] using h

lemma scaled_correct (s : Prefix) : 48 * ArithmeticFunction.sigma 1 (product s) = scaledSigma s := by
  let σ := ArithmeticFunction.sigma 1
  have mul {x y : ℕ} (h : Nat.Coprime x y) : σ (x*y) = σ x * σ y :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  have cop {p q i j : ℕ} (h : Nat.Coprime p q) : Nat.Coprime (p^i) (q^j) := (h.pow_left i).pow_right j
  have c23 : Nat.Coprime (2^s.a) (3^s.b) := cop (by decide : Nat.Coprime 2 3)
  have c5 : Nat.Coprime (2^s.a * 3^s.b) (5^s.c) :=
    (cop (by decide : Nat.Coprime 2 5)).mul_left (cop (by decide : Nat.Coprime 3 5))
  have c7 : Nat.Coprime (2^s.a * 3^s.b * 5^s.c) (7^s.d) :=
    ((cop (by decide : Nat.Coprime 2 7)).mul_left (cop (by decide : Nat.Coprime 3 7))).mul_left
      (cop (by decide : Nat.Coprime 5 7))
  change 48 * σ (2^s.a * 3^s.b * 5^s.c * 7^s.d) = _
  rw [mul c7, mul c5, mul c23]
  dsimp [σ, scaledSigma]
  rw [← sigma_factor 2 s.a (by decide), ← sigma_factor 3 s.b (by decide),
      ← sigma_factor 5 s.c (by decide), ← sigma_factor 7 s.d (by decide)]
  norm_num; ring

lemma bound (s : Prefix) : 8 * ArithmeticFunction.sigma 1 (product s) ≤ 35 * product s := by
  have h : scaledSigma s ≤ (2*2^s.a) * (3*3^s.b) * (5*5^s.c) * (7*7^s.d) := by
    unfold scaledSigma; gcongr <;> omega
  rw [← scaled_correct] at h
  change _ ≤ 35 * (2^s.a * 3^s.b * 5^s.c * 7^s.d)
  nlinarith only [h]

lemma run_product (xs : List ℕ) (hs : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 9) (s : Prefix) :
    product (xs.foldl push s) = product s * xs.prod := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    have hx := hs x (by simp)
    simp [List.foldl_cons, ih (fun y hy => hs y (by simp [hy])), product_push s x hx.1 hx.2, Nat.mul_assoc]

lemma run_val (xs : List ℕ) (s : Prefix) :
    (xs.reverse.foldl push s).val = Nat.ofDigits 10 xs + 10^xs.length * s.val := by
  induction xs with
  | nil => simp [Nat.ofDigits]
  | cons x xs ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.length_cons, Nat.ofDigits_cons, pow_succ]
    change 10 * (xs.reverse.foldl push s).val + x = _
    rw [ih]; ring

lemma branch_dead (xs : List ℕ) (hs : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 9) (s : Prefix)
    (h : 35 * product s < 8 * s.val) :
    35 * product (xs.foldl push s) < 8 * (xs.foldl push s).val := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih =>
    have hx := hs x (by simp)
    apply ih (fun y hy => hs y (by simp [hy]))
    rw [product_push _ _ hx.1 hx.2]
    change 35 * (product s * x) < 8 * (10 * s.val + x)
    have := Nat.mul_le_mul_left (product s) (show x ≤ 10 by omega)
    omega

lemma ofDigits_orderedInsert_le (x : ℕ) (ys : List ℕ) :
    Nat.ofDigits 10 (List.orderedInsert (· ≥ ·) x ys) ≤ x + 10 * Nat.ofDigits 10 ys := by
  induction ys with
  | nil => simp [Nat.ofDigits]
  | cons y ys ih =>
    simp only [List.orderedInsert, Nat.ofDigits_cons]
    split_ifs <;> simp only [Nat.ofDigits_cons] <;> omega

lemma ofDigits_insertionSort_le (xs : List ℕ) :
    Nat.ofDigits 10 (List.insertionSort (· ≥ ·) xs) ≤ Nat.ofDigits 10 xs := by
  induction xs with
  | nil => simp [Nat.ofDigits]
  | cons x xs ih =>
    rw [List.insertionSort_cons, Nat.ofDigits_cons]
    exact le_trans (ofDigits_orderedInsert_le x _) (by omega)

def digProd : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | k + 1, m + 1 => ((m + 1) % 10) * digProd k ((m + 1) / 10)

lemma digProd_eq (k m : ℕ) (h : m < 10 ^ k) : digProd k m = (Nat.digits 10 m).prod := by
  induction k generalizing m with
  | zero => have : m = 0 := by omega
            subst this; simp [digProd]
  | succ k ih =>
    cases m with
    | zero => simp [digProd]
    | succ m =>
      rw [digProd, Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 10) (Nat.succ_pos m), List.prod_cons, ih]
      have := Nat.mul_div_le (m + 1) 10
      rw [pow_succ'] at h; omega

def audit : ℕ → ℕ → Prefix → Bool
  | 0, _, s => decide (35 * product s < 8 * s.val)
  | fuel + 1, lo, s =>
    if 35 * product s < 8 * s.val then true else
      let ss := scaledSigma s
      let p := product s
      decide (ss < 48 * s.val ∨ (ss < 48 * 10^10 ∧ (digProd 10 (ss / 48) ≠ p ∨ p = 1 ∨ p = 210))) &&
      (List.range' lo (10 - lo)).all (fun x => audit fuel x (push s x))

lemma audit_sound (fuel lo : ℕ) (hlo : 1 ≤ lo) (s : Prefix) (h : audit fuel lo s = true)
    (xs : List ℕ) (hpw : xs.Pairwise (· ≤ ·)) (hxs : ∀ x ∈ xs, lo ≤ x ∧ x ≤ 9) :
    8 * (xs.foldl push s).val ≤ 35 * product (xs.foldl push s) →
    48 * (xs.foldl push s).val ≤ scaledSigma (xs.foldl push s) →
    (Nat.digits 10 (scaledSigma (xs.foldl push s) / 48)).prod = product (xs.foldl push s) →
    product (xs.foldl push s) = 1 ∨ product (xs.foldl push s) = 210 := by
  intro hb hv hdp
  induction fuel generalizing lo s xs with
  | zero =>
    exact False.elim ((Nat.not_lt_of_ge hb)
      (branch_dead xs (fun x hx => ⟨le_trans hlo (hxs x hx).1, (hxs x hx).2⟩) s (of_decide_eq_true h)))
  | succ fuel ih =>
    by_cases hd : 35 * product s < 8 * s.val
    · exact False.elim ((Nat.not_lt_of_ge hb)
        (branch_dead xs (fun x hx => ⟨le_trans hlo (hxs x hx).1, (hxs x hx).2⟩) s hd))
    simp only [audit, if_neg hd, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    cases xs with
    | nil =>
      simp only [List.foldl_nil] at hv hdp ⊢
      rcases h.1 with hlt | ⟨hbound, hres⟩
      · omega
      · rw [digProd_eq 10 _ (by omega)] at hres
        exact hres.resolve_left (not_not_intro hdp)
    | cons x xs =>
      obtain ⟨hxle, hpw'⟩ := List.pairwise_cons.mp hpw
      have hx := hxs x (by simp)
      have hm : x ∈ List.range' lo (10 - lo) := by simp only [List.mem_range']; exact ⟨x - lo, by omega, by omega⟩
      exact ih x (by omega) (push s x) (h.2 x hm) xs hpw'
        (fun y hy => ⟨hxle y hy, (hxs y (by simp [hy])).2⟩) hb hv hdp

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
lemma checked : audit 15 1 start = true := by decide +kernel

theorem fixed (n : ℕ) (hn : 0 < n) :
    (Nat.digits 10 (ArithmeticFunction.sigma 1 n)).prod = n ↔ n = 1 ∨ n = 210 := by
  constructor
  · intro h
    let v := ArithmeticFunction.sigma 1 n
    let ds := Nat.digits 10 v
    let sd := List.insertionSort (· ≥ ·) ds
    have hperm : sd.Perm ds := List.perm_insertionSort (· ≥ ·) ds
    have hmem : ∀ y ∈ sd.reverse, 1 ≤ y ∧ y ≤ 9 := by
      intro y hy
      have hyd := hperm.mem_iff.mp (List.mem_reverse.mp hy)
      have hlt := Nat.digits_lt_base (by decide : 1 < 10) hyd
      have hnz : y ≠ 0 := by rintro rfl; exact hn.ne' (h.symm.trans (List.prod_eq_zero hyd))
      omega
    have hpw : sd.reverse.Pairwise (· ≤ ·) :=
      List.pairwise_reverse.mpr (List.pairwise_insertionSort (· ≥ ·) ds)
    let t := sd.reverse.foldl push start
    have hp : product t = n := by
      change product (sd.reverse.foldl push start) = n
      rw [run_product sd.reverse hmem start, show product start = 1 by decide, one_mul,
        List.prod_reverse, hperm.prod_eq]; exact h
    have hv_le : t.val ≤ v := by
      change (sd.reverse.foldl push start).val ≤ v
      rw [run_val, show start.val = 0 by rfl, mul_zero, add_zero]
      exact le_trans (ofDigits_insertionSort_le ds) (le_of_eq (Nat.ofDigits_digits 10 v))
    have hsc : 48 * v = scaledSigma t := by
      show 48 * ArithmeticFunction.sigma 1 n = scaledSigma t
      rw [← hp]; exact scaled_correct t
    have hv_eq : scaledSigma t / 48 = v := by omega
    have hb : 8 * t.val ≤ 35 * product t := by have := bound t; rw [hp] at this; omega
    have h48 : 48 * t.val ≤ scaledSigma t := by omega
    have hr := audit_sound 15 1 (le_refl 1) start checked sd.reverse hpw hmem hb h48
      (by change (Nat.digits 10 (scaledSigma t / 48)).prod = product t; rw [hv_eq, hp]; exact h)
    rwa [hp] at hr
  · rintro (rfl | rfl) <;> decide +kernel

end OMA.A277216

theorem OMA.solution : type_of% @OMA.S_oeis_a277216.main := OMA.A277216.fixed
